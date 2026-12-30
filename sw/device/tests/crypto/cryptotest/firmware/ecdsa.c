// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/ecc_p256.h"
#include "sw/device/lib/crypto/include/ecc_p384.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/sha2.h"
#include "sw/device/lib/crypto/include/sha3.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/ujson_ottf.h"
#include "sw/device/lib/ujson/ujson.h"
#include "sw/device/tests/crypto/cryptotest/firmware/measure_cycles.h"
#include "sw/device/tests/crypto/cryptotest/json/ecdsa_commands.h"

#define MODULE_ID MAKE_MODULE_ID('e', 'c', 'a')

// Copied from internal headers to remove dependencies
enum {
  kP256PrivateKeyBytes = 256 / 8,
  kP384PrivateKeyBytes = 384 / 8,

  kP256CoordBytes = 32,
  kP256CoordWords = 32 / 4,
  kP256ScalarBytes = 32,
  kP256ScalarWords = 32 / 4,
  kP256MaskedScalarShareBytes = 40,
  kP256MaskedScalarShareWords = 40 / 4,
  kP256MaskedScalarTotalShareBytes = 80,

  kP384CoordBytes = 48,
  kP384CoordWords = 48 / 4,
  kP384ScalarBytes = 48,
  kP384ScalarWords = 48 / 4,
  kP384MaskedScalarShareBytes = 56,
  kP384MaskedScalarShareWords = 56 / 4,
  kP384MaskedScalarTotalShareBytes = 112,
};

// P-256 group order n in little-endian uint32_t limbs.
static const uint32_t kP256OrderLE[kP256ScalarWords] = {
    0xFC632551, 0xF3B9CAC2, 0xA7179E84, 0xBCE6FAAD,
    0xFFFFFFFF, 0xFFFFFFFF, 0x00000000, 0xFFFFFFFF,
};

// P-384 group order n in little-endian uint32_t limbs.
static const uint32_t kP384OrderLE[kP384ScalarWords] = {
    0xCCC52973, 0xECEC196A, 0x48B0A77A, 0x581A0DB2, 0xF4372DDF, 0xC7634D81,
    0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF,
};

/**
 * Computes `(share0 + share1) mod n` for arithmetically masked scalars.
 *
 * The cryptolib's masked scalar shares are wider than the scalar (e.g. 320
 * bits for P-256 and 448 bits for P-384), so the shares must be added in full
 * before reducing. This is test firmware only, so a simple (non-constant-time)
 * bitwise shift-and-subtract reduction is used.
 *
 * @param share0 First share, `share_words` little-endian words.
 * @param share1 Second share, `share_words` little-endian words.
 * @param share_words Number of words in each share (at most 15).
 * @param n Modulus, `n_words` little-endian words (at most 15).
 * @param n_words Number of words in the modulus.
 * @param[out] result Reduced scalar, `n_words` words.
 */
static void unmask_scalar_mod(const uint32_t *share0, const uint32_t *share1,
                              size_t share_words, const uint32_t *n,
                              size_t n_words, uint32_t *result) {
  enum { kMaxWords = 16 };
  uint32_t sum[kMaxWords] = {0};
  uint64_t carry = 0;
  for (size_t i = 0; i < share_words; ++i) {
    carry += (uint64_t)share0[i] + share1[i];
    sum[i] = (uint32_t)carry;
    carry >>= 32;
  }
  sum[share_words] = (uint32_t)carry;
  size_t sum_words = share_words + 1;

  // Invariant: r < n, so 2r + 1 < 2n fits in n_words + 1 words.
  uint32_t r[kMaxWords] = {0};
  for (size_t bit = sum_words * 32; bit-- > 0;) {
    // r = 2r + bit.
    for (size_t i = n_words + 1; i-- > 1;) {
      r[i] = (r[i] << 1) | (r[i - 1] >> 31);
    }
    r[0] = (r[0] << 1) | ((sum[bit / 32] >> (bit % 32)) & 1);
    // if (r >= n) r -= n.
    bool ge = r[n_words] != 0;
    if (!ge) {
      ge = true;
      for (size_t i = n_words; i-- > 0;) {
        if (r[i] != n[i]) {
          ge = r[i] > n[i];
          break;
        }
      }
    }
    if (ge) {
      int64_t borrow = 0;
      for (size_t i = 0; i < n_words; ++i) {
        int64_t diff = (int64_t)r[i] - n[i] + borrow;
        r[i] = (uint32_t)diff;
        borrow = diff < 0 ? -1 : 0;
      }
      r[n_words] = (uint32_t)((int64_t)r[n_words] + borrow);
    }
  }
  memcpy(result, r, n_words * sizeof(uint32_t));
}

int set_nist_p256_params(cryptotest_ecdsa_coordinate_t uj_qx,
                         cryptotest_ecdsa_coordinate_t uj_qy,
                         cryptotest_ecdsa_signature_t uj_signature,
                         otcrypto_unblinded_key_t *public_key,
                         uint32_t *signature_p256, uint32_t *pub_p256,
                         otcrypto_word32_buf_t *signature_mut,
                         size_t *digest_len) {
  if (uj_qx.coordinate_len > kP256CoordBytes) {
    LOG_ERROR(
        "Coordinate value qx too large for P256 (have = %d bytes, max = %d "
        "bytes)",
        uj_qx.coordinate_len, kP256CoordBytes);
    return false;
  }
  if (uj_qy.coordinate_len > kP256CoordBytes) {
    LOG_ERROR(
        "Coordinate value qy too large for P256 (have = %d bytes, max = %d "
        "bytes)",
        uj_qy.coordinate_len, kP256CoordBytes);
    return false;
  }

  uint32_t x[kP256CoordWords] = {0};
  uint32_t y[kP256CoordWords] = {0};
  memcpy(x, uj_qx.coordinate, uj_qx.coordinate_len);
  memcpy(y, uj_qy.coordinate, uj_qy.coordinate_len);

  public_key->key_mode = kOtcryptoKeyModeEcdsaP256;
  public_key->key_length = kP256CoordBytes * 2;
  public_key->key = pub_p256;

  otcrypto_const_word32_buf_t x_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, x, kP256CoordWords);
  otcrypto_const_word32_buf_t y_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, y, kP256CoordWords);
  if (otcrypto_ecc_p256_public_key_import(x_buf, y_buf, public_key).value !=
      kOtcryptoStatusValueOk) {
    return false;
  }

  *digest_len = kP256ScalarWords;
  if (uj_signature.r_len > kP256ScalarBytes) {
    LOG_ERROR(
        "Signature r value too large for P256 (have = %d bytes, max = %d "
        "bytes)",
        uj_signature.r_len, kP256ScalarBytes);
    return false;
  }
  if (uj_signature.s_len > kP256ScalarBytes) {
    LOG_ERROR(
        "Signature s value too large for P256 (have = %d bytes, max = %d "
        "bytes)",
        uj_signature.s_len, kP256ScalarBytes);
    return false;
  }

  memset(signature_p256, 0, kP256ScalarBytes * 2);
  memcpy((uint8_t *)signature_p256, uj_signature.r, uj_signature.r_len);
  memcpy((uint8_t *)signature_p256 + kP256ScalarBytes, uj_signature.s,
         uj_signature.s_len);
  *signature_mut = OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, signature_p256,
                                     kP256ScalarWords * 2);

  return true;
}

int set_nist_p384_params(cryptotest_ecdsa_coordinate_t uj_qx,
                         cryptotest_ecdsa_coordinate_t uj_qy,
                         cryptotest_ecdsa_signature_t uj_signature,
                         otcrypto_unblinded_key_t *public_key,
                         uint32_t *signature_p384, uint32_t *pub_p384,
                         otcrypto_word32_buf_t *signature_mut,
                         size_t *digest_len) {
  if (uj_qx.coordinate_len > kP384CoordBytes) {
    LOG_ERROR(
        "Coordinate value qx too large for P384 (have = %d bytes, max = %d "
        "bytes)",
        uj_qx.coordinate_len, kP384CoordBytes);
    return false;
  }
  if (uj_qy.coordinate_len > kP384CoordBytes) {
    LOG_ERROR(
        "Coordinate value qy too large for P384 (have = %d bytes, max = %d "
        "bytes)",
        uj_qy.coordinate_len, kP384CoordBytes);
    return false;
  }

  uint32_t x[kP384CoordWords] = {0};
  uint32_t y[kP384CoordWords] = {0};
  memcpy(x, uj_qx.coordinate, uj_qx.coordinate_len);
  memcpy(y, uj_qy.coordinate, uj_qy.coordinate_len);

  public_key->key_mode = kOtcryptoKeyModeEcdsaP384;
  public_key->key_length = kP384CoordBytes * 2;
  public_key->key = pub_p384;

  otcrypto_const_word32_buf_t x_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, x, kP384CoordWords);
  otcrypto_const_word32_buf_t y_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, y, kP384CoordWords);
  if (otcrypto_ecc_p384_public_key_import(x_buf, y_buf, public_key).value !=
      kOtcryptoStatusValueOk) {
    return false;
  }

  *digest_len = kP384ScalarWords;
  if (uj_signature.r_len > kP384ScalarBytes) {
    LOG_ERROR(
        "Signature r value too large for P384 (have = %d bytes, max = %d "
        "bytes)",
        uj_signature.r_len, kP384ScalarBytes);
    return false;
  }
  if (uj_signature.s_len > kP384ScalarBytes) {
    LOG_ERROR(
        "Signature s value too large for P384 (have = %d bytes, max = %d "
        "bytes)",
        uj_signature.s_len, kP384ScalarBytes);
    return false;
  }

  memset(signature_p384, 0, kP384ScalarBytes * 2);
  memcpy((uint8_t *)signature_p384, uj_signature.r, uj_signature.r_len);
  memcpy((uint8_t *)signature_p384 + kP384ScalarBytes, uj_signature.s,
         uj_signature.s_len);
  *signature_mut = OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, signature_p384,
                                     kP384ScalarWords * 2);

  return true;
}

status_t interpret_verification_result(ujson_t *uj,
                                       hardened_bool_t *verification_result) {
  cryptotest_ecdsa_verify_output_t uj_output;
  switch (*verification_result) {
    case kHardenedBoolFalse:
      uj_output = kCryptotestEcdsaVerifyOutputFailure;
      break;
    case kHardenedBoolTrue:
      uj_output = kCryptotestEcdsaVerifyOutputSuccess;
      break;
    default:
      LOG_ERROR("Unexpected result value from otcrypto_ecdsa_verify: %d",
                verification_result);
      return INTERNAL();
  }
  RESP_OK(ujson_serialize_cryptotest_ecdsa_verify_output_t, uj, &uj_output);
  return OK_STATUS(0);
}

status_t interpret_verify_status(ujson_t *uj, otcrypto_status_t status,
                                 hardened_bool_t *verification_result) {
  cryptotest_ecdsa_verify_output_t uj_output;
  switch (status.value) {
    case kOtcryptoStatusValueOk:
      return interpret_verification_result(uj, verification_result);
    case kOtcryptoStatusValueBadArgs:
      // Some ECDSA test vectors test invalid inputs. If cryptolib
      // returns an invalid input code, we simply respond with
      // "validation failed". Otherwise, we error out.
      uj_output = kCryptotestEcdsaVerifyOutputFailure;
      RESP_OK(ujson_serialize_cryptotest_ecdsa_verify_output_t, uj, &uj_output);
      return OK_STATUS(0);
    default:
      LOG_ERROR(
          "Unexpected status value returned from otcrypto_ecdsa_verify: "
          "0x%x",
          status.value);
      return INTERNAL();
  }
}

static status_t import_p256_private_key(
    const cryptotest_ecdsa_private_key_t *uj_private_key, uint32_t *keyblob,
    size_t keyblob_bytes, otcrypto_blinded_key_t *private_key) {
  const otcrypto_key_config_t kP256PrivateKeyConfig = {
      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeEcdsaP256,
      .key_length = kP256PrivateKeyBytes,
      .hw_backed = kHardenedBoolFalse,
      .exportable = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t share0[kP256MaskedScalarShareWords] = {0};
  uint32_t share1[kP256MaskedScalarShareWords] = {0};
  memcpy(share0, uj_private_key->d0, uj_private_key->d0_len);
  memcpy(share1, uj_private_key->d1, uj_private_key->d1_len);

  otcrypto_const_word32_buf_t share0_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_word32_buf_t, share0, kP256MaskedScalarShareWords);
  otcrypto_const_word32_buf_t share1_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_word32_buf_t, share1, kP256MaskedScalarShareWords);

  *private_key = (otcrypto_blinded_key_t){
      .config = kP256PrivateKeyConfig,
      .keyblob_length = keyblob_bytes,
      .keyblob = keyblob,
  };

  otcrypto_status_t import_status =
      otcrypto_ecc_p256_private_key_import(share0_buf, share1_buf, private_key);
  if (import_status.value != kOtcryptoStatusValueOk) {
    return INTERNAL(import_status.value);
  }
  return OK_STATUS(0);
}

static status_t import_p384_private_key(
    const cryptotest_ecdsa_private_key_t *uj_private_key, uint32_t *keyblob,
    size_t keyblob_bytes, otcrypto_blinded_key_t *private_key) {
  const otcrypto_key_config_t kP384PrivateKeyConfig = {
      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeEcdsaP384,
      .key_length = kP384PrivateKeyBytes,
      .hw_backed = kHardenedBoolFalse,
      .exportable = kHardenedBoolFalse,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  uint32_t share0[kP384MaskedScalarShareWords] = {0};
  uint32_t share1[kP384MaskedScalarShareWords] = {0};
  memcpy(share0, uj_private_key->d0, uj_private_key->d0_len);
  memcpy(share1, uj_private_key->d1, uj_private_key->d1_len);

  otcrypto_const_word32_buf_t share0_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_word32_buf_t, share0, kP384MaskedScalarShareWords);
  otcrypto_const_word32_buf_t share1_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_word32_buf_t, share1, kP384MaskedScalarShareWords);

  *private_key = (otcrypto_blinded_key_t){
      .config = kP384PrivateKeyConfig,
      .keyblob_length = keyblob_bytes,
      .keyblob = keyblob,
  };

  otcrypto_status_t import_status =
      otcrypto_ecc_p384_private_key_import(share0_buf, share1_buf, private_key);
  if (import_status.value != kOtcryptoStatusValueOk) {
    return INTERNAL(import_status.value);
  }
  return OK_STATUS(0);
}

static status_t send_ecdsa_signature(
    ujson_t *uj, const otcrypto_word32_buf_t *signature_mut,
    size_t scalar_bytes, cryptotest_ecdsa_signature_t *uj_signature) {
  memset(uj_signature->r, 0, ECDSA_CMD_MAX_SIGNATURE_SCALAR_BYTES);
  memset(uj_signature->s, 0, ECDSA_CMD_MAX_SIGNATURE_SCALAR_BYTES);

  const uint8_t *sig_bytes = (const uint8_t *)signature_mut->data;
  memcpy(uj_signature->r, sig_bytes, scalar_bytes);
  uj_signature->r_len = scalar_bytes;
  memcpy(uj_signature->s, sig_bytes + scalar_bytes, scalar_bytes);
  uj_signature->s_len = scalar_bytes;
  RESP_OK(ujson_serialize_cryptotest_ecdsa_signature_t, uj, uj_signature);
  return OK_STATUS(0);
}

status_t p256_sign(ujson_t *uj, cryptotest_ecdsa_private_key_t *uj_private_key,
                   otcrypto_unblinded_key_t *public_key,
                   otcrypto_hash_digest_t message_digest,
                   otcrypto_word32_buf_t signature_mut,
                   cryptotest_ecdsa_signature_t *uj_signature) {
  uint32_t keyblob[kP256MaskedScalarTotalShareBytes / sizeof(uint32_t)];
  otcrypto_blinded_key_t private_key;
  TRY(import_p256_private_key(uj_private_key, keyblob, sizeof(keyblob),
                              &private_key));

  otcrypto_status_t status;
  CRYPTOTEST_MEASURE_CYCLES(
      uj_signature->cycles,
      status = otcrypto_ecdsa_p256_sign_verify(&private_key, public_key,
                                               message_digest, &signature_mut));
  if (status.value != kOtcryptoStatusValueOk) {
    return INTERNAL(status.value);
  }

  return send_ecdsa_signature(uj, &signature_mut, kP256ScalarBytes,
                              uj_signature);
}

status_t p384_sign(ujson_t *uj, cryptotest_ecdsa_private_key_t *uj_private_key,
                   otcrypto_unblinded_key_t *public_key,
                   otcrypto_hash_digest_t message_digest,
                   otcrypto_word32_buf_t signature_mut,
                   cryptotest_ecdsa_signature_t *uj_signature) {
  uint32_t keyblob[kP384MaskedScalarTotalShareBytes / sizeof(uint32_t)];
  otcrypto_blinded_key_t private_key;
  TRY(import_p384_private_key(uj_private_key, keyblob, sizeof(keyblob),
                              &private_key));

  otcrypto_status_t status;
  CRYPTOTEST_MEASURE_CYCLES(
      uj_signature->cycles,
      status = otcrypto_ecdsa_p384_sign_verify(&private_key, public_key,
                                               message_digest, &signature_mut));
  if (status.value != kOtcryptoStatusValueOk) {
    return INTERNAL(status.value);
  }

  return send_ecdsa_signature(uj, &signature_mut, kP384ScalarBytes,
                              uj_signature);
}

static status_t ecdsa_hash_sign(ujson_t *uj, cryptotest_ecdsa_curve_t uj_curve,
                                otcrypto_hash_mode_t mode,
                                const otcrypto_const_byte_buf_t *msg,
                                const cryptotest_ecdsa_private_key_t *uj_priv,
                                const otcrypto_unblinded_key_t *public_key,
                                otcrypto_word32_buf_t signature_mut,
                                cryptotest_ecdsa_signature_t *uj_signature) {
  otcrypto_hash_context_t ctx;
  otcrypto_status_t status = otcrypto_hash_init(&ctx, mode);
  if (status.value != kOtcryptoStatusValueOk) {
    return INTERNAL(status.value);
  }
  status = otcrypto_hash_update(&ctx, msg);
  if (status.value != kOtcryptoStatusValueOk) {
    return INTERNAL(status.value);
  }

  size_t scalar_bytes;
  switch (uj_curve) {
    case kCryptotestEcdsaCurveP256: {
      uint32_t keyblob[kP256MaskedScalarTotalShareBytes / sizeof(uint32_t)];
      otcrypto_blinded_key_t private_key;
      TRY(import_p256_private_key(uj_priv, keyblob, sizeof(keyblob),
                                  &private_key));
      status = otcrypto_ecdsa_p256_hash_sign_verify_final(
          &private_key, public_key, &ctx, &signature_mut);
      scalar_bytes = kP256ScalarBytes;
      break;
    }
    case kCryptotestEcdsaCurveP384: {
      uint32_t keyblob[kP384MaskedScalarTotalShareBytes / sizeof(uint32_t)];
      otcrypto_blinded_key_t private_key;
      TRY(import_p384_private_key(uj_priv, keyblob, sizeof(keyblob),
                                  &private_key));
      status = otcrypto_ecdsa_p384_hash_sign_verify_final(
          &private_key, public_key, &ctx, &signature_mut);
      scalar_bytes = kP384ScalarBytes;
      break;
    }
    default:
      LOG_ERROR("Unsupported ECC curve: %d", uj_curve);
      return INVALID_ARGUMENT();
  }
  if (status.value != kOtcryptoStatusValueOk) {
    return INTERNAL(status.value);
  }

  return send_ecdsa_signature(uj, &signature_mut, scalar_bytes, uj_signature);
}

static status_t ecdsa_hash_verify(
    ujson_t *uj, cryptotest_ecdsa_curve_t uj_curve, otcrypto_hash_mode_t mode,
    const otcrypto_const_byte_buf_t *msg,
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_const_word32_buf_t *signature) {
  hardened_bool_t verification_result = kHardenedBoolFalse;
  otcrypto_hash_context_t ctx;
  otcrypto_status_t status = otcrypto_hash_init(&ctx, mode);
  if (status.value != kOtcryptoStatusValueOk) {
    return interpret_verify_status(uj, status, &verification_result);
  }
  status = otcrypto_hash_update(&ctx, msg);
  if (status.value != kOtcryptoStatusValueOk) {
    return interpret_verify_status(uj, status, &verification_result);
  }

  switch (uj_curve) {
    case kCryptotestEcdsaCurveP256:
      status = otcrypto_ecdsa_p256_hash_verify_final(
          public_key, &ctx, signature, &verification_result);
      break;
    case kCryptotestEcdsaCurveP384:
      status = otcrypto_ecdsa_p384_hash_verify_final(
          public_key, &ctx, signature, &verification_result);
      break;
    default:
      LOG_ERROR("Unsupported ECC curve: %d", uj_curve);
      return INVALID_ARGUMENT();
  }
  return interpret_verify_status(uj, status, &verification_result);
}

static status_t handle_ecdsa_hash(
    ujson_t *uj, cryptotest_ecdsa_hash_alg_t uj_hash_alg,
    const cryptotest_ecdsa_message_t *uj_message) {
  size_t digest_words;
  otcrypto_status_t (*hash_fn)(const otcrypto_const_byte_buf_t *,
                               otcrypto_hash_digest_t *);
  switch (uj_hash_alg) {
    case kCryptotestEcdsaHashAlgSha256:
      digest_words = 256 / 32;
      hash_fn = otcrypto_sha2_256;
      break;
    case kCryptotestEcdsaHashAlgSha384:
      digest_words = 384 / 32;
      hash_fn = otcrypto_sha2_384;
      break;
    case kCryptotestEcdsaHashAlgSha512:
      digest_words = 512 / 32;
      hash_fn = otcrypto_sha2_512;
      break;
    case kCryptotestEcdsaHashAlgSha3_256:
      digest_words = 256 / 32;
      hash_fn = otcrypto_sha3_256;
      break;
    case kCryptotestEcdsaHashAlgSha3_384:
      digest_words = 384 / 32;
      hash_fn = otcrypto_sha3_384;
      break;
    case kCryptotestEcdsaHashAlgSha3_512:
      digest_words = 512 / 32;
      hash_fn = otcrypto_sha3_512;
      break;
    default:
      LOG_ERROR("Unsupported hash algorithm for ECDSA: %d", uj_hash_alg);
      return INVALID_ARGUMENT();
  }

  uint8_t msg_buf[uj_message->input_len];
  memcpy(msg_buf, uj_message->input, uj_message->input_len);
  const otcrypto_const_byte_buf_t msg = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, msg_buf, uj_message->input_len);

  uint32_t digest_buf[digest_words];
  memset(digest_buf, 0, digest_words * sizeof(uint32_t));
  otcrypto_hash_digest_t digest = {
      .data = digest_buf,
      .len = digest_words,
  };
  otcrypto_status_t status = hash_fn(&msg, &digest);
  if (status.value != kOtcryptoStatusValueOk) {
    LOG_ERROR("Hash operation failed with status 0x%x", status.value);
    return INTERNAL(status.value);
  }

  cryptotest_ecdsa_hash_digest_t uj_digest;
  uj_digest.digest_len = digest_words * sizeof(uint32_t);
  memcpy(uj_digest.digest, digest_buf, uj_digest.digest_len);
  RESP_OK(ujson_serialize_cryptotest_ecdsa_hash_digest_t, uj, &uj_digest);
  return OK_STATUS(0);
}

static status_t handle_ecdsa_keygen(ujson_t *uj,
                                    cryptotest_ecdsa_curve_t uj_curve) {
  const otcrypto_key_config_t kP256ExportableKeyConfig = {
      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeEcdsaP256,
      .key_length = kP256PrivateKeyBytes,
      .hw_backed = kHardenedBoolFalse,
      .exportable = kHardenedBoolTrue,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  const otcrypto_key_config_t kP384ExportableKeyConfig = {
      .version = otcrypto_lib_version(),
      .key_mode = kOtcryptoKeyModeEcdsaP384,
      .key_length = kP384PrivateKeyBytes,
      .hw_backed = kHardenedBoolFalse,
      .exportable = kHardenedBoolTrue,
      .security_level = kOtcryptoKeySecurityLevelLow,
  };
  cryptotest_ecdsa_keygen_resp_t resp;
  memset(&resp, 0, sizeof(resp));

  if (uj_curve == kCryptotestEcdsaCurveP256) {
    uint32_t keyblob[kP256MaskedScalarTotalShareBytes / sizeof(uint32_t)];
    otcrypto_blinded_key_t priv = {
        .config = kP256ExportableKeyConfig,
        .keyblob_length = sizeof(keyblob),
        .keyblob = keyblob,
    };
    uint32_t pub_buf[kP256CoordWords * 2];
    otcrypto_unblinded_key_t pub = {
        .key_mode = kOtcryptoKeyModeEcdsaP256,
        .key_length = kP256CoordBytes * 2,
        .key = pub_buf,
    };
    otcrypto_status_t status;
    CRYPTOTEST_MEASURE_CYCLES(resp.cycles,
                              status = otcrypto_ecdsa_p256_keygen(&priv, &pub));
    if (status.value != kOtcryptoStatusValueOk) {
      LOG_ERROR("otcrypto_ecdsa_p256_keygen failed: 0x%x", status.value);
      return INTERNAL(status.value);
    }

    uint32_t d0[kP256MaskedScalarShareWords];
    uint32_t d1[kP256MaskedScalarShareWords];
    otcrypto_word32_buf_t d0_buf = OTCRYPTO_MAKE_BUF(
        otcrypto_word32_buf_t, d0, kP256MaskedScalarShareWords);
    otcrypto_word32_buf_t d1_buf = OTCRYPTO_MAKE_BUF(
        otcrypto_word32_buf_t, d1, kP256MaskedScalarShareWords);
    status = otcrypto_ecc_p256_private_key_export(&priv, &d0_buf, &d1_buf);
    if (status.value != kOtcryptoStatusValueOk) {
      LOG_ERROR("otcrypto_ecc_p256_private_key_export failed: 0x%x",
                status.value);
      return INTERNAL(status.value);
    }

    uint32_t qx[kP256CoordWords];
    uint32_t qy[kP256CoordWords];
    otcrypto_word32_buf_t qx_buf =
        OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, qx, kP256CoordWords);
    otcrypto_word32_buf_t qy_buf =
        OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, qy, kP256CoordWords);
    status = otcrypto_ecc_p256_public_key_export(&pub, &qx_buf, &qy_buf);
    if (status.value != kOtcryptoStatusValueOk) {
      LOG_ERROR("otcrypto_ecc_p256_public_key_export failed: 0x%x",
                status.value);
      return INTERNAL(status.value);
    }

    resp.qx_len = kP256CoordBytes;
    memcpy(resp.qx, qx, kP256CoordBytes);
    resp.qy_len = kP256CoordBytes;
    memcpy(resp.qy, qy, kP256CoordBytes);
    resp.d0_len = kP256MaskedScalarShareBytes;
    memcpy(resp.d0, d0, kP256MaskedScalarShareBytes);
    resp.d1_len = kP256MaskedScalarShareBytes;
    memcpy(resp.d1, d1, kP256MaskedScalarShareBytes);
    uint32_t d_scalar[kP256ScalarWords];
    unmask_scalar_mod(d0, d1, kP256MaskedScalarShareWords, kP256OrderLE,
                      kP256ScalarWords, d_scalar);
    resp.d_len = kP256ScalarBytes;
    memcpy(resp.d, d_scalar, kP256ScalarBytes);
  } else if (uj_curve == kCryptotestEcdsaCurveP384) {
    uint32_t keyblob[kP384MaskedScalarTotalShareBytes / sizeof(uint32_t)];
    otcrypto_blinded_key_t priv = {
        .config = kP384ExportableKeyConfig,
        .keyblob_length = sizeof(keyblob),
        .keyblob = keyblob,
    };
    uint32_t pub_buf[kP384CoordWords * 2];
    otcrypto_unblinded_key_t pub = {
        .key_mode = kOtcryptoKeyModeEcdsaP384,
        .key_length = kP384CoordBytes * 2,
        .key = pub_buf,
    };
    otcrypto_status_t status;
    CRYPTOTEST_MEASURE_CYCLES(resp.cycles,
                              status = otcrypto_ecdsa_p384_keygen(&priv, &pub));
    if (status.value != kOtcryptoStatusValueOk) {
      LOG_ERROR("otcrypto_ecdsa_p384_keygen failed: 0x%x", status.value);
      return INTERNAL(status.value);
    }

    uint32_t d0[kP384MaskedScalarShareWords];
    uint32_t d1[kP384MaskedScalarShareWords];
    otcrypto_word32_buf_t d0_buf = OTCRYPTO_MAKE_BUF(
        otcrypto_word32_buf_t, d0, kP384MaskedScalarShareWords);
    otcrypto_word32_buf_t d1_buf = OTCRYPTO_MAKE_BUF(
        otcrypto_word32_buf_t, d1, kP384MaskedScalarShareWords);
    status = otcrypto_ecc_p384_private_key_export(&priv, &d0_buf, &d1_buf);
    if (status.value != kOtcryptoStatusValueOk) {
      LOG_ERROR("otcrypto_ecc_p384_private_key_export failed: 0x%x",
                status.value);
      return INTERNAL(status.value);
    }

    uint32_t qx[kP384CoordWords];
    uint32_t qy[kP384CoordWords];
    otcrypto_word32_buf_t qx_buf =
        OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, qx, kP384CoordWords);
    otcrypto_word32_buf_t qy_buf =
        OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, qy, kP384CoordWords);
    status = otcrypto_ecc_p384_public_key_export(&pub, &qx_buf, &qy_buf);
    if (status.value != kOtcryptoStatusValueOk) {
      LOG_ERROR("otcrypto_ecc_p384_public_key_export failed: 0x%x",
                status.value);
      return INTERNAL(status.value);
    }

    resp.qx_len = kP384CoordBytes;
    memcpy(resp.qx, qx, kP384CoordBytes);
    resp.qy_len = kP384CoordBytes;
    memcpy(resp.qy, qy, kP384CoordBytes);
    resp.d0_len = kP384MaskedScalarShareBytes;
    memcpy(resp.d0, d0, kP384MaskedScalarShareBytes);
    resp.d1_len = kP384MaskedScalarShareBytes;
    memcpy(resp.d1, d1, kP384MaskedScalarShareBytes);
    uint32_t d_scalar[kP384ScalarWords];
    unmask_scalar_mod(d0, d1, kP384MaskedScalarShareWords, kP384OrderLE,
                      kP384ScalarWords, d_scalar);
    resp.d_len = kP384ScalarBytes;
    memcpy(resp.d, d_scalar, kP384ScalarBytes);
  } else {
    LOG_ERROR("Unsupported ECC curve for keygen: %d", uj_curve);
    return INVALID_ARGUMENT();
  }

  RESP_OK(ujson_serialize_cryptotest_ecdsa_keygen_resp_t, uj, &resp);
  return OK_STATUS(0);
}

status_t handle_ecdsa(ujson_t *uj) {
  cryptotest_ecdsa_operation_t uj_op;
  cryptotest_ecdsa_hash_alg_t uj_hash_alg;

  TRY(ujson_deserialize_cryptotest_ecdsa_operation_t(uj, &uj_op));

  if (uj_op == kCryptotestEcdsaOperationKeyGen) {
    cryptotest_ecdsa_curve_t uj_curve;
    TRY(ujson_deserialize_cryptotest_ecdsa_curve_t(uj, &uj_curve));
    return handle_ecdsa_keygen(uj, uj_curve);
  }

  TRY(ujson_deserialize_cryptotest_ecdsa_hash_alg_t(uj, &uj_hash_alg));

  if (uj_op == kCryptotestEcdsaOperationHash) {
    cryptotest_ecdsa_message_t uj_message;
    TRY(ujson_deserialize_cryptotest_ecdsa_message_t(uj, &uj_message));
    return handle_ecdsa_hash(uj, uj_hash_alg, &uj_message);
  }

  // Sign / Verify: read remaining parameters.
  cryptotest_ecdsa_curve_t uj_curve;
  cryptotest_ecdsa_message_t uj_message;
  cryptotest_ecdsa_signature_t uj_signature;
  cryptotest_ecdsa_coordinate_t uj_qx;
  cryptotest_ecdsa_coordinate_t uj_qy;
  cryptotest_ecdsa_private_key_t uj_private_key;

  TRY(ujson_deserialize_cryptotest_ecdsa_curve_t(uj, &uj_curve));
  TRY(ujson_deserialize_cryptotest_ecdsa_message_t(uj, &uj_message));
  TRY(ujson_deserialize_cryptotest_ecdsa_signature_t(uj, &uj_signature));
  TRY(ujson_deserialize_cryptotest_ecdsa_coordinate_t(uj, &uj_qx));
  TRY(ujson_deserialize_cryptotest_ecdsa_coordinate_t(uj, &uj_qy));
  TRY(ujson_deserialize_cryptotest_ecdsa_private_key_t(uj, &uj_private_key));

  otcrypto_unblinded_key_t public_key;
  size_t digest_len;

  otcrypto_word32_buf_t signature_mut;
  int success;
  uint32_t signature_p256[kP256ScalarWords * 2];
  uint32_t signature_p384[kP384ScalarWords * 2];
  uint32_t pub_p256[kP256CoordWords * 2];
  uint32_t pub_p384[kP384CoordWords * 2];

  switch (uj_curve) {
    case kCryptotestEcdsaCurveP256:
      success = set_nist_p256_params(uj_qx, uj_qy, uj_signature, &public_key,
                                     signature_p256, pub_p256, &signature_mut,
                                     &digest_len);
      if (!success) {
        return INVALID_ARGUMENT();
      }
      break;
    case kCryptotestEcdsaCurveP384:
      success = set_nist_p384_params(uj_qx, uj_qy, uj_signature, &public_key,
                                     signature_p384, pub_p384, &signature_mut,
                                     &digest_len);
      if (!success) {
        return INVALID_ARGUMENT();
      }
      break;
    default:
      LOG_ERROR("Unsupported ECC curve: %d", uj_curve);
      return INVALID_ARGUMENT();
  }

  otcrypto_const_word32_buf_t signature = OTCRYPTO_MAKE_BUF(
      otcrypto_const_word32_buf_t, signature_mut.data, signature_mut.len);

  otcrypto_hash_mode_t mode;
  size_t hash_digest_words;
  switch (uj_hash_alg) {
    case kCryptotestEcdsaHashAlgSha256:
      mode = kOtcryptoHashModeSha256;
      hash_digest_words = 256 / 32;
      break;
    case kCryptotestEcdsaHashAlgSha384:
      mode = kOtcryptoHashModeSha384;
      hash_digest_words = 384 / 32;
      break;
    case kCryptotestEcdsaHashAlgSha512:
      mode = kOtcryptoHashModeSha512;
      hash_digest_words = 512 / 32;
      break;
    case kCryptotestEcdsaHashAlgSha3_256:
      mode = kOtcryptoHashModeSha3_256;
      hash_digest_words = 256 / 32;
      break;
    case kCryptotestEcdsaHashAlgSha3_384:
      mode = kOtcryptoHashModeSha3_384;
      hash_digest_words = 384 / 32;
      break;
    case kCryptotestEcdsaHashAlgSha3_512:
      mode = kOtcryptoHashModeSha3_512;
      hash_digest_words = 512 / 32;
      break;
    default:
      LOG_ERROR("Unrecognized ECDSA hash mode: %d", uj_hash_alg);
      return INVALID_ARGUMENT();
  }
  if (uj_op == kCryptotestEcdsaOperationHashSign) {
    const otcrypto_const_byte_buf_t raw_msg = OTCRYPTO_MAKE_BUF(
        otcrypto_const_byte_buf_t, (const uint8_t *)uj_message.input,
        uj_message.input_len);
    return ecdsa_hash_sign(uj, uj_curve, mode, &raw_msg, &uj_private_key,
                           &public_key, signature_mut, &uj_signature);
  }
  if (uj_op == kCryptotestEcdsaOperationHashVerify) {
    const otcrypto_const_byte_buf_t raw_msg = OTCRYPTO_MAKE_BUF(
        otcrypto_const_byte_buf_t, (const uint8_t *)uj_message.input,
        uj_message.input_len);
    return ecdsa_hash_verify(uj, uj_curve, mode, &raw_msg, &public_key,
                             &signature);
  }

  // The cryptolib requires message_digest.len == curve scalar words exactly.
  // Words are in MSW-first order, so:
  //   hash > curve: take the first digest_len words (leftmost/most-significant
  //                 bits)
  //   hash < curve: right-align the hash at the end of the buffer
  //                 (zero-pad high words)
  uint32_t message_buf[ECDSA_CMD_MAX_MESSAGE_WORDS];
  memset(message_buf, 0, digest_len * sizeof(uint32_t));
  if (hash_digest_words >= digest_len) {
    memcpy(message_buf, uj_message.input, digest_len * sizeof(uint32_t));
  } else {
    size_t offset_bytes = (digest_len - hash_digest_words) * sizeof(uint32_t);
    memcpy((uint8_t *)message_buf + offset_bytes, uj_message.input,
           uj_message.input_len);
  }
  const otcrypto_hash_digest_t message_digest = {
      .mode = mode,
      .len = digest_len,
      .data = message_buf,
  };

  switch (uj_op) {
    case kCryptotestEcdsaOperationSign: {
      switch (uj_curve) {
        case kCryptotestEcdsaCurveP256: {
          return p256_sign(uj, &uj_private_key, &public_key, message_digest,
                           signature_mut, &uj_signature);
        }
        case kCryptotestEcdsaCurveP384: {
          return p384_sign(uj, &uj_private_key, &public_key, message_digest,
                           signature_mut, &uj_signature);
        }
        default:
          LOG_ERROR("Unsupported ECC curve: %d", uj_curve);
          return INVALID_ARGUMENT();
      }
      break;
    }
    case kCryptotestEcdsaOperationVerify: {
      hardened_bool_t verification_result = kHardenedBoolFalse;
      otcrypto_status_t status;
      switch (uj_curve) {
        case kCryptotestEcdsaCurveP256: {
          status = otcrypto_ecdsa_p256_verify(&public_key, message_digest,
                                              &signature, &verification_result);
          break;
        }
        case kCryptotestEcdsaCurveP384: {
          status = otcrypto_ecdsa_p384_verify(&public_key, message_digest,
                                              &signature, &verification_result);
          break;
        }
        default:
          LOG_ERROR("Unsupported ECC curve: %d", uj_curve);
          return INVALID_ARGUMENT();
      }
      return interpret_verify_status(uj, status, &verification_result);
    }
    case kCryptotestEcdsaOperationVerifyTimed: {
      hardened_bool_t verification_result = kHardenedBoolFalse;
      otcrypto_status_t status;
      cryptotest_ecdsa_verify_timed_output_t uj_output = {0};
      switch (uj_curve) {
        case kCryptotestEcdsaCurveP256: {
          CRYPTOTEST_MEASURE_CYCLES(uj_output.cycles,
                                    status = otcrypto_ecdsa_p256_verify(
                                        &public_key, message_digest, &signature,
                                        &verification_result));
          break;
        }
        case kCryptotestEcdsaCurveP384: {
          CRYPTOTEST_MEASURE_CYCLES(uj_output.cycles,
                                    status = otcrypto_ecdsa_p384_verify(
                                        &public_key, message_digest, &signature,
                                        &verification_result));
          break;
        }
        default:
          LOG_ERROR("Unsupported ECC curve: %d", uj_curve);
          return INVALID_ARGUMENT();
      }
      if (status.value != kOtcryptoStatusValueOk &&
          status.value != kOtcryptoStatusValueBadArgs) {
        LOG_ERROR(
            "Unexpected status value returned from otcrypto_ecdsa_verify: "
            "0x%x",
            status.value);
        return INTERNAL();
      }
      if (status.value == kOtcryptoStatusValueOk &&
          verification_result != kHardenedBoolTrue &&
          verification_result != kHardenedBoolFalse) {
        LOG_ERROR("Unexpected result value from otcrypto_ecdsa_verify: 0x%x",
                  verification_result);
        return INTERNAL();
      }
      uj_output.ok = (status.value == kOtcryptoStatusValueOk &&
                      verification_result == kHardenedBoolTrue);
      uj_output.status =
          uj_output.ok ? kCryptotestStatusOk : kCryptotestStatusFail;
      RESP_OK(ujson_serialize_cryptotest_ecdsa_verify_timed_output_t, uj,
              &uj_output);
      return OK_STATUS(0);
    }
    default:
      LOG_ERROR("Unrecognized ECDSA operation: %d", uj_op);
      return INVALID_ARGUMENT();
  }
  return OK_STATUS(0);
}
