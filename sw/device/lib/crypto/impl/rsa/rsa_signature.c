// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/impl/rsa/rsa_signature.h"

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/math.h"
#include "sw/device/lib/crypto/drivers/entropy.h"
#include "sw/device/lib/crypto/drivers/rv_core_ibex.h"
#include "sw/device/lib/crypto/impl/cmvp.h"
#include "sw/device/lib/crypto/impl/hash.h"
#include "sw/device/lib/crypto/impl/rsa/rsa_padding.h"
#include "sw/device/lib/crypto/impl/rsa/run_rsa.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('r', 's', 'v')

/**
 * Ensure that the digest type matches the length and is supported.
 *
 * Accepts only SHA-2 and SHA-3 family hash functions (XOFs such as SHAKE are
 * not currently supported for RSA). Returns an error if the digest type is
 * unsupported or the digest buffer is the wrong length.
 *
 * @param digest Message digest to check.
 * @return Result of the operation (OK or BAD_ARGS).
 */
OT_WARN_UNUSED_RESULT
static status_t digest_check(const otcrypto_hash_digest_t digest,
                             const rsa_signature_padding_t padding_mode,
                             size_t encoded_message_len) {
  if (launder32(padding_mode) == kRsaSignaturePaddingNull) {
    HARDENED_CHECK_EQ(padding_mode, kRsaSignaturePaddingNull);
    size_t encoded_message_bytelen = encoded_message_len * sizeof(uint32_t);
    if (launder32(digest.mode) != kOtcryptoHashModeNull ||
        launder32(digest.len) != encoded_message_bytelen) {
      return OTCRYPTO_BAD_ARGS;
    }
    HARDENED_CHECK_EQ(digest.mode, kOtcryptoHashModeNull);
    HARDENED_CHECK_EQ(digest.len, encoded_message_bytelen);
    return OTCRYPTO_OK;
  }
  hash_info_t info;
  HARDENED_TRY(hash_info_get(digest.mode, &info));
  if (info.der_oid == NULL || (info.digest_wordlen != 0 && digest.len == 0)) {
    return OTCRYPTO_BAD_ARGS;
  }
  if (info.digest_wordlen == 0) {
    return (launder32(padding_mode) == kRsaSignaturePaddingPkcs1v15)
               ? OTCRYPTO_OK
               : OTCRYPTO_BAD_ARGS;
  }
  if (launderw(digest.len) != launderw(info.digest_wordlen)) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(digest.len, info.digest_wordlen);
  return OTCRYPTO_OK;
}

#ifdef FIPS_MODE
OT_WARN_UNUSED_RESULT
static status_t rsa_digest_check_fips(
    const otcrypto_hash_digest_t message_digest,
    const rsa_signature_padding_t padding_mode, size_t encoded_message_len) {
  if (launder32(message_digest.mode) == kOtcryptoHashModeNull) {
    HARDENED_CHECK_EQ(message_digest.mode, kOtcryptoHashModeNull);
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
    return OTCRYPTO_OK;
  }
  // Per NIST SP 800-57 Part 1 Table 3, the security strength of a hash function
  // for digital signatures (collision resistance) is half its output size (N/2
  // bits):
  //   - SHA3-224 (224-bit output)  -> 112-bit security strength
  //   - SHA-256 / SHA3-256 / SHAKE128 -> 128-bit security strength
  //   - SHA-384 / SHA3-384        -> 192-bit security strength (>= 150-bit)
  //   - SHA-512 / SHA3-512 / SHAKE256 -> 256-bit security strength
  //
  // Minimum digest output size (min_bits = 2 * required_security_strength):
  //   - RSA-2048 (112-bit strength) -> min_bits = 224
  //   - RSA-3072 (128-bit strength) -> min_bits = 256
  //   - RSA-4096 (150-bit strength) -> min_bits = 384
  size_t min_bits = 224;
  if (launder32(encoded_message_len) == kRsa3072NumWords) {
    min_bits = 256;
  } else if (launder32(encoded_message_len) == kRsa4096NumWords) {
    min_bits = 384;
  }

  // Get digest output size and check for XOF modes (SHAKE only allowed for
  // PSS).
  size_t digest_bits = message_digest.len * 32;
  if (launder32(message_digest.mode) == kOtcryptoHashXofModeShake128) {
    // COVERAGE (FI CM) Unreachable as digest_check already rejects XOF modes.
    digest_bits = 256;
    if (padding_mode != kRsaSignaturePaddingPss)
      return OTCRYPTO_BAD_ARGS;
  } else if (launder32(message_digest.mode) == kOtcryptoHashXofModeShake256) {
    // COVERAGE (FI CM) Unreachable as digest_check already rejects XOF modes.
    digest_bits = 512;
    if (padding_mode != kRsaSignaturePaddingPss)
      return OTCRYPTO_BAD_ARGS;
  }

  if (digest_bits < min_bits) {
    return OTCRYPTO_BAD_ARGS;
  }

  return OTCRYPTO_OK;
}
#endif

/**
 * Encode the message with the provided padding mode and hash function.
 *
 * @param message_digest Message digest to encode.
 * @param padding_mode Signature padding mode.
 * @param encoded_message_len Encoded message length in 32-bit words.
 * @param[out] encoded_message Encoded message.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
static status_t message_encode(const otcrypto_hash_digest_t message_digest,
                               const rsa_signature_padding_t padding_mode,
                               size_t encoded_message_len,
                               uint32_t *encoded_message) {
  // Check that the digest length is OK.
  HARDENED_TRY(digest_check(message_digest, padding_mode, encoded_message_len));
#ifdef FIPS_MODE
  HARDENED_TRY(
      rsa_digest_check_fips(message_digest, padding_mode, encoded_message_len));
#endif

  switch (launder32(padding_mode)) {
    case kRsaSignaturePaddingPkcs1v15:
      HARDENED_CHECK_EQ(padding_mode, kRsaSignaturePaddingPkcs1v15);
      return rsa_padding_pkcs1v15_encode(message_digest, encoded_message_len,
                                         encoded_message);
    case kRsaSignaturePaddingPss: {
      HARDENED_CHECK_EQ(padding_mode, kRsaSignaturePaddingPss);
      // Generate a random salt value whose length matches the digest length.
      uint32_t salt[message_digest.len];
      HARDENED_TRY(entropy_csrng_instantiate(
          /*disable_trng_input=*/kHardenedBoolFalse, /*seed_material=*/NULL));
      HARDENED_TRY(entropy_csrng_generate(/*seed_material=*/NULL, salt,
                                          ARRAYSIZE(salt),
                                          /*fips_check=*/kHardenedBoolTrue));
      return rsa_padding_pss_encode(message_digest, salt, ARRAYSIZE(salt),
                                    encoded_message_len, encoded_message);
    }
    case kRsaSignaturePaddingNull:
      HARDENED_CHECK_EQ(padding_mode, kRsaSignaturePaddingNull);
      return hardened_memcpy(encoded_message, message_digest.data,
                             encoded_message_len);
    default:
      // Unrecognized padding mode.
      // COVERAGE (MISSING) We only provide inputs with correct padding modes.
      return OTCRYPTO_BAD_ARGS;
  }

  // Unreachable.
  HARDENED_TRAP();
  // COVERAGE (FI CM) Unreachable code, checked against fault injections.
  return OTCRYPTO_FATAL_ERR;
}

/**
 * Check if the encoded message represents the message.
 *
 * If the encoded message does not match the message, this function will return
 * an OK status and write `kHardenedBoolFalse` into the result buffer. The
 * caller should not interpret an OK status as a match between the encoded and
 * raw messages, since the status return value is reserved for operational or
 * logical error codes.
 *
 * @param message_digest Message digest to verify.
 * @param padding_mode Signature padding mode.
 * @param encoded_message Encoded message.
 * @param encoded_message_len Encoded message length in 32-bit words.
 * @param[out] result True if the check passed.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
static status_t encoded_message_verify(
    const otcrypto_hash_digest_t message_digest,
    const rsa_signature_padding_t padding_mode, uint32_t *encoded_message,
    const size_t encoded_message_len, hardened_bool_t *result) {
  // Check that the digest length is OK.
  HARDENED_TRY(digest_check(message_digest, padding_mode, encoded_message_len));
#ifdef FIPS_MODE
  HARDENED_TRY(
      rsa_digest_check_fips(message_digest, padding_mode, encoded_message_len));
#endif

  switch (launder32(padding_mode)) {
    case kRsaSignaturePaddingPkcs1v15:
      HARDENED_CHECK_EQ(padding_mode, kRsaSignaturePaddingPkcs1v15);
      return rsa_padding_pkcs1v15_verify(message_digest, encoded_message,
                                         encoded_message_len, result);
    case kRsaSignaturePaddingPss:
      HARDENED_CHECK_EQ(padding_mode, kRsaSignaturePaddingPss);
      return rsa_padding_pss_verify(message_digest, encoded_message,
                                    encoded_message_len, result);
    case kRsaSignaturePaddingNull:
      HARDENED_CHECK_EQ(padding_mode, kRsaSignaturePaddingNull);
      *result = hardened_memeq(message_digest.data, encoded_message,
                               encoded_message_len);
      ibex_clear_rf();
      return OTCRYPTO_OK;
    default:
      // Unrecognized padding mode.
      // COVERAGE (MISSING) We only provide inputs with correct padding modes.
      return OTCRYPTO_BAD_ARGS;
  }

  // Unreachable.
  HARDENED_TRAP();
  // COVERAGE (FI CM) Unreachable code, checked against fault injections.
  return OTCRYPTO_FATAL_ERR;
}

status_t rsa_signature_key_mode_padding_check(
    otcrypto_key_mode_t key_mode, const rsa_signature_padding_t padding_mode) {
  otcrypto_key_mode_t expected = (otcrypto_key_mode_t)0;
  switch (launder32(padding_mode)) {
    case kRsaSignaturePaddingPkcs1v15:
      HARDENED_CHECK_EQ(padding_mode, kRsaSignaturePaddingPkcs1v15);
      expected = kOtcryptoKeyModeRsaSignPkcs;
      break;
    case kRsaSignaturePaddingPss:
      HARDENED_CHECK_EQ(padding_mode, kRsaSignaturePaddingPss);
      expected = kOtcryptoKeyModeRsaSignPss;
      break;
    case kRsaSignaturePaddingNull:
      HARDENED_CHECK_EQ(padding_mode, kRsaSignaturePaddingNull);
      expected = kOtcryptoKeyModeRsaRaw;
      break;
    default:
      OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
      return OTCRYPTO_BAD_ARGS;
  }
  if (launder32(key_mode) != expected) {
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(key_mode, expected);
  return OTCRYPTO_OK;
}

status_t rsa_signature_generate_start(
    rsa_size_t size, otcrypto_key_mode_t key_mode, const uint32_t *d0,
    const uint32_t *d1, uint32_t e, const uint32_t *n, uint32_t checksum,
    const otcrypto_hash_digest_t message_digest,
    const rsa_signature_padding_t padding_mode) {
  size_t num_words = 0;
  HARDENED_TRY(rsa_size_to_num_words(size, &num_words));
  HARDENED_CHECK_NE(num_words, 0);

  // Allocate maximum possible size to avoid VLAs. We allocate enough for
  // 4096, but will only utilize `num_words`.
  uint32_t encoded_message[kRsa4096NumWords];
  hardened_memshred(encoded_message, ARRAYSIZE(encoded_message));

  // Encode the message.
  HARDENED_TRY(
      message_encode(message_digest, padding_mode, num_words, encoded_message));

  // Start computing (encoded_message ^ d) mod n.
  return rsa_modexp_consttime_start(size, encoded_message, d0, d1, e, n,
                                    checksum, kRsaModexpOpSign, key_mode);
}

status_t rsa_signature_generate_finalize(rsa_size_t size, uint32_t *signature) {
  return rsa_modexp_finalize_size(kRsaModexpOpSign, size, signature);
}

status_t rsa_signature_verify_start(rsa_size_t size,
                                    otcrypto_key_mode_t key_mode, uint32_t e,
                                    const uint32_t *n,
                                    const uint32_t *signature) {
  // Start computing (sig ^ e) mod n with a variable-time exponentiation.
  return rsa_modexp_vartime_start(size, signature, e, n, kRsaModexpOpVerify,
                                  key_mode);
}

status_t rsa_signature_verify_finalize(
    const otcrypto_hash_digest_t message_digest,
    const rsa_signature_padding_t padding_mode, size_t *num_words_out,
    hardened_bool_t *verification_result) {
  // Wait for OTBN to complete and get the size and key_mode for this verify.
  size_t num_words;
  otcrypto_key_mode_t key_mode = (otcrypto_key_mode_t)0;
  HARDENED_TRY(rsa_modexp_wait(kRsaModexpOpVerify, &num_words, &key_mode));
  HARDENED_TRY(rsa_signature_key_mode_padding_check(key_mode, padding_mode));

  // Finalize the modexp operation to get the recovered encoded message.
  HARDENED_CHECK_LE(num_words, kRsa4096NumWords);
  uint32_t recovered_message[kRsa4096NumWords];
  HARDENED_TRY(
      rsa_modexp_finalize(kRsaModexpOpVerify, num_words, recovered_message));
  if (num_words_out != NULL) {
    *num_words_out = num_words;
  }
  return encoded_message_verify(message_digest, padding_mode, recovered_message,
                                num_words, verification_result);
}
