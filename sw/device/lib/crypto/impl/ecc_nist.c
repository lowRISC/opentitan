// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/impl/ecc_nist.h"

#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/crypto/drivers/hmac.h"
#include "sw/device/lib/crypto/impl/cmvp.h"
#include "sw/device/lib/crypto/impl/config_internal.h"
#include "sw/device/lib/crypto/impl/ecc/nist_curve.h"
#include "sw/device/lib/crypto/impl/ecc/p256.h"
#include "sw/device/lib/crypto/impl/ecc/p384.h"
#include "sw/device/lib/crypto/impl/hash.h"
#include "sw/device/lib/crypto/impl/keyblob.h"
#include "sw/device/lib/crypto/impl/state.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('e', 'c', 'n')

/**
 * Pure-integer per-curve specification safe to store in `.rodata` under PIC.
 */
typedef struct ecc_nist_spec {
  uint8_t scalar_words;
  uint8_t scalar_bytes;
  uint8_t coord_words;
  uint8_t coord_bytes;
  uint8_t point_bytes;
  uint8_t sig_bytes;
  uint8_t shared_secret_words;
  uint8_t shared_secret_bytes;
  uint8_t masked_share_words;
  uint8_t masked_share_bytes;
  uint8_t masked_total_words;
  uint8_t masked_total_bytes;
  otcrypto_key_mode_t ecdsa_key_mode;
  otcrypto_key_mode_t ecdh_key_mode;
  otcrypto_hash_mode_t pct_hash_mode;
} ecc_nist_spec_t;

static const ecc_nist_spec_t kP256Spec = {
    .scalar_words = kP256ScalarWords,
    .scalar_bytes = kP256ScalarBytes,
    .coord_words = kP256CoordWords,
    .coord_bytes = kP256CoordBytes,
    .point_bytes = sizeof(p256_point_t),
    .sig_bytes = sizeof(p256_ecdsa_signature_t),
    .shared_secret_words = kP256SharedSecretWords,
    .shared_secret_bytes = kP256SharedSecretBytes,
    .masked_share_words = kP256MaskedScalarShareWords,
    .masked_share_bytes = kP256MaskedScalarShareBytes,
    .masked_total_words = kP256MaskedScalarTotalShareWords,
    .masked_total_bytes = kP256MaskedScalarTotalShareBytes,
    .ecdsa_key_mode = kOtcryptoKeyModeEcdsaP256,
    .ecdh_key_mode = kOtcryptoKeyModeEcdhP256,
    .pct_hash_mode = kOtcryptoHashModeSha256,
};

static const ecc_nist_spec_t kP384Spec = {
    .scalar_words = kP384ScalarWords,
    .scalar_bytes = kP384ScalarBytes,
    .coord_words = kP384CoordWords,
    .coord_bytes = kP384CoordBytes,
    .point_bytes = sizeof(p384_point_t),
    .sig_bytes = sizeof(p384_ecdsa_signature_t),
    .shared_secret_words = kP384SharedSecretWords,
    .shared_secret_bytes = kP384SharedSecretBytes,
    .masked_share_words = kP384MaskedScalarShareWords,
    .masked_share_bytes = kP384MaskedScalarShareBytes,
    .masked_total_words = kP384MaskedScalarTotalShareWords,
    .masked_total_bytes = kP384MaskedScalarTotalShareBytes,
    .ecdsa_key_mode = kOtcryptoKeyModeEcdsaP384,
    .ecdh_key_mode = kOtcryptoKeyModeEcdhP384,
    .pct_hash_mode = kOtcryptoHashModeSha384,
};

/**
 * Contiguous masked scalar buffer holding `share0 || share1` of length
 * `2 * spec->masked_share_words`, followed by the share0 CRC32 checksum.
 */
typedef struct nist_masked_scalar {
  uint32_t shares[kNistCurveMaxMaskedScalarTotalShareWords];
  uint32_t checksum;
} nist_masked_scalar_t;

OT_NOINLINE static const ecc_nist_spec_t *get_spec(nist_curve_id_t curve) {
  if (launder32(curve) == kNistCurveP256) {
    HARDENED_CHECK_EQ(curve, kNistCurveP256);
    return &kP256Spec;
  }
  HARDENED_CHECK_EQ(curve, kNistCurveP384);
  return &kP384Spec;
}

OT_NOINLINE static nist_curve_desc_t get_curve_desc(nist_curve_id_t curve) {
  if (launder32(curve) == kNistCurveP256) {
    HARDENED_CHECK_EQ(curve, kNistCurveP256);
    return p256_get_curve_desc();
  }
  HARDENED_CHECK_EQ(curve, kNistCurveP384);
  return p384_get_curve_desc();
}

void ecc_nist_sideload_wipe_guard(hardened_bool_t *should_wipe) {
  if (*should_wipe == kHardenedBoolTrue) {
    (void)keymgr_dpe_sideload_clear_otbn();
  }
}

OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t load_private_scalar(
    const otcrypto_blinded_key_t *key, const ecc_nist_spec_t *spec,
    nist_masked_scalar_t *scalar) {
  uint32_t *share0;
  uint32_t *share1;
  HARDENED_TRY(keyblob_to_shares(key, &share0, &share1));
  uint32_t *dst0 = scalar->shares;
  uint32_t *dst1 = scalar->shares + spec->masked_share_words;
  HARDENED_TRY(hardened_memcpy(dst0, share0, spec->masked_share_words));
  HARDENED_TRY(hardened_memcpy(dst1, share1, spec->masked_share_words));
  HARDENED_CHECK_EQ(hardened_memeq(share0, dst0, spec->masked_share_words),
                    kHardenedBoolTrue);
  HARDENED_CHECK_EQ(hardened_memeq(share1, dst1, spec->masked_share_words),
                    kHardenedBoolTrue);
  scalar->checksum = nist_curve_masked_scalar_checksum(
      scalar->shares, spec->masked_share_bytes);
  return OTCRYPTO_OK;
}

OT_NOINLINE OT_WARN_UNUSED_RESULT status_t ecc_nist_private_key_length_check(
    const otcrypto_blinded_key_t *private_key, nist_curve_id_t curve) {
  const ecc_nist_spec_t *spec = get_spec(curve);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Check the unmasked length.
  if (launder32(private_key->config.key_length) != spec->scalar_bytes) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_length, spec->scalar_bytes);

  if (launder32(private_key->config.hw_backed) == kHardenedBoolTrue) {
    if (private_key->keyblob_length != kKeyblobHwBackedBytes) {
      return OTCRYPTO_BAD_ARGS;
    }
    return OTCRYPTO_OK;
  }
  HARDENED_CHECK_NE(private_key->config.hw_backed, kHardenedBoolTrue);
  if (private_key->config.hw_backed != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Check the keyblob length.
  if (launder32(private_key->keyblob_length) != spec->masked_total_bytes) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->keyblob_length, spec->masked_total_bytes);
  return OTCRYPTO_OK;
}

OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t public_key_length_check(
    const otcrypto_unblinded_key_t *public_key, const ecc_nist_spec_t *spec) {
  if (launder32(public_key->key_length) != spec->point_bytes) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(public_key->key_length, spec->point_bytes);
  return OTCRYPTO_OK;
}

OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t signature_length_check(
    size_t len, const ecc_nist_spec_t *spec) {
  if (len > UINT32_MAX / sizeof(uint32_t) ||
      launder32(len) * sizeof(uint32_t) != spec->sig_bytes) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(len * sizeof(uint32_t), spec->sig_bytes);
  return OTCRYPTO_OK;
}

OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t internal_nist_keygen_start(
    const otcrypto_blinded_key_t *private_key, nist_curve_id_t curve) {
  nist_curve_desc_t desc = get_curve_desc(curve);
  if (launder32(private_key->config.hw_backed) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolTrue);
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();

    HARDENED_TRY(ecc_nist_private_key_length_check(private_key, curve));

    if (otcrypto_integrity_blinded_key_check(private_key) !=
        kHardenedBoolTrue) {
      return OTCRYPTO_BAD_ARGS;
    }
    HARDENED_CHECK_EQ(
        launder32(otcrypto_integrity_blinded_key_check(private_key)),
        kHardenedBoolTrue);

    hardened_bool_t should_wipe
        __attribute__((cleanup(ecc_nist_sideload_wipe_guard))) =
            kHardenedBoolTrue;
    HARDENED_TRY(keyblob_sideload_key_otbn(private_key));
    HARDENED_TRY(nist_curve_sideload_keygen_start(&desc, NULL));
    should_wipe = kHardenedBoolFalse;
    return OTCRYPTO_OK;
  } else if (launder32(private_key->config.hw_backed) == kHardenedBoolFalse) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);
    return nist_curve_keygen_start(&desc);
  }
  return OTCRYPTO_BAD_ARGS;
}

OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t internal_nist_keygen_finalize(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key,
    nist_curve_id_t curve) {
  const ecc_nist_spec_t *spec = get_spec(curve);
  HARDENED_TRY(ecc_nist_private_key_length_check(private_key, curve));
  HARDENED_TRY(public_key_length_check(public_key, spec));

  uint32_t *pub_x = public_key->key;
  uint32_t *pub_y = public_key->key + spec->coord_words;
  nist_curve_desc_t desc = get_curve_desc(curve);

  if (launder32(private_key->config.hw_backed) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolTrue);
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
    HARDENED_TRY(nist_curve_sideload_keygen_finalize(&desc, pub_x, pub_y));
  } else if (launder32(private_key->config.hw_backed) == kHardenedBoolFalse) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);

    // Randomize the keyblob before writing secret data.
    hardened_memshred(private_key->keyblob,
                      keyblob_num_words(private_key->config));

    nist_masked_scalar_t private_scalar;
    HARDENED_TRY(nist_curve_keygen_finalize(
        &desc, private_scalar.shares,
        private_scalar.shares + spec->masked_share_words,
        &private_scalar.checksum, pub_x, pub_y));
    HARDENED_CHECK_EQ(nist_curve_masked_scalar_checksum_check(
                          private_scalar.shares, private_scalar.checksum,
                          spec->masked_share_bytes),
                      kHardenedBoolTrue);
    HARDENED_TRY(hardened_memcpy(private_key->keyblob, private_scalar.shares,
                                 spec->masked_total_words));
    HARDENED_CHECK_EQ(
        hardened_memeq(private_scalar.shares, private_key->keyblob,
                       spec->masked_total_words),
        kHardenedBoolTrue);
    hardened_memshred(private_scalar.shares, spec->masked_total_words);
  } else {
    return OTCRYPTO_BAD_ARGS;
  }

  private_key->checksum = otcrypto_integrity_blinded_checksum(private_key);
  public_key->checksum = otcrypto_integrity_unblinded_checksum(public_key);
  return OTCRYPTO_OK;
}

#ifdef FIPS_MODE
OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t nist_digest_check_fips(
    const otcrypto_hash_digest_t message_digest, nist_curve_id_t curve) {
  switch (launder32(message_digest.mode)) {
    case kOtcryptoHashModeSha256:
    case kOtcryptoHashModeSha3_256:
      if (launder32(curve) == kNistCurveP256) {
        HARDENED_CHECK_EQ(curve, kNistCurveP256);
        return OTCRYPTO_OK;
      }
      return OTCRYPTO_BAD_ARGS;
    case kOtcryptoHashModeSha384:
    case kOtcryptoHashModeSha512:
    case kOtcryptoHashModeSha3_384:
    case kOtcryptoHashModeSha3_512:
      return OTCRYPTO_OK;
    default:
      return OTCRYPTO_BAD_ARGS;
  }
}

static otcrypto_status_t ecdsa_nist_pct_verify(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key, nist_curve_id_t curve) {
  const ecc_nist_spec_t *spec = get_spec(curve);
  uint8_t dummy_msg_data[32] = {0};
  otcrypto_const_byte_buf_t msg = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, dummy_msg_data, sizeof(dummy_msg_data));

  uint32_t sig_data[2 * kNistCurveMaxScalarWords];
  otcrypto_word32_buf_t sig = OTCRYPTO_MAKE_BUF(
      otcrypto_word32_buf_t, sig_data, (size_t)(2 * spec->scalar_words));

  otcrypto_hash_context_t ctx;
  HARDENED_TRY(otcrypto_hash_init(&ctx, spec->pct_hash_mode));
  HARDENED_TRY(otcrypto_hash_update(&ctx, &msg));
  return ecc_nist_ecdsa_hash_sign_verify_final(private_key, public_key, &ctx,
                                               &sig, curve);
}

static otcrypto_status_t ecdh_nist_pct_verify(
    otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key, nist_curve_id_t curve) {
  const ecc_nist_spec_t *spec = get_spec(curve);
  uint32_t pk_buf[2 * kNistCurveMaxCoordWords] = {0};
  otcrypto_unblinded_key_t check_pk = {
      .key_mode = spec->ecdh_key_mode,
      .key_length = spec->point_bytes,
      .key = pk_buf,
  };
  if (private_key->config.hw_backed == kHardenedBoolTrue) {
    HARDENED_TRY_WIPE_DMEM(internal_nist_keygen_start(private_key, curve));
    HARDENED_TRY_WIPE_DMEM(
        internal_nist_keygen_finalize(private_key, &check_pk, curve));
  } else {
    HARDENED_TRY(ecc_nist_base_point_mult(private_key, &check_pk, curve));
  }
  hardened_bool_t result = hardened_memeq(public_key->key, check_pk.key,
                                          (size_t)(2 * spec->coord_words));
  if (launder32(result) != kHardenedBoolTrue) {
    // COVERAGE (FI CM) Pairwise consistency check only fails under fault
    // injection.
    crypto_state_t state;
    if (status_ok(read_state(&state))) {
      state.locked_state = kHardenedByteBoolTrue;
      HARDENED_TRY(store_state(&state));
    }
    return OTCRYPTO_FATAL_ERR;
  }
  HARDENED_CHECK_EQ(result, kHardenedBoolTrue);
  return OTCRYPTO_OK;
}
#endif

OT_NOINLINE OT_WARN_UNUSED_RESULT otcrypto_status_t
ecc_nist_ecdsa_sign_async_start_setup(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_hash_digest_t message_digest, nist_curve_id_t curve) {
  const ecc_nist_spec_t *spec = get_spec(curve);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key == NULL || private_key->keyblob == NULL ||
      message_digest.data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  if (launder32(private_key->config.key_mode) != spec->ecdsa_key_mode) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_mode, spec->ecdsa_key_mode);

  if (launder32(message_digest.len) != spec->scalar_words) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(message_digest.len, spec->scalar_words);

#ifdef FIPS_MODE
  HARDENED_TRY(nist_digest_check_fips(message_digest, curve));
#endif

  HARDENED_TRY(ecc_nist_private_key_length_check(private_key, curve));

  if (otcrypto_integrity_blinded_key_check(private_key) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(
      launder32(otcrypto_integrity_blinded_key_check(private_key)),
      kHardenedBoolTrue);
  return OTCRYPTO_OK;
}

otcrypto_status_t ecc_nist_keygen(otcrypto_blinded_key_t *private_key,
                                  otcrypto_unblinded_key_t *public_key,
                                  hardened_bool_t is_ecdh,
                                  nist_curve_id_t curve) {
  // ECDSA and ECDH keygen are CMVP-approved for both P-256 and P-384.
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P256_KEYGEN);
  HARDENED_TRY(ecc_nist_keygen_async_start(private_key, is_ecdh, curve));
  HARDENED_TRY(
      ecc_nist_keygen_async_finalize(private_key, public_key, is_ecdh, curve));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t ecc_nist_keygen_async_start(
    const otcrypto_blinded_key_t *private_key, hardened_bool_t is_ecdh,
    nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P256_KEYGEN_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256BasePointMulBit,
                             kTestP384BasePointMulBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key == NULL || private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  const ecc_nist_spec_t *spec = get_spec(curve);
  otcrypto_key_mode_t expected_mode;
  if (launder32(is_ecdh) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(is_ecdh, kHardenedBoolTrue);
    expected_mode = spec->ecdh_key_mode;
  } else {
    HARDENED_CHECK_EQ(is_ecdh, kHardenedBoolFalse);
    expected_mode = spec->ecdsa_key_mode;
  }

  if (launder32(private_key->config.key_mode) != expected_mode) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_mode, expected_mode);

  HARDENED_TRY_WIPE_DMEM(internal_nist_keygen_start(private_key, curve));
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t ecc_nist_keygen_async_finalize(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key,
    hardened_bool_t is_ecdh, nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ECDSA_P256_KEYGEN_ASYNC_FINALIZE);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256BasePointMulBit,
                             kTestP384BasePointMulBit);
  hardened_bool_t should_wipe
      __attribute__((cleanup(ecc_nist_sideload_wipe_guard))) =
          kHardenedBoolTrue;
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key == NULL || public_key == NULL ||
      private_key->keyblob == NULL || public_key->key == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  const ecc_nist_spec_t *spec = get_spec(curve);
  otcrypto_key_mode_t expected_mode;
  if (launder32(is_ecdh) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(is_ecdh, kHardenedBoolTrue);
    expected_mode = spec->ecdh_key_mode;
  } else {
    HARDENED_CHECK_EQ(is_ecdh, kHardenedBoolFalse);
    expected_mode = spec->ecdsa_key_mode;
  }

  if (launder32(private_key->config.key_mode) != expected_mode ||
      launder32(public_key->key_mode) != expected_mode) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_mode, expected_mode);
  HARDENED_CHECK_EQ(public_key->key_mode, expected_mode);

  HARDENED_TRY_WIPE_DMEM(
      internal_nist_keygen_finalize(private_key, public_key, curve));
  should_wipe = kHardenedBoolFalse;

#ifdef FIPS_MODE
  if (launder32(is_ecdh) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(is_ecdh, kHardenedBoolTrue);
    HARDENED_TRY(ecdh_nist_pct_verify(private_key, public_key, curve));
  } else {
    HARDENED_CHECK_EQ(is_ecdh, kHardenedBoolFalse);
    // Perform FIPS Pairwise Consistency Test (PCT) for P-384 and for approved
    // software-backed P-256 keys; hardware-backed P-256 (sealing and DICE)
    // keys are non-approved.
    if (curve == kNistCurveP384 ||
        private_key->config.hw_backed == kHardenedBoolFalse) {
      HARDENED_TRY(ecdsa_nist_pct_verify(private_key, public_key, curve));
    }
  }
#endif

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t ecc_nist_ecdsa_sign_config_k(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_blinded_key_t *secret_scalar,
    const otcrypto_hash_digest_t message_digest,
    otcrypto_word32_buf_t *signature, nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P256_SIGN_CONFIG_K);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256SignBit,
                             kTestP384SignBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (signature == NULL || signature->data == NULL || private_key == NULL ||
      private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  const ecc_nist_spec_t *spec = get_spec(curve);
  if (!status_ok(signature_length_check(signature->len, spec)) ||
      !status_ok(ecc_nist_private_key_length_check(private_key, curve))) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_TRY(ecc_nist_ecdsa_sign_config_k_async_start(
      private_key, secret_scalar, message_digest, curve));
  HARDENED_TRY(ecc_nist_ecdsa_sign_async_finalize(signature, curve));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t ecc_nist_ecdsa_sign(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_hash_digest_t message_digest,
    otcrypto_word32_buf_t *signature, nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P256_SIGN);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256SignBit,
                             kTestP384SignBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (signature == NULL || signature->data == NULL || private_key == NULL ||
      private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  const ecc_nist_spec_t *spec = get_spec(curve);
  if (!status_ok(signature_length_check(signature->len, spec)) ||
      !status_ok(ecc_nist_private_key_length_check(private_key, curve))) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_TRY(
      ecc_nist_ecdsa_sign_async_start(private_key, message_digest, curve));
  HARDENED_TRY(ecc_nist_ecdsa_sign_async_finalize(signature, curve));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t ecc_nist_ecdsa_verify(
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_hash_digest_t message_digest,
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result, nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P256_VERIFY);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (verification_result == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  *verification_result = kHardenedBoolFalse;
  HARDENED_TRY(ecc_nist_ecdsa_verify_async_start(public_key, message_digest,
                                                 signature, curve));
  HARDENED_TRY(ecc_nist_ecdsa_verify_async_finalize(
      signature, verification_result, curve));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t ecc_nist_ecdsa_hash_sign_verify_final(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key, otcrypto_hash_context_t *ctx,
    otcrypto_word32_buf_t *signature, nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ECDSA_P256_HASH_SIGN_VERIFY_FINAL);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256SignBit,
                             kTestP384SignBit);
  uint32_t digest_data[16];
  otcrypto_hash_digest_t digest;
  HARDENED_TRY(hash_context_final(ctx, digest_data, &digest));
  HARDENED_TRY(ecc_nist_ecdsa_sign_verify(private_key, public_key, digest,
                                          signature, curve));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t ecc_nist_ecdsa_hash_verify_final(
    const otcrypto_unblinded_key_t *public_key, otcrypto_hash_context_t *ctx,
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result, nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P256_HASH_VERIFY_FINAL);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256VerifyBit,
                             kTestP384VerifyBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (verification_result == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  *verification_result = kHardenedBoolFalse;
  uint32_t digest_data[16];
  hardened_memshred(digest_data, ARRAYSIZE(digest_data));
  otcrypto_hash_digest_t digest;
  HARDENED_TRY(hash_context_final(ctx, digest_data, &digest));
  status_t status = ecc_nist_ecdsa_verify(public_key, digest, signature,
                                          verification_result, curve);
  hardened_memshred(digest_data, ARRAYSIZE(digest_data));
  HARDENED_TRY(status);
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t ecc_nist_ecdsa_sign_verify(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_hash_digest_t message_digest,
    otcrypto_word32_buf_t *signature, nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P256_SIGN_VERIFY);
  HARDENED_TRY(
      ecc_nist_ecdsa_sign(private_key, message_digest, signature, curve));

  otcrypto_const_word32_buf_t signature_check = OTCRYPTO_MAKE_BUF(
      otcrypto_const_word32_buf_t, signature->data, signature->len);
  hardened_bool_t verification_result = kHardenedBoolFalse;
  HARDENED_TRY(ecc_nist_ecdsa_verify(public_key, message_digest,
                                     &signature_check, &verification_result,
                                     curve));

  if (launder32(verification_result) != kHardenedBoolTrue) {
    // COVERAGE (FI CM) Verification of a freshly generated signature only
    // fails under fault injection or a mismatched keypair.
    crypto_state_t state;
    if (status_ok(read_state(&state))) {
      state.locked_state = kHardenedByteBoolTrue;
      HARDENED_TRY(store_state(&state));
    }
    return OTCRYPTO_FATAL_ERR;
  }

  HARDENED_CHECK_EQ(verification_result, kHardenedBoolTrue);
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t ecc_nist_ecdsa_sign_config_k_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_blinded_key_t *secret_scalar,
    const otcrypto_hash_digest_t message_digest, nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ECDSA_P256_SIGN_CONFIG_K_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256SignBit,
                             kTestP384SignBit);
  HARDENED_TRY(ecc_nist_ecdsa_sign_async_start_setup(private_key,
                                                     message_digest, curve));
  HARDENED_TRY(ecc_nist_ecdsa_sign_async_start_setup(secret_scalar,
                                                     message_digest, curve));

  const ecc_nist_spec_t *spec = get_spec(curve);
  nist_masked_scalar_t private_scalar;
  HARDENED_TRY(load_private_scalar(private_key, spec, &private_scalar));
  HARDENED_CHECK_EQ(launder32(private_key->config.hw_backed),
                    kHardenedBoolFalse);

  nist_masked_scalar_t config_k_scalar;
  HARDENED_TRY(load_private_scalar(secret_scalar, spec, &config_k_scalar));
  HARDENED_CHECK_EQ(launder32(secret_scalar->config.hw_backed),
                    kHardenedBoolFalse);

  nist_curve_desc_t desc = get_curve_desc(curve);
  HARDENED_TRY_WIPE_DMEM(nist_curve_ecdsa_sign_config_k_start(
      &desc, message_digest.data, private_scalar.shares,
      private_scalar.shares + spec->masked_share_words, private_scalar.checksum,
      config_k_scalar.shares, config_k_scalar.shares + spec->masked_share_words,
      config_k_scalar.checksum));

  HARDENED_CHECK_EQ(otcrypto_integrity_blinded_key_check(private_key),
                    kHardenedBoolTrue);
  hardened_memshred(private_scalar.shares, spec->masked_total_words);
  hardened_memshred(config_k_scalar.shares, spec->masked_total_words);
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t ecc_nist_ecdsa_sign_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_hash_digest_t message_digest, nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P256_SIGN_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256SignBit,
                             kTestP384SignBit);
  HARDENED_TRY(ecc_nist_ecdsa_sign_async_start_setup(private_key,
                                                     message_digest, curve));

  const ecc_nist_spec_t *spec = get_spec(curve);
  nist_curve_desc_t desc = get_curve_desc(curve);

  if (launder32(private_key->config.hw_backed) == kHardenedBoolFalse) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);
    nist_masked_scalar_t private_scalar;
    HARDENED_TRY(load_private_scalar(private_key, spec, &private_scalar));
    HARDENED_TRY_WIPE_DMEM(nist_curve_ecdsa_sign_start(
        &desc, message_digest.data, private_scalar.shares,
        private_scalar.shares + spec->masked_share_words,
        private_scalar.checksum));
    hardened_memshred(private_scalar.shares, spec->masked_total_words);
  } else if (launder32(private_key->config.hw_backed) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolTrue);
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
    hardened_bool_t should_wipe
        __attribute__((cleanup(ecc_nist_sideload_wipe_guard))) =
            kHardenedBoolTrue;
    HARDENED_TRY_WIPE_DMEM(keyblob_sideload_key_otbn(private_key));
    HARDENED_TRY_WIPE_DMEM(
        nist_curve_ecdsa_sideload_sign_start(&desc, message_digest.data, NULL));
    should_wipe = kHardenedBoolFalse;
  } else {
    return OTCRYPTO_BAD_ARGS;
  }

  HARDENED_CHECK_EQ(otcrypto_integrity_blinded_key_check(private_key),
                    kHardenedBoolTrue);
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t ecc_nist_ecdsa_sign_async_finalize(
    otcrypto_word32_buf_t *signature, nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P256_SIGN_ASYNC_FINALIZE);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256SignBit,
                             kTestP384SignBit);
  hardened_bool_t should_wipe
      __attribute__((cleanup(ecc_nist_sideload_wipe_guard))) =
          kHardenedBoolTrue;
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (signature == NULL || signature->data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(signature));

  const ecc_nist_spec_t *spec = get_spec(curve);
  HARDENED_TRY(signature_length_check(signature->len, spec));
  nist_curve_desc_t desc = get_curve_desc(curve);
  HARDENED_TRY_WIPE_DMEM(nist_curve_ecdsa_sign_finalize(
      &desc, signature->data, signature->data + spec->scalar_words));
  should_wipe = kHardenedBoolFalse;
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t ecc_nist_ecdsa_verify_async_start(
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_hash_digest_t message_digest,
    const otcrypto_const_word32_buf_t *signature, nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P256_VERIFY_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256VerifyBit,
                             kTestP384VerifyBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (public_key == NULL || public_key->key == NULL || signature == NULL ||
      signature->data == NULL || message_digest.data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  const ecc_nist_spec_t *spec = get_spec(curve);
  if (launder32(public_key->key_mode) != spec->ecdsa_key_mode) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(public_key->key_mode, spec->ecdsa_key_mode);

  HARDENED_TRY(public_key_length_check(public_key, spec));

  if (otcrypto_integrity_unblinded_key_check(public_key) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(
      launder32(otcrypto_integrity_unblinded_key_check(public_key)),
      kHardenedBoolTrue);

  if (launder32(message_digest.len) != spec->scalar_words) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(message_digest.len, spec->scalar_words);

#ifdef FIPS_MODE
  HARDENED_TRY(nist_digest_check_fips(message_digest, curve));
#endif

  HARDENED_TRY(signature_length_check(signature->len, spec));

  nist_curve_desc_t desc = get_curve_desc(curve);
  HARDENED_TRY_WIPE_DMEM(nist_curve_ecdsa_verify_start(
      &desc, signature->data, signature->data + spec->scalar_words,
      message_digest.data, public_key->key,
      public_key->key + spec->coord_words));

  HARDENED_CHECK_EQ(otcrypto_integrity_unblinded_key_check(public_key),
                    kHardenedBoolTrue);
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t ecc_nist_ecdsa_verify_async_finalize(
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result, nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ECDSA_P256_VERIFY_ASYNC_FINALIZE);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256VerifyBit,
                             kTestP384VerifyBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (verification_result == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  *verification_result = kHardenedBoolFalse;
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (signature == NULL || signature->data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(signature));

  const ecc_nist_spec_t *spec = get_spec(curve);
  HARDENED_TRY(signature_length_check(signature->len, spec));

  nist_curve_desc_t desc = get_curve_desc(curve);
  HARDENED_TRY_WIPE_DMEM(nist_curve_ecdsa_verify_finalize(
      &desc, signature->data, verification_result));
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t ecc_nist_ecdh(const otcrypto_blinded_key_t *private_key,
                                const otcrypto_unblinded_key_t *public_key,
                                otcrypto_blinded_key_t *shared_secret,
                                nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDH_P256);
  HARDENED_TRY(ecc_nist_ecdh_async_start(private_key, public_key, curve));
  HARDENED_TRY(ecc_nist_ecdh_async_finalize(shared_secret, curve));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t ecc_nist_ecdh_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key, nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDH_P256_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256PointOnCurveBit,
                             kTestP384PointOnCurveBit);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256EcdhBit,
                             kTestP384EcdhBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key == NULL || public_key == NULL || public_key->key == NULL ||
      private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  const ecc_nist_spec_t *spec = get_spec(curve);
  if (launder32(private_key->config.key_mode) != spec->ecdh_key_mode ||
      launder32(public_key->key_mode) != spec->ecdh_key_mode) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_mode, spec->ecdh_key_mode);
  HARDENED_CHECK_EQ(public_key->key_mode, spec->ecdh_key_mode);

  HARDENED_TRY(ecc_nist_private_key_length_check(private_key, curve));
  HARDENED_TRY(public_key_length_check(public_key, spec));

  if (otcrypto_integrity_blinded_key_check(private_key) != kHardenedBoolTrue ||
      otcrypto_integrity_unblinded_key_check(public_key) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(
      launder32(otcrypto_integrity_blinded_key_check(private_key)),
      kHardenedBoolTrue);
  HARDENED_CHECK_EQ(
      launder32(otcrypto_integrity_unblinded_key_check(public_key)),
      kHardenedBoolTrue);

  const uint32_t *pub_x = public_key->key;
  const uint32_t *pub_y = public_key->key + spec->coord_words;
  nist_curve_desc_t desc = get_curve_desc(curve);

  if (launder32(private_key->config.hw_backed) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolTrue);
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
    hardened_bool_t should_wipe
        __attribute__((cleanup(ecc_nist_sideload_wipe_guard))) =
            kHardenedBoolTrue;
    HARDENED_TRY_WIPE_DMEM(keyblob_sideload_key_otbn(private_key));
    HARDENED_TRY_WIPE_DMEM(nist_curve_sideload_ecdh_start(&desc, pub_x, pub_y));
    should_wipe = kHardenedBoolFalse;
  } else if (launder32(private_key->config.hw_backed) == kHardenedBoolFalse) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);
    nist_masked_scalar_t private_scalar;
    HARDENED_TRY(load_private_scalar(private_key, spec, &private_scalar));
    HARDENED_TRY_WIPE_DMEM(
        nist_curve_ecdh_start(&desc, private_scalar.shares,
                              private_scalar.shares + spec->masked_share_words,
                              private_scalar.checksum, pub_x, pub_y));
    hardened_memshred(private_scalar.shares, spec->masked_total_words);
  } else {
    return OTCRYPTO_BAD_ARGS;
  }

  HARDENED_CHECK_EQ(otcrypto_integrity_blinded_key_check(private_key),
                    kHardenedBoolTrue);
  HARDENED_CHECK_EQ(otcrypto_integrity_unblinded_key_check(public_key),
                    kHardenedBoolTrue);
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t ecc_nist_ecdh_async_finalize(
    otcrypto_blinded_key_t *shared_secret, nist_curve_id_t curve) {
  // Record CMVP service entry and run curve-specific point-on-curve and ECDH
  // self-tests before reading OTBN output.
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDH_P256_ASYNC_FINALIZE);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256PointOnCurveBit,
                             kTestP384PointOnCurveBit);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256EcdhBit,
                             kTestP384EcdhBit);

  // Ensure any sideloaded OTBN key is cleared on early error return.
  hardened_bool_t should_wipe
      __attribute__((cleanup(ecc_nist_sideload_wipe_guard))) =
          kHardenedBoolTrue;
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (shared_secret == NULL || shared_secret->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Validate the output key configuration: the shared secret must be a
  // software-masked (non-hardware-backed) key using XOR masking.
  HARDENED_TRY(keyblob_ensure_xor_masked(shared_secret->config));
  if (launder32(shared_secret->config.hw_backed) != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(shared_secret->config.hw_backed, kHardenedBoolFalse);

  // Accept either x-coordinate-only or full (x || y) shared secret lengths,
  // with hardened tracking of the matched expected byte length.
  const ecc_nist_spec_t *spec = get_spec(curve);
  uint32_t expected_len = launder32(0);
  if (launder32(shared_secret->config.key_length) ==
      spec->shared_secret_bytes) {
    HARDENED_CHECK_EQ(shared_secret->config.key_length,
                      spec->shared_secret_bytes);
    expected_len = launder32(expected_len) | spec->shared_secret_bytes;
  } else if (launder32(shared_secret->config.key_length) == spec->coord_bytes) {
    HARDENED_CHECK_EQ(shared_secret->config.key_length, spec->coord_bytes);
    expected_len = launder32(expected_len) | spec->coord_bytes;
  } else {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_NE(expected_len, 0);
  HARDENED_CHECK_EQ(launder32(expected_len), shared_secret->config.key_length);

  // Verify the caller-provided keyblob buffer matches the configured size.
  if (launder32(shared_secret->keyblob_length) !=
      keyblob_num_words(shared_secret->config) * sizeof(uint32_t)) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(
      shared_secret->keyblob_length,
      keyblob_num_words(shared_secret->config) * sizeof(uint32_t));

  // Randomize the output buffer and temporary share buffers before reading
  // secret shares from OTBN.
  hardened_memshred(shared_secret->keyblob,
                    keyblob_num_words(shared_secret->config));

  size_t coord_words = spec->coord_words;
  uint32_t x_share0[kNistCurveMaxCoordWords];
  uint32_t x_share1[kNistCurveMaxCoordWords];
  uint32_t y_share0[kNistCurveMaxCoordWords];
  uint32_t y_share1[kNistCurveMaxCoordWords];
  uint32_t ss_checksum = 0;
  hardened_memshred(x_share0, coord_words);
  hardened_memshred(x_share1, coord_words);
  hardened_memshred(y_share0, coord_words);
  hardened_memshred(y_share1, coord_words);

  // Finalize OTBN execution, read back the two shares of (x, y), update the
  // CMVP indicator if a sideloaded key was used, and verify share0's checksum.
  nist_curve_desc_t desc = get_curve_desc(curve);
  hardened_bool_t is_sideloaded = kHardenedBoolTrue;
  HARDENED_TRY_WIPE_DMEM(
      nist_curve_ecdh_finalize(&desc, x_share0, x_share1, y_share0, y_share1,
                               &ss_checksum, &is_sideloaded));
  should_wipe = kHardenedBoolFalse;
  if (launder32(is_sideloaded) != kHardenedBoolFalse) {
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
  }
  HARDENED_CHECK_EQ(nist_curve_ecdh_shared_key_checksum_check(
                        x_share0, y_share0, ss_checksum, spec->coord_bytes),
                    kHardenedBoolTrue);

  // Assemble share0 as (x_share0 || y_share0), verify the copy, and shred
  // temporary coordinate buffers.
  uint32_t share0[kNistCurveMaxSharedSecretWords];
  uint32_t share1[kNistCurveMaxSharedSecretWords];
  HARDENED_TRY(hardened_memcpy(share0, x_share0, coord_words));
  HARDENED_TRY(hardened_memcpy(share0 + coord_words, y_share0, coord_words));
  HARDENED_CHECK_EQ(
      hardened_memeq(share0, (const uint32_t *)launderw((uintptr_t)x_share0),
                     coord_words),
      kHardenedBoolTrue);
  hardened_memshred(x_share0, coord_words);
  hardened_memshred(y_share0, coord_words);

  // Assemble share1 as (x_share1 || y_share1), verify the copy, and shred
  // temporary coordinate buffers.
  HARDENED_TRY(hardened_memcpy(share1, x_share1, coord_words));
  HARDENED_TRY(hardened_memcpy(share1 + coord_words, y_share1, coord_words));
  HARDENED_CHECK_EQ(
      hardened_memeq(share1, (const uint32_t *)launderw((uintptr_t)x_share1),
                     coord_words),
      kHardenedBoolTrue);
  hardened_memshred(x_share1, coord_words);
  hardened_memshred(y_share1, coord_words);

  // Pack the shares into the output blinded keyblob, shred temporary share0,
  // and compute the blinded key integrity checksum.
  HARDENED_CHECK_LE(keyblob_share_num_words(shared_secret->config),
                    spec->shared_secret_words);
  HARDENED_TRY(keyblob_from_shares(share0, share1, shared_secret->config,
                                   shared_secret->keyblob));
  hardened_memshred(share0, spec->shared_secret_words);
  hardened_memshred(share1, spec->shared_secret_words);

  shared_secret->checksum = otcrypto_integrity_blinded_checksum(shared_secret);
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t ecc_nist_point_on_curve(const otcrypto_unblinded_key_t *point,
                                          hardened_bool_t *check_result,
                                          nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECC_P256_POINT_ON_CURVE);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256PointOnCurveBit,
                             kTestP384PointOnCurveBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (point == NULL || point->key == NULL || check_result == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  const ecc_nist_spec_t *spec = get_spec(curve);
  HARDENED_TRY(public_key_length_check(point, spec));

  nist_curve_desc_t desc = get_curve_desc(curve);
  HARDENED_TRY(nist_curve_point_on_curve_check(
      &desc, point->key, point->key + spec->coord_words, check_result));
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

status_t ecc_nist_base_point_mult(const otcrypto_blinded_key_t *private_key,
                                  otcrypto_unblinded_key_t *public_key,
                                  nist_curve_id_t curve) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECC_P256_BASE_POINT_MULT);
  OTCRYPTO_HEALTH_CHECK_COND(curve == kNistCurveP256, kTestP256BasePointMulBit,
                             kTestP384BasePointMulBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key == NULL || public_key == NULL ||
      private_key->keyblob == NULL || public_key->key == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  if (launder32(private_key->config.hw_backed) != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);

  const ecc_nist_spec_t *spec = get_spec(curve);
  HARDENED_TRY(ecc_nist_private_key_length_check(private_key, curve));
  HARDENED_TRY(public_key_length_check(public_key, spec));
  if (otcrypto_integrity_blinded_key_check(private_key) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(otcrypto_integrity_blinded_key_check(private_key),
                    kHardenedBoolTrue);

  nist_masked_scalar_t private_scalar;
  HARDENED_TRY(load_private_scalar(private_key, spec, &private_scalar));

  nist_curve_desc_t desc = get_curve_desc(curve);
  HARDENED_TRY_WIPE_DMEM(nist_curve_base_point_mult(
      &desc, private_scalar.shares,
      private_scalar.shares + spec->masked_share_words, private_scalar.checksum,
      public_key->key, public_key->key + spec->coord_words));

  public_key->checksum = otcrypto_integrity_unblinded_checksum(public_key);
  hardened_memshred(private_scalar.shares, spec->masked_total_words);
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t ecc_nist_public_key_import(
    const otcrypto_const_word32_buf_t x, const otcrypto_const_word32_buf_t y,
    otcrypto_unblinded_key_t *public_key, nist_curve_id_t curve) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (x.data == NULL || y.data == NULL || public_key == NULL ||
      public_key->key == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  const ecc_nist_spec_t *spec = get_spec(curve);
  if (launder32(x.len) != spec->coord_words ||
      launder32(y.len) != spec->coord_words) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(x.len, spec->coord_words);
  HARDENED_CHECK_EQ(y.len, spec->coord_words);

  if (public_key->key_mode != spec->ecdsa_key_mode &&
      public_key->key_mode != spec->ecdh_key_mode) {
    return OTCRYPTO_BAD_ARGS;
  }

  HARDENED_TRY(public_key_length_check(public_key, spec));
  HARDENED_TRY(hardened_memcpy(public_key->key, x.data, spec->coord_words));
  HARDENED_TRY(hardened_memcpy(public_key->key + spec->coord_words, y.data,
                               spec->coord_words));

  public_key->checksum = otcrypto_integrity_unblinded_checksum(public_key);
  return eval_exit_non_service(OTCRYPTO_OK);
}

otcrypto_status_t ecc_nist_public_key_export(
    const otcrypto_unblinded_key_t *public_key, otcrypto_word32_buf_t *x,
    otcrypto_word32_buf_t *y, nist_curve_id_t curve) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (x == NULL || x->data == NULL || y == NULL || y->data == NULL ||
      public_key == NULL || public_key->key == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  const ecc_nist_spec_t *spec = get_spec(curve);
  if (launder32(x->len) != spec->coord_words ||
      launder32(y->len) != spec->coord_words) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(x->len, spec->coord_words);
  HARDENED_CHECK_EQ(y->len, spec->coord_words);

  if (public_key->key_mode != spec->ecdsa_key_mode &&
      public_key->key_mode != spec->ecdh_key_mode) {
    return OTCRYPTO_BAD_ARGS;
  }

  HARDENED_TRY(public_key_length_check(public_key, spec));
  if (otcrypto_integrity_unblinded_key_check(public_key) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }

  HARDENED_TRY(hardened_memcpy(x->data, public_key->key, spec->coord_words));
  HARDENED_TRY(hardened_memcpy(y->data, public_key->key + spec->coord_words,
                               spec->coord_words));
  return eval_exit_non_service(OTCRYPTO_OK);
}

otcrypto_status_t ecc_nist_private_key_import(
    otcrypto_const_word32_buf_t share0, otcrypto_const_word32_buf_t share1,
    otcrypto_blinded_key_t *private_key, nist_curve_id_t curve) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (share0.data == NULL || share1.data == NULL || private_key == NULL ||
      private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  const ecc_nist_spec_t *spec = get_spec(curve);
  if (launder32(share0.len) != spec->masked_share_words ||
      launder32(share1.len) != spec->masked_share_words) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(share0.len, spec->masked_share_words);
  HARDENED_CHECK_EQ(share1.len, spec->masked_share_words);

  if (private_key->config.key_mode != spec->ecdsa_key_mode &&
      private_key->config.key_mode != spec->ecdh_key_mode) {
    return OTCRYPTO_BAD_ARGS;
  }

  if (launder32(private_key->config.hw_backed) != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);

  HARDENED_TRY(ecc_nist_private_key_length_check(private_key, curve));

  hardened_memshred(private_key->keyblob, spec->masked_total_words);
  HARDENED_TRY(hardened_memcpy(private_key->keyblob, share0.data,
                               spec->masked_share_words));
  HARDENED_TRY(hardened_memcpy(private_key->keyblob + spec->masked_share_words,
                               share1.data, spec->masked_share_words));

  private_key->checksum = otcrypto_integrity_blinded_checksum(private_key);
  return eval_exit_non_service(OTCRYPTO_OK);
}

otcrypto_status_t ecc_nist_private_key_export(
    const otcrypto_blinded_key_t *private_key, otcrypto_word32_buf_t *share0,
    otcrypto_word32_buf_t *share1, nist_curve_id_t curve) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (share0 == NULL || share0->data == NULL || share1 == NULL ||
      share1->data == NULL || private_key == NULL ||
      private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  const ecc_nist_spec_t *spec = get_spec(curve);
  if (launder32(share0->len) != spec->masked_share_words ||
      launder32(share1->len) != spec->masked_share_words) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(share0->len, spec->masked_share_words);
  HARDENED_CHECK_EQ(share1->len, spec->masked_share_words);

  if (private_key->config.key_mode != spec->ecdsa_key_mode &&
      private_key->config.key_mode != spec->ecdh_key_mode) {
    return OTCRYPTO_BAD_ARGS;
  }

  if (launder32(private_key->config.hw_backed) != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);

  if (launder32(private_key->config.exportable) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.exportable, kHardenedBoolTrue);

  HARDENED_TRY(ecc_nist_private_key_length_check(private_key, curve));

  if (otcrypto_integrity_blinded_key_check(private_key) != kHardenedBoolTrue) {
    // COVERAGE (MISSING) Corrupted private key checksum on export is not
    // covered.
    return OTCRYPTO_BAD_ARGS;
  }

  hardened_memshred(share0->data, spec->masked_share_words);
  hardened_memshred(share1->data, spec->masked_share_words);

  HARDENED_TRY(hardened_memcpy(share0->data, private_key->keyblob,
                               spec->masked_share_words));
  HARDENED_TRY(hardened_memcpy(share1->data,
                               private_key->keyblob + spec->masked_share_words,
                               spec->masked_share_words));
  return eval_exit_non_service(OTCRYPTO_OK);
}

otcrypto_status_t ecc_nist_arith_share_private_key(
    const otcrypto_const_word32_buf_t *bool_private_key_share0,
    const otcrypto_const_word32_buf_t *bool_private_key_share1,
    otcrypto_blinded_key_t *arith_private_key, nist_curve_id_t curve) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (bool_private_key_share0 == NULL ||
      bool_private_key_share0->data == NULL ||
      bool_private_key_share1 == NULL ||
      bool_private_key_share1->data == NULL || arith_private_key == NULL ||
      arith_private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  const ecc_nist_spec_t *spec = get_spec(curve);
  if (launder32(bool_private_key_share0->len) != spec->masked_share_words ||
      launder32(bool_private_key_share1->len) != spec->masked_share_words) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(bool_private_key_share0->len, spec->masked_share_words);
  HARDENED_CHECK_EQ(bool_private_key_share1->len, spec->masked_share_words);

  if (arith_private_key->config.key_mode != spec->ecdsa_key_mode &&
      arith_private_key->config.key_mode != spec->ecdh_key_mode) {
    return OTCRYPTO_BAD_ARGS;
  }

  if (launder32(arith_private_key->config.hw_backed) != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(arith_private_key->config.hw_backed, kHardenedBoolFalse);

  HARDENED_TRY(ecc_nist_private_key_length_check(arith_private_key, curve));
  hardened_memshred(arith_private_key->keyblob, spec->masked_total_words);

  nist_masked_scalar_t boolean_private_scalar;
  nist_masked_scalar_t arith_private_scalar;
  HARDENED_TRY(hardened_memcpy(boolean_private_scalar.shares,
                               bool_private_key_share0->data,
                               spec->masked_share_words));
  HARDENED_TRY(
      hardened_memcpy(boolean_private_scalar.shares + spec->masked_share_words,
                      bool_private_key_share1->data, spec->masked_share_words));
  boolean_private_scalar.checksum = nist_curve_masked_scalar_checksum(
      boolean_private_scalar.shares, spec->masked_share_bytes);

  nist_curve_desc_t desc = get_curve_desc(curve);
  HARDENED_TRY_WIPE_DMEM(nist_curve_arith_share_private_key(
      &desc, boolean_private_scalar.shares,
      boolean_private_scalar.shares + spec->masked_share_words,
      boolean_private_scalar.checksum, arith_private_scalar.shares,
      arith_private_scalar.shares + spec->masked_share_words));

  hardened_memshred(boolean_private_scalar.shares, spec->masked_total_words);

  HARDENED_TRY(hardened_memcpy(arith_private_key->keyblob,
                               arith_private_scalar.shares,
                               spec->masked_total_words));
  hardened_memshred(arith_private_scalar.shares, spec->masked_total_words);

  arith_private_key->checksum =
      otcrypto_integrity_blinded_checksum(arith_private_key);

  HARDENED_CHECK_EQ(OTCRYPTO_CHECK_BUF(bool_private_key_share0),
                    kHardenedBoolTrue);
  HARDENED_CHECK_EQ(OTCRYPTO_CHECK_BUF(bool_private_key_share1),
                    kHardenedBoolTrue);
  return eval_exit_non_service(OTCRYPTO_OK);
}
