// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/include/ecc_p384.h"

#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/crypto/drivers/hmac.h"
#include "sw/device/lib/crypto/impl/cmvp.h"
#include "sw/device/lib/crypto/impl/config_internal.h"
#include "sw/device/lib/crypto/impl/ecc/p384.h"
#include "sw/device/lib/crypto/impl/hash.h"
#include "sw/device/lib/crypto/impl/keyblob.h"
#include "sw/device/lib/crypto/impl/state.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('p', '3', '8')

/**
 * Sideload cleanup guard.
 */
OT_USED static void sideload_wipe_guard(hardened_bool_t *should_wipe) {
  if (*should_wipe == kHardenedBoolTrue) {
    (void)keymgr_sideload_clear_otbn();
  }
}

OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t p384_private_key_length_check(
    const otcrypto_blinded_key_t *private_key);

/**
 * Calls P-384 key generation.
 *
 * Can be used for both ECDSA and ECDH. If the key is hardware-backed, loads
 * the data from key manager and calls the sideloaded key generation routine.
 *
 * @param private_key Sideloaded key handle.
 * @return OK or error.
 */
OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t internal_p384_keygen_start(
    const otcrypto_blinded_key_t *private_key) {
  if (launder32(private_key->config.hw_backed) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolTrue);
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();

    HARDENED_TRY(p384_private_key_length_check(private_key));

    if (otcrypto_integrity_blinded_key_check(private_key) !=
        kHardenedBoolTrue) {
      return OTCRYPTO_BAD_ARGS;
    }
    HARDENED_CHECK_EQ(
        launder32(otcrypto_integrity_blinded_key_check(private_key)),
        kHardenedBoolTrue);

    hardened_bool_t should_wipe __attribute__((cleanup(sideload_wipe_guard))) =
        kHardenedBoolTrue;
    HARDENED_TRY(keyblob_sideload_key_otbn(private_key));
    HARDENED_TRY(p384_sideload_keygen_start());
    should_wipe = kHardenedBoolFalse;
    return OTCRYPTO_OK;
  } else if (launder32(private_key->config.hw_backed) == kHardenedBoolFalse) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);
    return p384_keygen_start();
  }
  return OTCRYPTO_BAD_ARGS;
}

OT_NOINLINE static status_t load_private_scalar(
    const otcrypto_blinded_key_t *key, p384_masked_scalar_t *scalar) {
  if (launder32(key->config.hw_backed) != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(key->config.hw_backed, kHardenedBoolFalse);
  HARDENED_TRY(hardened_memcpy(scalar->share0, key->keyblob,
                               kP384MaskedScalarTotalShareWords));
  HARDENED_CHECK_EQ(hardened_memeq(key->keyblob, scalar->share0,
                                   kP384MaskedScalarTotalShareWords),
                    kHardenedBoolTrue);
  scalar->checksum = p384_masked_scalar_checksum(scalar);
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ecdsa_p384_keygen_async_start(
    const otcrypto_blinded_key_t *private_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P384_KEYGEN_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK(kTestP384BasePointMulBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key == NULL || private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Check the key mode.
  if (launder32(private_key->config.key_mode) != kOtcryptoKeyModeEcdsaP384) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_mode, kOtcryptoKeyModeEcdsaP384);

  HARDENED_TRY_WIPE_DMEM(internal_p384_keygen_start(private_key));
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

/**
 * Check the lengths of private keys for curve P-384.
 *
 * Checks the length of caller-allocated buffers for a P-384 private key. This
 * function may be used for both ECDSA and ECDH keys, since the key structure
 * is the same.
 *
 * If this check passes and `hw_backed` is false, it is safe to interpret
 * `private_key->keyblob` as a `p384_masked_scalar_t *`.
 *
 * @param private_key Private key struct to check.
 * @return OK if the lengths are correct or BAD_ARGS otherwise.
 */
OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t p384_private_key_length_check(
    const otcrypto_blinded_key_t *private_key) {
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key->keyblob == NULL) {
    // COVERAGE (FI CM) Redundant check; callers already check
    // private_key->keyblob != NULL.
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Check the unmasked length.
  if (launder32(private_key->config.key_length) != kP384ScalarBytes) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_length, kP384ScalarBytes);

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
  if (launder32(private_key->keyblob_length) !=
      kP384MaskedScalarTotalShareBytes) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->keyblob_length,
                    kP384MaskedScalarTotalShareBytes);

  return OTCRYPTO_OK;
}

/**
 * Check the lengths of public keys for curve P-384.
 *
 * Checks the length of caller-allocated buffers for a P-384 public key. This
 * function may be used for both ECDSA and ECDH keys, since the key structure
 * is the same.
 *
 * If this check passes, it is safe to interpret public_key->key as a
 * `p384_point_t *`.
 *
 * @param public_key Public key struct to check.
 * @return OK if the lengths are correct or BAD_ARGS otherwise.
 */
OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t p384_public_key_length_check(
    const otcrypto_unblinded_key_t *public_key) {
  if (launder32(public_key->key_length) != sizeof(p384_point_t)) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(public_key->key_length, sizeof(p384_point_t));
  return OTCRYPTO_OK;
}

/**
 * Finalize a keypair generation operation for curve P-384.
 *
 * This function assumes that space is already allocated for all key material
 * and that the length parameters on the structs are set accordingly, in the
 * same way as for `otcrypto_ecdh_p384_keygen_async_finalize` and
 * `otcrypto_ecdsa_p384_keygen_async_finalize`.
 *
 * @param[out] private_key Private key to populate.
 * @param[out] public_key Public key to populate.
 * @return OK or error.
 */
OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t internal_p384_keygen_finalize(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  // Check the lengths of caller-allocated buffers.
  HARDENED_TRY(p384_private_key_length_check(private_key));
  HARDENED_TRY(p384_public_key_length_check(public_key));

  // Interpret the key buffer as a P-384 point.
  p384_point_t *pk = (p384_point_t *)public_key->key;

  if (launder32(private_key->config.hw_backed) == kHardenedBoolTrue) {
    // Note: This operation wipes DMEM after retrieving the keys, so if an error
    // occurs after this point then the keys would be unrecoverable. This should
    // be the last potentially error-causing line before returning to the
    // caller.
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolTrue);
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
    HARDENED_TRY(p384_sideload_keygen_finalize(pk));
  } else if (launder32(private_key->config.hw_backed) == kHardenedBoolFalse) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);

    // Randomize the keyblob before writing secret data.
    hardened_memshred(private_key->keyblob,
                      keyblob_num_words(private_key->config));

    // Note: This operation wipes DMEM after retrieving the keys, so if an error
    // occurs after this point then the keys would be unrecoverable. This should
    // be the last potentially error-causing line before returning to the
    // caller.
    p384_masked_scalar_t private_scalar;
    HARDENED_TRY(p384_keygen_finalize(&private_scalar, pk));
    HARDENED_CHECK_EQ(p384_masked_scalar_checksum_check(&private_scalar),
                      kHardenedBoolTrue);
    HARDENED_TRY(hardened_memcpy(private_key->keyblob, private_scalar.share0,
                                 kP384MaskedScalarTotalShareWords));
    HARDENED_CHECK_EQ(
        hardened_memeq(private_scalar.share0, private_key->keyblob,
                       kP384MaskedScalarTotalShareWords),
        kHardenedBoolTrue);
    hardened_memshred((uint32_t *)&private_scalar,
                      kP384MaskedScalarTotalShareWords);
  } else {
    return OTCRYPTO_BAD_ARGS;
  }

  private_key->checksum = otcrypto_integrity_blinded_checksum(private_key);
  public_key->checksum = otcrypto_integrity_unblinded_checksum(public_key);
  return OTCRYPTO_OK;
}

/**
 * Check the length of a signature buffer for ECDSA with P-384.
 *
 * If this check passes on `signature.len`, it is safe to interpret
 * `signature.data` as `p384_ecdsa_signature_t *`.
 *
 * @param len Length to check.
 * @return OK if the lengths are correct or BAD_ARGS otherwise.
 */
OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t p384_signature_length_check(
    size_t len) {
  if (len > UINT32_MAX / sizeof(uint32_t) ||
      launder32(len) * sizeof(uint32_t) != sizeof(p384_ecdsa_signature_t)) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(len * sizeof(uint32_t), sizeof(p384_ecdsa_signature_t));

  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ecdsa_p384_keygen(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P384_KEYGEN);
  HARDENED_TRY(otcrypto_ecdsa_p384_keygen_async_start(private_key));
  HARDENED_TRY(
      otcrypto_ecdsa_p384_keygen_async_finalize(private_key, public_key));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ecdsa_p384_sign_config_k(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_blinded_key_t *secret_scalar,
    const otcrypto_hash_digest_t message_digest,
    otcrypto_word32_buf_t *signature) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P384_SIGN_CONFIG_K);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (signature == NULL || signature->data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  HARDENED_TRY(p384_signature_length_check(signature->len));
  HARDENED_TRY(otcrypto_ecdsa_p384_sign_config_k_async_start(
      private_key, secret_scalar, message_digest));
  HARDENED_TRY(otcrypto_ecdsa_p384_sign_async_finalize(signature));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ecdsa_p384_sign(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_hash_digest_t message_digest,
    otcrypto_word32_buf_t *signature) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P384_SIGN);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (signature == NULL || signature->data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  HARDENED_TRY(p384_signature_length_check(signature->len));
  HARDENED_TRY(
      otcrypto_ecdsa_p384_sign_async_start(private_key, message_digest));
  HARDENED_TRY(otcrypto_ecdsa_p384_sign_async_finalize(signature));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ecdsa_p384_verify(
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_hash_digest_t message_digest,
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P384_VERIFY);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (verification_result == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  *verification_result = kHardenedBoolFalse;
  HARDENED_TRY(otcrypto_ecdsa_p384_verify_async_start(
      public_key, message_digest, signature));
  HARDENED_TRY(otcrypto_ecdsa_p384_verify_async_finalize(signature,
                                                         verification_result));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ecdsa_p384_hash_sign_verify_final(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key, otcrypto_hash_context_t *ctx,
    otcrypto_word32_buf_t *signature) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ECDSA_P384_HASH_SIGN_VERIFY_FINAL);
  OTCRYPTO_HEALTH_CHECK(kTestP384SignBit);
  uint32_t digest_data[16];
  otcrypto_hash_digest_t digest;
  HARDENED_TRY(hash_context_final(ctx, digest_data, &digest));
  HARDENED_TRY(otcrypto_ecdsa_p384_sign_verify(private_key, public_key, digest,
                                               signature));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ecdsa_p384_hash_verify_final(
    const otcrypto_unblinded_key_t *public_key, otcrypto_hash_context_t *ctx,
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P384_HASH_VERIFY_FINAL);
  OTCRYPTO_HEALTH_CHECK(kTestP384VerifyBit);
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
  status_t status = otcrypto_ecdsa_p384_verify(public_key, digest, signature,
                                               verification_result);
  hardened_memshred(digest_data, ARRAYSIZE(digest_data));
  HARDENED_TRY(status);
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ecdsa_p384_sign_verify(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_hash_digest_t message_digest,
    otcrypto_word32_buf_t *signature) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P384_SIGN_VERIFY);
  // Signature generation.
  HARDENED_TRY(
      otcrypto_ecdsa_p384_sign(private_key, message_digest, signature));

  // Verify signature before releasing it.
  otcrypto_const_word32_buf_t signature_check = OTCRYPTO_MAKE_BUF(
      otcrypto_const_word32_buf_t, signature->data, signature->len);
  hardened_bool_t verification_result = kHardenedBoolFalse;
  HARDENED_TRY(otcrypto_ecdsa_p384_verify(
      public_key, message_digest, &signature_check, &verification_result));

  if (launder32(verification_result) != kHardenedBoolTrue) {
    // COVERAGE (FI CM) Verification of a freshly generated signature only
    // fails under fault injection or a mismatched keypair.
    crypto_state_t *state = NULL;
    if (status_ok(read_state_pointer(&state)) && state != NULL) {
      state->locked_state = kHardenedByteBoolTrue;
    }
    return OTCRYPTO_FATAL_ERR;
  }

  // Trap if signature verification failed.
  HARDENED_CHECK_EQ(verification_result, kHardenedBoolTrue);
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

#ifdef FIPS_MODE
/**
 * Perform Pairwise Consistency Test (PCT) for ECDSA P-384 key generation.
 * Signs a dummy message with the generated private key and verifies the
 * signature with the generated public key.
 */
static otcrypto_status_t ecdsa_p384_pct_verify(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key) {
  uint8_t dummy_msg_data[32] = {0};
  otcrypto_const_byte_buf_t msg = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, dummy_msg_data, sizeof(dummy_msg_data));

  enum {
    kEcdsaP384SigWords = sizeof(p384_ecdsa_signature_t) / sizeof(uint32_t),
  };
  uint32_t sig_data[kEcdsaP384SigWords];
  otcrypto_word32_buf_t sig =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, sig_data, kEcdsaP384SigWords);

  otcrypto_hash_context_t ctx;
  HARDENED_TRY(otcrypto_hash_init(&ctx, kOtcryptoHashModeSha384));
  HARDENED_TRY(otcrypto_hash_update(&ctx, &msg));
#ifdef FIPS_DEMO_FAIL_PCT_ECDSA_P384
  uint32_t digest_data[12];
  otcrypto_hash_digest_t digest;
  HARDENED_TRY(hash_context_final(&ctx, digest_data, &digest));
  HARDENED_TRY(otcrypto_ecdsa_p384_sign(private_key, digest, &sig));
  // Fault one bit of the signature to induce a PCT mismatch without affecting
  // KATs that also invoke otcrypto_ecdsa_p384_hash_sign_verify_final.
  sig_data[0] ^= 1;
  otcrypto_const_word32_buf_t sig_check =
      otcrypto_make_const_word32_buf(sig_data, kEcdsaP384SigWords);
  hardened_bool_t verification_result = kHardenedBoolFalse;
  HARDENED_TRY(otcrypto_ecdsa_p384_verify(public_key, digest, &sig_check,
                                          &verification_result));
  if (launder32(verification_result) != kHardenedBoolTrue) {
    crypto_state_t *state = NULL;
    if (status_ok(read_state_pointer(&state)) && state != NULL) {
      state->locked_state = kHardenedByteBoolTrue;
    }
    return OTCRYPTO_FATAL_ERR;
  }
  return OTCRYPTO_OK;
#else
  return otcrypto_ecdsa_p384_hash_sign_verify_final(private_key, public_key,
                                                    &ctx, &sig);
#endif
}
#endif

otcrypto_status_t otcrypto_ecdh_p384_keygen(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDH_P384_KEYGEN);
  HARDENED_TRY(otcrypto_ecdh_p384_keygen_async_start(private_key));
  HARDENED_TRY(
      otcrypto_ecdh_p384_keygen_async_finalize(private_key, public_key));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ecdh_p384(const otcrypto_blinded_key_t *private_key,
                                     const otcrypto_unblinded_key_t *public_key,
                                     otcrypto_blinded_key_t *shared_secret) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDH_P384);
  HARDENED_TRY(otcrypto_ecdh_p384_async_start(private_key, public_key));
  HARDENED_TRY(otcrypto_ecdh_p384_async_finalize(shared_secret));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ecc_p384_point_on_curve(
    const otcrypto_unblinded_key_t *point, hardened_bool_t *check_result) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECC_P384_POINT_ON_CURVE);
  OTCRYPTO_HEALTH_CHECK(kTestP384PointOnCurveBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (point == NULL || point->key == NULL || check_result == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  HARDENED_TRY(p384_public_key_length_check(point));

  p384_point_t *pt = (p384_point_t *)point->key;
  HARDENED_TRY(p384_point_on_curve_check(pt, check_result));

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

status_t otcrypto_ecc_p384_base_point_mult(
    const otcrypto_blinded_key_t *private_key,
    otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECC_P384_BASE_POINT_MULT);
  OTCRYPTO_HEALTH_CHECK(kTestP384BasePointMulBit);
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
  HARDENED_TRY(p384_private_key_length_check(private_key));
  HARDENED_TRY(p384_public_key_length_check(public_key));
  if (otcrypto_integrity_blinded_key_check(private_key) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(otcrypto_integrity_blinded_key_check(private_key),
                    kHardenedBoolTrue);

  p384_masked_scalar_t private_scalar;
  HARDENED_TRY(load_private_scalar(private_key, &private_scalar));

  p384_point_t *pk = (p384_point_t *)public_key->key;
  HARDENED_TRY_WIPE_DMEM(p384_base_point_mult(&private_scalar, pk));

  public_key->checksum = otcrypto_integrity_unblinded_checksum(public_key);

  hardened_memshred((uint32_t *)&private_scalar,
                    kP384MaskedScalarTotalShareWords);

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ecdsa_p384_keygen_async_finalize(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ECDSA_P384_KEYGEN_ASYNC_FINALIZE);
  OTCRYPTO_HEALTH_CHECK(kTestP384BasePointMulBit);
  hardened_bool_t should_wipe __attribute__((cleanup(sideload_wipe_guard))) =
      kHardenedBoolTrue;
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  // Check for any NULL pointers.
  if (private_key == NULL || public_key == NULL ||
      private_key->keyblob == NULL || public_key->key == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Check the key modes.
  if (launder32(private_key->config.key_mode) != kOtcryptoKeyModeEcdsaP384 ||
      launder32(public_key->key_mode) != kOtcryptoKeyModeEcdsaP384) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_mode, kOtcryptoKeyModeEcdsaP384);
  HARDENED_CHECK_EQ(public_key->key_mode, kOtcryptoKeyModeEcdsaP384);

  HARDENED_TRY_WIPE_DMEM(
      internal_p384_keygen_finalize(private_key, public_key));
  should_wipe = kHardenedBoolFalse;

#ifdef FIPS_MODE
  // Perform FIPS Pairwise Consistency Test (PCT).
  HARDENED_TRY(ecdsa_p384_pct_verify(private_key, public_key));
#endif

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

#ifdef FIPS_MODE
OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t p384_digest_check_fips(
    const otcrypto_hash_digest_t message_digest) {
  switch (launder32(message_digest.mode)) {
    case kOtcryptoHashModeSha384:
    case kOtcryptoHashModeSha512:
    case kOtcryptoHashModeSha3_384:
    case kOtcryptoHashModeSha3_512:
      return OTCRYPTO_OK;
    default:
      return OTCRYPTO_BAD_ARGS;
  }
}
#endif

OT_NOINLINE static otcrypto_status_t otcrypto_ecdsa_p384_sign_async_start_setup(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_hash_digest_t message_digest) {
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key == NULL || private_key->keyblob == NULL ||
      message_digest.data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  if (launder32(private_key->config.key_mode) != kOtcryptoKeyModeEcdsaP384) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_mode, kOtcryptoKeyModeEcdsaP384);

  // Check the digest length.
  if (launder32(message_digest.len) != kP384ScalarWords) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(message_digest.len, kP384ScalarWords);

#ifdef FIPS_MODE
  HARDENED_TRY(p384_digest_check_fips(message_digest));
#endif

  // Check the key length.
  HARDENED_TRY(p384_private_key_length_check(private_key));

  // Check the integrity of the private key.
  if (otcrypto_integrity_blinded_key_check(private_key) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(
      launder32(otcrypto_integrity_blinded_key_check(private_key)),
      kHardenedBoolTrue);

  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ecdsa_p384_sign_config_k_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_blinded_key_t *secret_scalar,
    const otcrypto_hash_digest_t message_digest) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ECDSA_P384_SIGN_CONFIG_K_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK(kTestP384SignBit);
  // Do initial checks on the private key, secret scalar, and digest.
  HARDENED_TRY(
      otcrypto_ecdsa_p384_sign_async_start_setup(private_key, message_digest));
  HARDENED_TRY(otcrypto_ecdsa_p384_sign_async_start_setup(secret_scalar,
                                                          message_digest));

  // Load the secret key d (rejects hw_backed keys with BAD_ARGS).
  p384_masked_scalar_t private_scalar;
  HARDENED_TRY(load_private_scalar(private_key, &private_scalar));
  HARDENED_CHECK_EQ(launder32(private_key->config.hw_backed),
                    kHardenedBoolFalse);

  // Load the secret scalar k.
  // The use of fixed scalars should be limited to KATs.
  p384_masked_scalar_t config_k_scalar;
  HARDENED_TRY(load_private_scalar(secret_scalar, &config_k_scalar));
  HARDENED_CHECK_EQ(launder32(secret_scalar->config.hw_backed),
                    kHardenedBoolFalse);

  HARDENED_TRY_WIPE_DMEM(p384_ecdsa_sign_config_k_start(
      message_digest.data, &private_scalar, &config_k_scalar));

  // To detect forgeries of the pointer to the private key that we have passed
  // to the ECC implementation, check again its integrity. If the pointer would
  // have been tampered with between the first integrity check we did when
  // entering the CryptoLib and here, we would detect this now.
  HARDENED_CHECK_EQ(otcrypto_integrity_blinded_key_check(private_key),
                    kHardenedBoolTrue);

  hardened_memshred((uint32_t *)&private_scalar,
                    kP384MaskedScalarTotalShareWords);
  hardened_memshred((uint32_t *)&config_k_scalar,
                    kP384MaskedScalarTotalShareWords);

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ecdsa_p384_sign_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_hash_digest_t message_digest) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P384_SIGN_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK(kTestP384SignBit);
  // Do initial checks on the private key and digest.
  HARDENED_TRY(
      otcrypto_ecdsa_p384_sign_async_start_setup(private_key, message_digest));

  // Load the secret key d.
  if (launder32(private_key->config.hw_backed) == kHardenedBoolFalse) {
    // Start the asynchronous signature-generation routine.
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);
    p384_masked_scalar_t private_scalar;
    HARDENED_TRY(load_private_scalar(private_key, &private_scalar));
    HARDENED_TRY_WIPE_DMEM(
        p384_ecdsa_sign_start(message_digest.data, &private_scalar));

    hardened_memshred((uint32_t *)&private_scalar,
                      kP384MaskedScalarTotalShareWords);
  } else if (launder32(private_key->config.hw_backed) == kHardenedBoolTrue) {
    // Load the key and start in sideloaded-key mode.
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolTrue);
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
    hardened_bool_t should_wipe __attribute__((cleanup(sideload_wipe_guard))) =
        kHardenedBoolTrue;
    HARDENED_TRY_WIPE_DMEM(keyblob_sideload_key_otbn(private_key));
    HARDENED_TRY_WIPE_DMEM(p384_ecdsa_sideload_sign_start(message_digest.data));
    should_wipe = kHardenedBoolFalse;
  } else {
    // Invalid value for private_key->hw_backed.
    return OTCRYPTO_BAD_ARGS;
  }

  // To detect forgeries of the pointer to the private key that we have passed
  // to the ECC implementation, check again its integrity. If the pointer would
  // have been tampered with between the first integrity check we did when
  // entering the CryptoLib and here, we would detect this now.
  HARDENED_CHECK_EQ(otcrypto_integrity_blinded_key_check(private_key),
                    kHardenedBoolTrue);

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ecdsa_p384_sign_async_finalize(
    otcrypto_word32_buf_t *signature) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P384_SIGN_ASYNC_FINALIZE);
  OTCRYPTO_HEALTH_CHECK(kTestP384SignBit);
  hardened_bool_t should_wipe __attribute__((cleanup(sideload_wipe_guard))) =
      kHardenedBoolTrue;
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (signature == NULL || signature->data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Verify the input buffer
  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(signature));

  HARDENED_TRY(p384_signature_length_check(signature->len));
  p384_ecdsa_signature_t *sig_p384 = (p384_ecdsa_signature_t *)signature->data;
  // Note: This operation wipes DMEM, so if an error occurs after this
  // point then the signature would be unrecoverable. This should be the
  // last potentially error-causing line before returning to the caller.
  HARDENED_TRY_WIPE_DMEM(p384_ecdsa_sign_finalize(sig_p384));
  should_wipe = kHardenedBoolFalse;

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ecdsa_p384_verify_async_start(
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_hash_digest_t message_digest,
    const otcrypto_const_word32_buf_t *signature) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P384_VERIFY_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK(kTestP384VerifyBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (public_key == NULL || public_key->key == NULL || signature == NULL ||
      signature->data == NULL || message_digest.data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Check the public key mode.
  if (launder32(public_key->key_mode) != kOtcryptoKeyModeEcdsaP384) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(public_key->key_mode, kOtcryptoKeyModeEcdsaP384);

  // Check the public key size.
  HARDENED_TRY(p384_public_key_length_check(public_key));

  // Check the integrity of the public key.
  if (otcrypto_integrity_unblinded_key_check(public_key) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(
      launder32(otcrypto_integrity_unblinded_key_check(public_key)),
      kHardenedBoolTrue);
  p384_point_t *pk = (p384_point_t *)public_key->key;

  // Check the digest length.
  if (launder32(message_digest.len) != kP384ScalarWords) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(message_digest.len, kP384ScalarWords);

#ifdef FIPS_MODE
  HARDENED_TRY(p384_digest_check_fips(message_digest));
#endif

  // Check the signature lengths.
  HARDENED_TRY(p384_signature_length_check(signature->len));
  p384_ecdsa_signature_t *sig = (p384_ecdsa_signature_t *)signature->data;

  // Start the asynchronous signature-verification routine.
  HARDENED_TRY_WIPE_DMEM(p384_ecdsa_verify_start(sig, message_digest.data, pk));

  // To detect forgeries of the pointer to the public key that we have passed
  // to the ECC implementation, check again its integrity. If the pointer would
  // have been tampered with between the first integrity check we did when
  // entering the CryptoLib and here, we would detect this now.
  HARDENED_CHECK_EQ(otcrypto_integrity_unblinded_key_check(public_key),
                    kHardenedBoolTrue);
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ecdsa_p384_verify_async_finalize(
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ECDSA_P384_VERIFY_ASYNC_FINALIZE);
  OTCRYPTO_HEALTH_CHECK(kTestP384VerifyBit);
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

  // Verify the input buffer
  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(signature));

  HARDENED_TRY(p384_signature_length_check(signature->len));
  p384_ecdsa_signature_t *sig_p384 = (p384_ecdsa_signature_t *)signature->data;

  HARDENED_TRY_WIPE_DMEM(
      p384_ecdsa_verify_finalize(sig_p384, verification_result));

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ecdh_p384_keygen_async_start(
    const otcrypto_blinded_key_t *private_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDH_P384_KEYGEN_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK(kTestP384BasePointMulBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key == NULL || private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  if (launder32(private_key->config.key_mode) != kOtcryptoKeyModeEcdhP384) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_mode, kOtcryptoKeyModeEcdhP384);
  HARDENED_TRY_WIPE_DMEM(internal_p384_keygen_start(private_key));
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

#ifdef FIPS_MODE
/**
 * Perform Pairwise Consistency Test (PCT) for ECDH P-384 key generation.
 * Re-computes the public key from the private key and compares it against
 * the generated public key.
 */
static otcrypto_status_t ecdh_p384_pct_verify(
    otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key) {
  uint32_t pk_buf[sizeof(p384_point_t) / sizeof(uint32_t)] = {0};
  otcrypto_unblinded_key_t check_pk = {
      .key_mode = kOtcryptoKeyModeEcdhP384,
      .key_length = sizeof(p384_point_t),
      .key = pk_buf,
  };
  if (private_key->config.hw_backed == kHardenedBoolTrue) {
    // COVERAGE (MISSING) Hardware-backed ECDH P-384 PCT is not covered in FIPS
    // PCT tests.
    HARDENED_TRY_WIPE_DMEM(internal_p384_keygen_start(private_key));
    HARDENED_TRY_WIPE_DMEM(
        internal_p384_keygen_finalize(private_key, &check_pk));
  } else {
    HARDENED_TRY(otcrypto_ecc_p384_base_point_mult(private_key, &check_pk));
  }
#ifdef FIPS_DEMO_FAIL_PCT_ECDH_P384
  pk_buf[0] ^= 1;
#endif
  hardened_bool_t result =
      hardened_memeq(public_key->key, check_pk.key, ARRAYSIZE(pk_buf));
  if (launder32(result) != kHardenedBoolTrue) {
    // COVERAGE (FI CM) Pairwise consistency check only fails under fault
    // injection.
    crypto_state_t *state = NULL;
    if (status_ok(read_state_pointer(&state)) && state != NULL) {
      state->locked_state = kHardenedByteBoolTrue;
    }
    return OTCRYPTO_FATAL_ERR;
  }
  HARDENED_CHECK_EQ(result, kHardenedBoolTrue);
  return OTCRYPTO_OK;
}
#endif

otcrypto_status_t otcrypto_ecdh_p384_keygen_async_finalize(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ECDH_P384_KEYGEN_ASYNC_FINALIZE);
  OTCRYPTO_HEALTH_CHECK(kTestP384BasePointMulBit);
  hardened_bool_t should_wipe __attribute__((cleanup(sideload_wipe_guard))) =
      kHardenedBoolTrue;
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  // Check for any NULL pointers.
  if (private_key == NULL || public_key == NULL ||
      private_key->keyblob == NULL || public_key->key == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  if (launder32(public_key->key_mode) != kOtcryptoKeyModeEcdhP384 ||
      launder32(private_key->config.key_mode) != kOtcryptoKeyModeEcdhP384) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(public_key->key_mode, kOtcryptoKeyModeEcdhP384);
  HARDENED_CHECK_EQ(private_key->config.key_mode, kOtcryptoKeyModeEcdhP384);
  HARDENED_TRY_WIPE_DMEM(
      internal_p384_keygen_finalize(private_key, public_key));
  should_wipe = kHardenedBoolFalse;

#ifdef FIPS_MODE
  // Perform FIPS Pairwise Consistency Test (PCT).
  HARDENED_TRY(ecdh_p384_pct_verify(private_key, public_key));
#endif

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ecdh_p384_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDH_P384_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK(kTestP384PointOnCurveBit);
  OTCRYPTO_HEALTH_CHECK(kTestP384EcdhBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key == NULL || public_key == NULL || public_key->key == NULL ||
      private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Check the key modes.
  if (launder32(private_key->config.key_mode) != kOtcryptoKeyModeEcdhP384 ||
      launder32(public_key->key_mode) != kOtcryptoKeyModeEcdhP384) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_mode, kOtcryptoKeyModeEcdhP384);
  HARDENED_CHECK_EQ(public_key->key_mode, kOtcryptoKeyModeEcdhP384);

  // Check the key lengths.
  HARDENED_TRY(p384_private_key_length_check(private_key));
  HARDENED_TRY(p384_public_key_length_check(public_key));

  // Check the integrity of the keys.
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
  p384_point_t *pk = (p384_point_t *)public_key->key;

  if (launder32(private_key->config.hw_backed) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolTrue);
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
    hardened_bool_t should_wipe __attribute__((cleanup(sideload_wipe_guard))) =
        kHardenedBoolTrue;
    HARDENED_TRY_WIPE_DMEM(keyblob_sideload_key_otbn(private_key));
    HARDENED_TRY_WIPE_DMEM(p384_sideload_ecdh_start(pk));
    should_wipe = kHardenedBoolFalse;
  } else if (launder32(private_key->config.hw_backed) == kHardenedBoolFalse) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);
    p384_masked_scalar_t private_scalar;
    HARDENED_TRY(load_private_scalar(private_key, &private_scalar));
    HARDENED_TRY_WIPE_DMEM(p384_ecdh_start(&private_scalar, pk));
    hardened_memshred((uint32_t *)&private_scalar,
                      kP384MaskedScalarTotalShareWords);
  } else {
    // Invalid value for `hw_backed`.
    return OTCRYPTO_BAD_ARGS;
  }

  // To detect forgeries of the pointers to the public and private key that we
  // have passed to the ECC implementation, check again their integrity. If the
  // pointers would have been tampered with between the first integrity check we
  // did when entering the CryptoLib and here, we would detect this now.
  HARDENED_CHECK_EQ(otcrypto_integrity_blinded_key_check(private_key),
                    kHardenedBoolTrue);
  HARDENED_CHECK_EQ(otcrypto_integrity_unblinded_key_check(public_key),
                    kHardenedBoolTrue);

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ecdh_p384_async_finalize(
    otcrypto_blinded_key_t *shared_secret) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDH_P384_ASYNC_FINALIZE);
  OTCRYPTO_HEALTH_CHECK(kTestP384PointOnCurveBit);
  OTCRYPTO_HEALTH_CHECK(kTestP384EcdhBit);
  hardened_bool_t should_wipe __attribute__((cleanup(sideload_wipe_guard))) =
      kHardenedBoolTrue;
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (shared_secret == NULL || shared_secret->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  HARDENED_TRY(keyblob_ensure_xor_masked(shared_secret->config));

  // Shared keys cannot be sideloaded because they are software-generated.
  if (launder32(shared_secret->config.hw_backed) != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(shared_secret->config.hw_backed, kHardenedBoolFalse);

  // Check shared secret length (either 96-byte full affine point x || y or
  // 48-byte x-coordinate only).
  uint32_t expected_len = launder32(0);
  switch (launder32(shared_secret->config.key_length)) {
    case kP384SharedSecretBytes:
      HARDENED_CHECK_EQ(shared_secret->config.key_length,
                        kP384SharedSecretBytes);
      expected_len = launder32(expected_len) | kP384SharedSecretBytes;
      break;
    case kP384CoordBytes:
      HARDENED_CHECK_EQ(shared_secret->config.key_length, kP384CoordBytes);
      expected_len = launder32(expected_len) | kP384CoordBytes;
      break;
    default:
      return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_NE(expected_len, 0);
  HARDENED_CHECK_EQ(launder32(expected_len), shared_secret->config.key_length);
  if (launder32(shared_secret->keyblob_length) !=
      keyblob_num_words(shared_secret->config) * sizeof(uint32_t)) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(
      shared_secret->keyblob_length,
      keyblob_num_words(shared_secret->config) * sizeof(uint32_t));

  // Randomize the output before computing it.
  hardened_memshred(shared_secret->keyblob,
                    keyblob_num_words(shared_secret->config));

  // Note: This operation wipes DMEM after retrieving the keys, so if an error
  // occurs after this point then the keys would be unrecoverable. This should
  // be the last potentially error-causing line before returning to the caller.
  p384_ecdh_shared_key_t ss;
  hardened_memshred(ss.x_share0, ARRAYSIZE(ss.x_share0));
  hardened_memshred(ss.x_share1, ARRAYSIZE(ss.x_share1));
  hardened_memshred(ss.y_share0, ARRAYSIZE(ss.y_share0));
  hardened_memshred(ss.y_share1, ARRAYSIZE(ss.y_share1));
  hardened_bool_t is_sideloaded = kHardenedBoolTrue;
  HARDENED_TRY_WIPE_DMEM(p384_ecdh_finalize(&ss, &is_sideloaded));
  should_wipe = kHardenedBoolFalse;
  if (launder32(is_sideloaded) != kHardenedBoolFalse) {
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
  }
  HARDENED_CHECK_EQ(p384_ecdh_shared_key_checksum_check(&ss),
                    kHardenedBoolTrue);

  // Assemble the two shares of the shared point. Each share holds the share
  // of the x-coordinate followed by the share of the y-coordinate.
  uint32_t share0[kP384SharedSecretWords];
  uint32_t share1[kP384SharedSecretWords];
  HARDENED_TRY(hardened_memcpy(share0, ss.x_share0, kP384CoordWords));
  HARDENED_TRY(
      hardened_memcpy(share0 + kP384CoordWords, ss.y_share0, kP384CoordWords));
  HARDENED_CHECK_EQ(
      hardened_memeq(share0, (const uint32_t *)launderw((uintptr_t)ss.x_share0),
                     kP384CoordWords),
      kHardenedBoolTrue);
  hardened_memshred(ss.x_share0, ARRAYSIZE(ss.x_share0));
  hardened_memshred(ss.y_share0, ARRAYSIZE(ss.y_share0));
  HARDENED_TRY(hardened_memcpy(share1, ss.x_share1, kP384CoordWords));
  HARDENED_TRY(
      hardened_memcpy(share1 + kP384CoordWords, ss.y_share1, kP384CoordWords));
  HARDENED_CHECK_EQ(
      hardened_memeq(share1, (const uint32_t *)launderw((uintptr_t)ss.x_share1),
                     kP384CoordWords),
      kHardenedBoolTrue);
  hardened_memshred(ss.x_share1, ARRAYSIZE(ss.x_share1));
  hardened_memshred(ss.y_share1, ARRAYSIZE(ss.y_share1));
  HARDENED_CHECK_LE(keyblob_share_num_words(shared_secret->config),
                    ARRAYSIZE(share0));
  HARDENED_TRY(keyblob_from_shares(share0, share1, shared_secret->config,
                                   shared_secret->keyblob));
  hardened_memshred(share0, ARRAYSIZE(share0));

  // Set the checksum.
  shared_secret->checksum = otcrypto_integrity_blinded_checksum(shared_secret);

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ecc_p384_public_key_import(
    const otcrypto_const_word32_buf_t x, const otcrypto_const_word32_buf_t y,
    otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (x.data == NULL || y.data == NULL || public_key == NULL ||
      public_key->key == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Check the lengths of the input coordinate buffers.
  if (launder32(x.len) != kP384CoordWords ||
      launder32(y.len) != kP384CoordWords) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(x.len, kP384CoordWords);
  HARDENED_CHECK_EQ(y.len, kP384CoordWords);

  // Check the output key mode; both ECDSA and ECDH P-384 public key modes are
  // accepted since the underlying point representation is the same.
  if (public_key->key_mode != kOtcryptoKeyModeEcdsaP384 &&
      public_key->key_mode != kOtcryptoKeyModeEcdhP384) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Check the output key length (must fit a p384_point_t).
  HARDENED_TRY(p384_public_key_length_check(public_key));

  // Copy the coordinates into the output key buffer.
  p384_point_t *pt = (p384_point_t *)public_key->key;
  HARDENED_TRY(hardened_memcpy(pt->x, x.data, kP384CoordWords));
  HARDENED_TRY(hardened_memcpy(pt->y, y.data, kP384CoordWords));

  // Calculate the public key checksum.
  public_key->checksum = otcrypto_integrity_unblinded_checksum(public_key);

  return eval_exit_non_service(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ecc_p384_public_key_export(
    const otcrypto_unblinded_key_t *public_key, otcrypto_word32_buf_t *x,
    otcrypto_word32_buf_t *y) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (x == NULL || x->data == NULL || y == NULL || y->data == NULL ||
      public_key == NULL || public_key->key == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Check the lengths of the output coordinate buffers.
  if (launder32(x->len) != kP384CoordWords ||
      launder32(y->len) != kP384CoordWords) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(x->len, kP384CoordWords);
  HARDENED_CHECK_EQ(y->len, kP384CoordWords);

  // Check the output key mode; both ECDSA and ECDH P-384 public key modes are
  // accepted since the underlying point representation is the same.
  if (public_key->key_mode != kOtcryptoKeyModeEcdsaP384 &&
      public_key->key_mode != kOtcryptoKeyModeEcdhP384) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Check the key length.
  HARDENED_TRY(p384_public_key_length_check(public_key));

  // Check the integrity of the public key.
  if (otcrypto_integrity_unblinded_key_check(public_key) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Copy the key into the output buffer.
  p384_point_t *pt = (p384_point_t *)public_key->key;
  HARDENED_TRY(hardened_memcpy(x->data, pt->x, kP384CoordWords));
  HARDENED_TRY(hardened_memcpy(y->data, pt->y, kP384CoordWords));

  return eval_exit_non_service(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ecc_p384_private_key_import(
    otcrypto_const_word32_buf_t share0, otcrypto_const_word32_buf_t share1,
    otcrypto_blinded_key_t *private_key) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (share0.data == NULL || share1.data == NULL || private_key == NULL ||
      private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Each share must be 448 bits (384-bit scalar + 64 redundant bits for
  // side-channel protection).
  if (launder32(share0.len) != kP384MaskedScalarShareWords ||
      launder32(share1.len) != kP384MaskedScalarShareWords) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(share0.len, kP384MaskedScalarShareWords);
  HARDENED_CHECK_EQ(share1.len, kP384MaskedScalarShareWords);

  // Check the key mode; both ECDSA and ECDH P-384 modes are accepted since
  // the private key representation is identical for both.
  if (private_key->config.key_mode != kOtcryptoKeyModeEcdsaP384 &&
      private_key->config.key_mode != kOtcryptoKeyModeEcdhP384) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Import is only supported for software-backed keys.
  if (launder32(private_key->config.hw_backed) != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);

  // Check that the caller-allocated keyblob matches the expected P-384 layout.
  HARDENED_TRY(p384_private_key_length_check(private_key));

  // Randomize the keyblob before writing secret data.
  hardened_memshred(private_key->keyblob, kP384MaskedScalarTotalShareWords);

  // Copy the caller-supplied shares into the keyblob as share0 || share1,
  // matching the p384_masked_scalar_t layout.
  HARDENED_TRY(hardened_memcpy(private_key->keyblob, share0.data,
                               kP384MaskedScalarShareWords));
  HARDENED_TRY(
      hardened_memcpy(private_key->keyblob + kP384MaskedScalarShareWords,
                      share1.data, kP384MaskedScalarShareWords));

  // Set the blinded key checksum.
  private_key->checksum = otcrypto_integrity_blinded_checksum(private_key);

  return eval_exit_non_service(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ecc_p384_private_key_export(
    const otcrypto_blinded_key_t *private_key, otcrypto_word32_buf_t *share0,
    otcrypto_word32_buf_t *share1) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (share0 == NULL || share0->data == NULL || share1 == NULL ||
      share1->data == NULL || private_key == NULL ||
      private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Check the output buffer lengths: each must be exactly 448 bits (384-bit
  // scalar + 64 redundant bits for side-channel protection).
  if (launder32(share0->len) != kP384MaskedScalarShareWords ||
      launder32(share1->len) != kP384MaskedScalarShareWords) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(share0->len, kP384MaskedScalarShareWords);
  HARDENED_CHECK_EQ(share1->len, kP384MaskedScalarShareWords);

  // Check the key mode; both ECDSA and ECDH P-384 modes are accepted since
  // the private key representation is identical for both.
  if (private_key->config.key_mode != kOtcryptoKeyModeEcdsaP384 &&
      private_key->config.key_mode != kOtcryptoKeyModeEcdhP384) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Export is only supported for software-backed keys.
  if (launder32(private_key->config.hw_backed) != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);

  // Check that the key is marked exportable.
  if (launder32(private_key->config.exportable) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.exportable, kHardenedBoolTrue);

  // Check that the private key length is correct.
  HARDENED_TRY(p384_private_key_length_check(private_key));

  // Check the integrity of the provided private key.
  if (otcrypto_integrity_blinded_key_check(private_key) != kHardenedBoolTrue) {
    // COVERAGE (MISSING) Corrupted private key checksum on export is not
    // covered.
    return OTCRYPTO_BAD_ARGS;
  }

  // Randomize output buffers before writing secret data.
  hardened_memshred(share0->data, kP384MaskedScalarShareWords);
  hardened_memshred(share1->data, kP384MaskedScalarShareWords);

  // Copy the keyblob shares into the caller-supplied output buffers.
  HARDENED_TRY(hardened_memcpy(share0->data, private_key->keyblob,
                               kP384MaskedScalarShareWords));
  HARDENED_TRY(hardened_memcpy(
      share1->data, private_key->keyblob + kP384MaskedScalarShareWords,
      kP384MaskedScalarShareWords));

  return eval_exit_non_service(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ecc_p384_arith_share_private_key(
    const otcrypto_const_word32_buf_t *bool_private_key_share0,
    const otcrypto_const_word32_buf_t *bool_private_key_share1,
    otcrypto_blinded_key_t *arith_private_key) {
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

  // The key shares must resided in 448-bit buffers.
  if (launder32(bool_private_key_share0->len) != kP384MaskedScalarShareWords ||
      launder32(bool_private_key_share1->len) != kP384MaskedScalarShareWords) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(bool_private_key_share0->len, kP384MaskedScalarShareWords);
  HARDENED_CHECK_EQ(bool_private_key_share1->len, kP384MaskedScalarShareWords);

  // Check the key mode; both ECDSA and ECDH P-384 modes are accepted since
  // the private key representation is identical for both.
  if (arith_private_key->config.key_mode != kOtcryptoKeyModeEcdsaP384 &&
      arith_private_key->config.key_mode != kOtcryptoKeyModeEcdhP384) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Import is only supported for software-backed keys.
  if (launder32(arith_private_key->config.hw_backed) != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(arith_private_key->config.hw_backed, kHardenedBoolFalse);

  // Check that the caller-allocated keyblob matches the expected P-384 layout.
  HARDENED_TRY(p384_private_key_length_check(arith_private_key));

  // Randomize the keyblob before writing secret data.
  hardened_memshred(arith_private_key->keyblob,
                    kP384MaskedScalarTotalShareWords);

  p384_masked_scalar_t boolean_private_scalar;
  p384_masked_scalar_t arith_private_scalar;
  HARDENED_TRY(hardened_memcpy(boolean_private_scalar.share0,
                               bool_private_key_share0->data,
                               kP384MaskedScalarShareWords));
  HARDENED_TRY(hardened_memcpy(boolean_private_scalar.share1,
                               bool_private_key_share1->data,
                               kP384MaskedScalarShareWords));
  boolean_private_scalar.checksum =
      p384_masked_scalar_checksum(&boolean_private_scalar);

  // Invoke the sharing routine.
  HARDENED_TRY_WIPE_DMEM(p384_arith_share_private_key(&boolean_private_scalar,
                                                      &arith_private_scalar));

  hardened_memshred((uint32_t *)&boolean_private_scalar,
                    kP384MaskedScalarTotalShareWords);

  // Copy the two arithmetic shares into the output buffer.
  HARDENED_TRY(hardened_memcpy(arith_private_key->keyblob,
                               arith_private_scalar.share0,
                               kP384MaskedScalarTotalShareWords));

  hardened_memshred((uint32_t *)&arith_private_scalar,
                    kP384MaskedScalarTotalShareWords);

  // Set the shared key checksum.
  arith_private_key->checksum =
      otcrypto_integrity_blinded_checksum(arith_private_key);

  HARDENED_CHECK_EQ(OTCRYPTO_CHECK_BUF(bool_private_key_share0),
                    kHardenedBoolTrue);
  HARDENED_CHECK_EQ(OTCRYPTO_CHECK_BUF(bool_private_key_share1),
                    kHardenedBoolTrue);

  return eval_exit_non_service(OTCRYPTO_OK);
}
