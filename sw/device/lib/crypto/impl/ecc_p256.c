// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/include/ecc_p256.h"

#include "sw/device/lib/crypto/impl/cmvp.h"
#include "sw/device/lib/crypto/impl/ecc/p256.h"
#include "sw/device/lib/crypto/impl/ecc_nist.h"
#include "sw/device/lib/crypto/impl/keyblob.h"
#include "sw/device/lib/crypto/impl/state.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('p', '2', '5')

/**
 * Derives and loads a hardware-backed attestation key into OTBN.
 */
OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t
load_attestation_diversification(const otcrypto_blinded_key_t *private_key) {
  keymgr_diversification_t diversification;
  HARDENED_TRY(
      keyblob_to_keymgr_diversification(private_key, &diversification));
  return keymgr_generate_key_otbn(diversification, kHardenedBoolTrue);
}

otcrypto_status_t otcrypto_ecdsa_p256_keygen(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  return ecc_nist_keygen(private_key, public_key, kHardenedBoolFalse,
                         kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdsa_p256_dice_keygen(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key,
    const otcrypto_const_word32_buf_t *attestation_seed) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ECDSA_P256_DICE_KEYGEN);
  HARDENED_TRY(otcrypto_ecdsa_p256_dice_keygen_async_start(private_key,
                                                           attestation_seed));
  HARDENED_TRY(
      otcrypto_ecdsa_p256_dice_keygen_async_finalize(private_key, public_key));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ecdsa_p256_sign_config_k(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_blinded_key_t *secret_scalar,
    const otcrypto_hash_digest_t message_digest,
    otcrypto_word32_buf_t *signature) {
  return ecc_nist_ecdsa_sign_config_k(
      private_key, secret_scalar, message_digest, signature, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdsa_p256_sign(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_hash_digest_t message_digest,
    otcrypto_word32_buf_t *signature) {
  return ecc_nist_ecdsa_sign(private_key, message_digest, signature,
                             kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdsa_p256_verify(
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_hash_digest_t message_digest,
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result) {
  return ecc_nist_ecdsa_verify(public_key, message_digest, signature,
                               verification_result, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdsa_p256_hash_sign_verify_final(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key, otcrypto_hash_context_t *ctx,
    otcrypto_word32_buf_t *signature) {
  return ecc_nist_ecdsa_hash_sign_verify_final(private_key, public_key, ctx,
                                               signature, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdsa_p256_hash_verify_final(
    const otcrypto_unblinded_key_t *public_key, otcrypto_hash_context_t *ctx,
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result) {
  return ecc_nist_ecdsa_hash_verify_final(public_key, ctx, signature,
                                          verification_result, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdsa_p256_sign_verify(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_hash_digest_t message_digest,
    otcrypto_word32_buf_t *signature) {
  return ecc_nist_ecdsa_sign_verify(private_key, public_key, message_digest,
                                    signature, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdh_p256_keygen(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  return ecc_nist_keygen(private_key, public_key, kHardenedBoolTrue,
                         kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdh_p256(const otcrypto_blinded_key_t *private_key,
                                     const otcrypto_unblinded_key_t *public_key,
                                     otcrypto_blinded_key_t *shared_secret) {
  return ecc_nist_ecdh(private_key, public_key, shared_secret, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecc_p256_point_on_curve(
    const otcrypto_unblinded_key_t *point, hardened_bool_t *check_result) {
  return ecc_nist_point_on_curve(point, check_result, kNistCurveP256);
}

status_t otcrypto_ecc_p256_base_point_mult(
    const otcrypto_blinded_key_t *private_key,
    otcrypto_unblinded_key_t *public_key) {
  return ecc_nist_base_point_mult(private_key, public_key, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdsa_p256_keygen_async_start(
    const otcrypto_blinded_key_t *private_key) {
  return ecc_nist_keygen_async_start(private_key, kHardenedBoolFalse,
                                     kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdsa_p256_keygen_async_finalize(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  return ecc_nist_keygen_async_finalize(private_key, public_key,
                                        kHardenedBoolFalse, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdsa_p256_dice_keygen_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_const_word32_buf_t *attestation_seed) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ECDSA_P256_DICE_KEYGEN_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK(kTestP256BasePointMulBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key == NULL || private_key->keyblob == NULL) {
    // COVERAGE (MISSING) Null private_key in DICE keygen is not covered.
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Check the key mode.
  if (launder32(private_key->config.key_mode) != kOtcryptoKeyModeEcdsaP256) {
    // COVERAGE (MISSING) Bad key mode in DICE keygen is not covered.
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_mode, kOtcryptoKeyModeEcdsaP256);

  // Reject a software-backed key before reading its buffer.
  if (launder32(private_key->config.hw_backed) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolTrue);

  HARDENED_TRY(ecc_nist_private_key_length_check(private_key, kNistCurveP256));

  if (otcrypto_integrity_blinded_key_check(private_key) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(
      launder32(otcrypto_integrity_blinded_key_check(private_key)),
      kHardenedBoolTrue);

  hardened_bool_t should_wipe
      __attribute__((cleanup(ecc_nist_sideload_wipe_guard))) =
          kHardenedBoolTrue;
  HARDENED_TRY(load_attestation_diversification(private_key));
  HARDENED_TRY_WIPE_DMEM(
      p256_sideload_attestation_keygen_start(attestation_seed));
  should_wipe = kHardenedBoolFalse;

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ecdsa_p256_dice_keygen_async_finalize(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ECDSA_P256_DICE_KEYGEN_ASYNC_FINALIZE);
  HARDENED_TRY(
      otcrypto_ecdsa_p256_keygen_async_finalize(private_key, public_key));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ecdsa_p256_sign_config_k_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_blinded_key_t *secret_scalar,
    const otcrypto_hash_digest_t message_digest) {
  return ecc_nist_ecdsa_sign_config_k_async_start(
      private_key, secret_scalar, message_digest, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdsa_p256_sign_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_hash_digest_t message_digest) {
  return ecc_nist_ecdsa_sign_async_start(private_key, message_digest,
                                         kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdsa_p256_sign_async_finalize(
    otcrypto_word32_buf_t *signature) {
  return ecc_nist_ecdsa_sign_async_finalize(signature, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdsa_p256_dice_sign_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_hash_digest_t message_digest,
    const otcrypto_const_word32_buf_t *attestation_seed) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ECDSA_P256_DICE_SIGN_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK(kTestP256SignBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Reject a software-backed key before reading its buffer.
  if (launder32(private_key->config.hw_backed) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolTrue);

  HARDENED_TRY(ecc_nist_ecdsa_sign_async_start_setup(
      private_key, message_digest, kNistCurveP256));

  hardened_bool_t should_wipe
      __attribute__((cleanup(ecc_nist_sideload_wipe_guard))) =
          kHardenedBoolTrue;
  HARDENED_TRY(load_attestation_diversification(private_key));
  HARDENED_TRY_WIPE_DMEM(p256_sideload_attestation_sign_start(
      message_digest.data, attestation_seed));
  should_wipe = kHardenedBoolFalse;

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ecdsa_p256_dice_sign_async_finalize(
    otcrypto_word32_buf_t *signature) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ECDSA_P256_DICE_SIGN_ASYNC_FINALIZE);
  HARDENED_TRY(otcrypto_ecdsa_p256_sign_async_finalize(signature));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ecdsa_p256_verify_async_start(
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_hash_digest_t message_digest,
    const otcrypto_const_word32_buf_t *signature) {
  return ecc_nist_ecdsa_verify_async_start(public_key, message_digest,
                                           signature, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdsa_p256_verify_async_finalize(
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result) {
  return ecc_nist_ecdsa_verify_async_finalize(signature, verification_result,
                                              kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdh_p256_keygen_async_start(
    const otcrypto_blinded_key_t *private_key) {
  return ecc_nist_keygen_async_start(private_key, kHardenedBoolTrue,
                                     kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdh_p256_keygen_async_finalize(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  return ecc_nist_keygen_async_finalize(private_key, public_key,
                                        kHardenedBoolTrue, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdh_p256_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key) {
  return ecc_nist_ecdh_async_start(private_key, public_key, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecdh_p256_async_finalize(
    otcrypto_blinded_key_t *shared_secret) {
  return ecc_nist_ecdh_async_finalize(shared_secret, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecc_p256_public_key_import(
    const otcrypto_const_word32_buf_t x, const otcrypto_const_word32_buf_t y,
    otcrypto_unblinded_key_t *public_key) {
  return ecc_nist_public_key_import(x, y, public_key, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecc_p256_public_key_export(
    const otcrypto_unblinded_key_t *public_key, otcrypto_word32_buf_t *x,
    otcrypto_word32_buf_t *y) {
  return ecc_nist_public_key_export(public_key, x, y, kNistCurveP256);
}

otcrypto_status_t otcrypto_ecc_p256_private_key_import(
    otcrypto_const_word32_buf_t share0, otcrypto_const_word32_buf_t share1,
    otcrypto_blinded_key_t *private_key) {
  return ecc_nist_private_key_import(share0, share1, private_key,
                                     kNistCurveP256);
}

otcrypto_status_t otcrypto_ecc_p256_private_key_export(
    const otcrypto_blinded_key_t *private_key, otcrypto_word32_buf_t *share0,
    otcrypto_word32_buf_t *share1) {
  return ecc_nist_private_key_export(private_key, share0, share1,
                                     kNistCurveP256);
}

otcrypto_status_t otcrypto_ecc_p256_arith_share_private_key(
    const otcrypto_const_word32_buf_t *bool_private_key_share0,
    const otcrypto_const_word32_buf_t *bool_private_key_share1,
    otcrypto_blinded_key_t *arith_private_key) {
  return ecc_nist_arith_share_private_key(bool_private_key_share0,
                                          bool_private_key_share1,
                                          arith_private_key, kNistCurveP256);
}
