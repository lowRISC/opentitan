// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/include/ecc_p384.h"

#include "sw/device/lib/crypto/impl/ecc_nist.h"

otcrypto_status_t otcrypto_ecdsa_p384_keygen(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  return ecc_nist_keygen(private_key, public_key, kHardenedBoolFalse,
                         kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdsa_p384_sign_config_k(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_blinded_key_t *secret_scalar,
    const otcrypto_hash_digest_t message_digest,
    otcrypto_word32_buf_t *signature) {
  return ecc_nist_ecdsa_sign_config_k(
      private_key, secret_scalar, message_digest, signature, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdsa_p384_sign(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_hash_digest_t message_digest,
    otcrypto_word32_buf_t *signature) {
  return ecc_nist_ecdsa_sign(private_key, message_digest, signature,
                             kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdsa_p384_verify(
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_hash_digest_t message_digest,
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result) {
  return ecc_nist_ecdsa_verify(public_key, message_digest, signature,
                               verification_result, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdsa_p384_hash_sign_verify_final(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key, otcrypto_hash_context_t *ctx,
    otcrypto_word32_buf_t *signature) {
  return ecc_nist_ecdsa_hash_sign_verify_final(private_key, public_key, ctx,
                                               signature, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdsa_p384_hash_verify_final(
    const otcrypto_unblinded_key_t *public_key, otcrypto_hash_context_t *ctx,
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result) {
  return ecc_nist_ecdsa_hash_verify_final(public_key, ctx, signature,
                                          verification_result, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdsa_p384_sign_verify(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_hash_digest_t message_digest,
    otcrypto_word32_buf_t *signature) {
  return ecc_nist_ecdsa_sign_verify(private_key, public_key, message_digest,
                                    signature, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdh_p384_keygen(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  return ecc_nist_keygen(private_key, public_key, kHardenedBoolTrue,
                         kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdh_p384(const otcrypto_blinded_key_t *private_key,
                                     const otcrypto_unblinded_key_t *public_key,
                                     otcrypto_blinded_key_t *shared_secret) {
  return ecc_nist_ecdh(private_key, public_key, shared_secret, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecc_p384_point_on_curve(
    const otcrypto_unblinded_key_t *point, hardened_bool_t *check_result) {
  return ecc_nist_point_on_curve(point, check_result, kNistCurveP384);
}

status_t otcrypto_ecc_p384_base_point_mult(
    const otcrypto_blinded_key_t *private_key,
    otcrypto_unblinded_key_t *public_key) {
  return ecc_nist_base_point_mult(private_key, public_key, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdsa_p384_keygen_async_start(
    const otcrypto_blinded_key_t *private_key) {
  return ecc_nist_keygen_async_start(private_key, kHardenedBoolFalse,
                                     kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdsa_p384_keygen_async_finalize(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  return ecc_nist_keygen_async_finalize(private_key, public_key,
                                        kHardenedBoolFalse, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdsa_p384_sign_config_k_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_blinded_key_t *secret_scalar,
    const otcrypto_hash_digest_t message_digest) {
  return ecc_nist_ecdsa_sign_config_k_async_start(
      private_key, secret_scalar, message_digest, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdsa_p384_sign_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_hash_digest_t message_digest) {
  return ecc_nist_ecdsa_sign_async_start(private_key, message_digest,
                                         kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdsa_p384_sign_async_finalize(
    otcrypto_word32_buf_t *signature) {
  return ecc_nist_ecdsa_sign_async_finalize(signature, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdsa_p384_verify_async_start(
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_hash_digest_t message_digest,
    const otcrypto_const_word32_buf_t *signature) {
  return ecc_nist_ecdsa_verify_async_start(public_key, message_digest,
                                           signature, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdsa_p384_verify_async_finalize(
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result) {
  return ecc_nist_ecdsa_verify_async_finalize(signature, verification_result,
                                              kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdh_p384_keygen_async_start(
    const otcrypto_blinded_key_t *private_key) {
  return ecc_nist_keygen_async_start(private_key, kHardenedBoolTrue,
                                     kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdh_p384_keygen_async_finalize(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  return ecc_nist_keygen_async_finalize(private_key, public_key,
                                        kHardenedBoolTrue, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdh_p384_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key) {
  return ecc_nist_ecdh_async_start(private_key, public_key, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecdh_p384_async_finalize(
    otcrypto_blinded_key_t *shared_secret) {
  return ecc_nist_ecdh_async_finalize(shared_secret, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecc_p384_public_key_import(
    const otcrypto_const_word32_buf_t x, const otcrypto_const_word32_buf_t y,
    otcrypto_unblinded_key_t *public_key) {
  return ecc_nist_public_key_import(x, y, public_key, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecc_p384_public_key_export(
    const otcrypto_unblinded_key_t *public_key, otcrypto_word32_buf_t *x,
    otcrypto_word32_buf_t *y) {
  return ecc_nist_public_key_export(public_key, x, y, kNistCurveP384);
}

otcrypto_status_t otcrypto_ecc_p384_private_key_import(
    otcrypto_const_word32_buf_t share0, otcrypto_const_word32_buf_t share1,
    otcrypto_blinded_key_t *private_key) {
  return ecc_nist_private_key_import(share0, share1, private_key,
                                     kNistCurveP384);
}

otcrypto_status_t otcrypto_ecc_p384_private_key_export(
    const otcrypto_blinded_key_t *private_key, otcrypto_word32_buf_t *share0,
    otcrypto_word32_buf_t *share1) {
  return ecc_nist_private_key_export(private_key, share0, share1,
                                     kNistCurveP384);
}

otcrypto_status_t otcrypto_ecc_p384_arith_share_private_key(
    const otcrypto_const_word32_buf_t *bool_private_key_share0,
    const otcrypto_const_word32_buf_t *bool_private_key_share1,
    otcrypto_blinded_key_t *arith_private_key) {
  return ecc_nist_arith_share_private_key(bool_private_key_share0,
                                          bool_private_key_share1,
                                          arith_private_key, kNistCurveP384);
}
