// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_ECC_NIST_H_
#define OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_ECC_NIST_H_

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/crypto/impl/ecc/nist_curve.h"
#include "sw/device/lib/crypto/include/datatypes.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

/**
 * Sideload cleanup guard shared with P-256 DICE routines.
 */
void ecc_nist_sideload_wipe_guard(hardened_bool_t *should_wipe);

/**
 * Checks private key buffer lengths for the specified NIST curve.
 */
OT_WARN_UNUSED_RESULT
status_t ecc_nist_private_key_length_check(
    const otcrypto_blinded_key_t *private_key, nist_curve_id_t curve);

/**
 * Performs shared validation for ECDSA sign async start (and DICE sign start).
 */
OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_ecdsa_sign_async_start_setup(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_hash_digest_t message_digest, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_keygen(otcrypto_blinded_key_t *private_key,
                                  otcrypto_unblinded_key_t *public_key,
                                  hardened_bool_t is_ecdh,
                                  nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_keygen_async_start(
    const otcrypto_blinded_key_t *private_key, hardened_bool_t is_ecdh,
    nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_keygen_async_finalize(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key,
    hardened_bool_t is_ecdh, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_ecdsa_sign_config_k(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_blinded_key_t *secret_scalar,
    const otcrypto_hash_digest_t message_digest,
    otcrypto_word32_buf_t *signature, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_ecdsa_sign(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_hash_digest_t message_digest,
    otcrypto_word32_buf_t *signature, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_ecdsa_verify(
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_hash_digest_t message_digest,
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_ecdsa_hash_sign_verify_final(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key, otcrypto_hash_context_t *ctx,
    otcrypto_word32_buf_t *signature, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_ecdsa_hash_verify_final(
    const otcrypto_unblinded_key_t *public_key, otcrypto_hash_context_t *ctx,
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_ecdsa_sign_verify(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_hash_digest_t message_digest,
    otcrypto_word32_buf_t *signature, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_ecdsa_sign_config_k_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_blinded_key_t *secret_scalar,
    const otcrypto_hash_digest_t message_digest, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_ecdsa_sign_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_hash_digest_t message_digest, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_ecdsa_sign_async_finalize(
    otcrypto_word32_buf_t *signature, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_ecdsa_verify_async_start(
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_hash_digest_t message_digest,
    const otcrypto_const_word32_buf_t *signature, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_ecdsa_verify_async_finalize(
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_ecdh(const otcrypto_blinded_key_t *private_key,
                                const otcrypto_unblinded_key_t *public_key,
                                otcrypto_blinded_key_t *shared_secret,
                                nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_ecdh_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_ecdh_async_finalize(
    otcrypto_blinded_key_t *shared_secret, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_point_on_curve(const otcrypto_unblinded_key_t *point,
                                          hardened_bool_t *check_result,
                                          nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
status_t ecc_nist_base_point_mult(const otcrypto_blinded_key_t *private_key,
                                  otcrypto_unblinded_key_t *public_key,
                                  nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_public_key_import(
    const otcrypto_const_word32_buf_t x, const otcrypto_const_word32_buf_t y,
    otcrypto_unblinded_key_t *public_key, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_public_key_export(
    const otcrypto_unblinded_key_t *public_key, otcrypto_word32_buf_t *x,
    otcrypto_word32_buf_t *y, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_private_key_import(
    otcrypto_const_word32_buf_t share0, otcrypto_const_word32_buf_t share1,
    otcrypto_blinded_key_t *private_key, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_private_key_export(
    const otcrypto_blinded_key_t *private_key, otcrypto_word32_buf_t *share0,
    otcrypto_word32_buf_t *share1, nist_curve_id_t curve);

OT_WARN_UNUSED_RESULT
otcrypto_status_t ecc_nist_arith_share_private_key(
    const otcrypto_const_word32_buf_t *bool_private_key_share0,
    const otcrypto_const_word32_buf_t *bool_private_key_share1,
    otcrypto_blinded_key_t *arith_private_key, nist_curve_id_t curve);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_ECC_NIST_H_
