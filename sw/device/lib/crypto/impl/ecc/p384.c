// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/impl/ecc/p384.h"

#include "sw/device/lib/crypto/drivers/otbn.h"
#include "sw/device/lib/crypto/impl/ecc/nist_curve.h"

// Declare the OTBN app.
OTBN_DECLARE_APP_SYMBOLS(run_p384);

// Declare offsets for input and output buffers.
OTBN_DECLARE_SYMBOL_ADDR(run_p384, mode);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, msg);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, r);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, s);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, x);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, y);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, d0_io);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, d1_io);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, k0_io);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, k1_io);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, x_r);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, ok);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, ecdh_x0);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, ecdh_x1);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, ecdh_y0);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, ecdh_y1);

// Declare mode constants.
OTBN_DECLARE_SYMBOL_ADDR(run_p384, MODE_KEYGEN);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, MODE_SIGN);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, MODE_SIGN_CONFIG_K);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, MODE_VERIFY);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, MODE_ECDH);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, MODE_SIDELOAD_KEYGEN);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, MODE_SIDELOAD_SIGN);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, MODE_SIDELOAD_ECDH);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, MODE_POINTONCRV_CHECK);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, MODE_BASE_POINT_MULT);
OTBN_DECLARE_SYMBOL_ADDR(run_p384, MODE_ARITH_SHARE_SECRET_KEY);

static const nist_curve_params_t kP384CurveParams = {
    .scalar_words = kP384ScalarWords,
    .coord_words = kP384CoordWords,
    .masked_scalar_share_words = kP384MaskedScalarShareWords,
    .scalar_padding_words =
        (kOtbnWideWordNumWords - (kP384ScalarWords % kOtbnWideWordNumWords)) %
        kOtbnWideWordNumWords,
    .coord_padding_words =
        (kOtbnWideWordNumWords - (kP384CoordWords % kOtbnWideWordNumWords)) %
        kOtbnWideWordNumWords,
    .masked_scalar_padding_words =
        (kOtbnWideWordNumWords -
         (kP384MaskedScalarShareWords % kOtbnWideWordNumWords)) %
        kOtbnWideWordNumWords,
    .has_attestation_seed = 0,
    .check_invalid_point_cnts = 1,
    .ins_cnt_keygen = 1975470,
    .ins_cnt_keygen_sideload = 1975373,
    .ins_cnt_ecdh = 1999639,
    .ins_cnt_ecdh_sideload = 1999793,
    .ins_cnt_ecdsa_sign_config_k = 1613970,
    .ins_cnt_ecdsa_sign = 1614199,
    .ins_cnt_ecdsa_sign_sideload = 1614353,
    .ins_cnt_point_on_curve = 357,
    .ins_cnt_point_on_curve_invld1 = 348,
    .ins_cnt_point_on_curve_invld2 = 355,
    .ins_cnt_point_on_curve_invld_x = 40,
    .ins_cnt_point_on_curve_invld_y = 48,
    .ins_cnt_base_point_mult = 1975226,
    .ins_cnt_arith_share = 275,
    .syms =
        {
            .mode = OTBN_ADDR_T_STATIC_INIT(run_p384, mode),
            .msg = OTBN_ADDR_T_STATIC_INIT(run_p384, msg),
            .r = OTBN_ADDR_T_STATIC_INIT(run_p384, r),
            .s = OTBN_ADDR_T_STATIC_INIT(run_p384, s),
            .x = OTBN_ADDR_T_STATIC_INIT(run_p384, x),
            .y = OTBN_ADDR_T_STATIC_INIT(run_p384, y),
            .d0_io = OTBN_ADDR_T_STATIC_INIT(run_p384, d0_io),
            .d1_io = OTBN_ADDR_T_STATIC_INIT(run_p384, d1_io),
            .k0_io = OTBN_ADDR_T_STATIC_INIT(run_p384, k0_io),
            .k1_io = OTBN_ADDR_T_STATIC_INIT(run_p384, k1_io),
            .x_r = OTBN_ADDR_T_STATIC_INIT(run_p384, x_r),
            .ok = OTBN_ADDR_T_STATIC_INIT(run_p384, ok),
            .ecdh_x0 = OTBN_ADDR_T_STATIC_INIT(run_p384, ecdh_x0),
            .ecdh_x1 = OTBN_ADDR_T_STATIC_INIT(run_p384, ecdh_x1),
            .ecdh_y0 = OTBN_ADDR_T_STATIC_INIT(run_p384, ecdh_y0),
            .ecdh_y1 = OTBN_ADDR_T_STATIC_INIT(run_p384, ecdh_y1),
            .attestation_additional_seed = 0,
            .mode_keygen = OTBN_ADDR_T_STATIC_INIT(run_p384, MODE_KEYGEN),
            .mode_sign = OTBN_ADDR_T_STATIC_INIT(run_p384, MODE_SIGN),
            .mode_sign_config_k =
                OTBN_ADDR_T_STATIC_INIT(run_p384, MODE_SIGN_CONFIG_K),
            .mode_verify = OTBN_ADDR_T_STATIC_INIT(run_p384, MODE_VERIFY),
            .mode_ecdh = OTBN_ADDR_T_STATIC_INIT(run_p384, MODE_ECDH),
            .mode_sideload_keygen =
                OTBN_ADDR_T_STATIC_INIT(run_p384, MODE_SIDELOAD_KEYGEN),
            .mode_sideload_sign =
                OTBN_ADDR_T_STATIC_INIT(run_p384, MODE_SIDELOAD_SIGN),
            .mode_sideload_ecdh =
                OTBN_ADDR_T_STATIC_INIT(run_p384, MODE_SIDELOAD_ECDH),
            .mode_pointoncrv_check =
                OTBN_ADDR_T_STATIC_INIT(run_p384, MODE_POINTONCRV_CHECK),
            .mode_base_point_mult =
                OTBN_ADDR_T_STATIC_INIT(run_p384, MODE_BASE_POINT_MULT),
            .mode_arith_share_secret_key =
                OTBN_ADDR_T_STATIC_INIT(run_p384, MODE_ARITH_SHARE_SECRET_KEY),
        },
};

nist_curve_desc_t p384_get_curve_desc(void) {
  return (nist_curve_desc_t){
      .app = OTBN_APP_T_INIT(run_p384),
      .params = &kP384CurveParams,
  };
}

uint32_t p384_masked_scalar_checksum(const p384_masked_scalar_t *scalar) {
  return nist_curve_masked_scalar_checksum(scalar->share0,
                                           kP384MaskedScalarShareBytes);
}

hardened_bool_t p384_masked_scalar_checksum_check(
    const p384_masked_scalar_t *scalar) {
  return nist_curve_masked_scalar_checksum_check(
      scalar->share0, scalar->checksum, kP384MaskedScalarShareBytes);
}

uint32_t p384_ecdh_shared_key_checksum(const p384_ecdh_shared_key_t *key) {
  return nist_curve_ecdh_shared_key_checksum(key->x_share0, key->y_share0,
                                             kP384CoordBytes);
}

hardened_bool_t p384_ecdh_shared_key_checksum_check(
    const p384_ecdh_shared_key_t *key) {
  return nist_curve_ecdh_shared_key_checksum_check(
      key->x_share0, key->y_share0, key->checksum, kP384CoordBytes);
}

status_t p384_keygen_start(void) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_keygen_start(&desc);
}

status_t p384_keygen_finalize(p384_masked_scalar_t *private_key,
                              p384_point_t *public_key) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_keygen_finalize(&desc, private_key->share0,
                                    private_key->share1, &private_key->checksum,
                                    public_key->x, public_key->y);
}

status_t p384_sideload_keygen_start(void) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_sideload_keygen_start(&desc, NULL);
}

status_t p384_sideload_keygen_finalize(p384_point_t *public_key) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_sideload_keygen_finalize(&desc, public_key->x,
                                             public_key->y);
}

status_t p384_ecdsa_sign_start(const uint32_t digest[kP384ScalarWords],
                               p384_masked_scalar_t *private_key) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_ecdsa_sign_start(&desc, digest, private_key->share0,
                                     private_key->share1,
                                     private_key->checksum);
}

status_t p384_ecdsa_sign_config_k_start(const uint32_t digest[kP384ScalarWords],
                                        p384_masked_scalar_t *private_key,
                                        p384_masked_scalar_t *secret_scalar) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_ecdsa_sign_config_k_start(
      &desc, digest, private_key->share0, private_key->share1,
      private_key->checksum, secret_scalar->share0, secret_scalar->share1,
      secret_scalar->checksum);
}

status_t p384_ecdsa_sideload_sign_start(
    const uint32_t digest[kP384ScalarWords]) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_ecdsa_sideload_sign_start(&desc, digest, NULL);
}

status_t p384_ecdsa_sign_finalize(p384_ecdsa_signature_t *result) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_ecdsa_sign_finalize(&desc, result->r, result->s);
}

status_t p384_ecdsa_verify_start(const p384_ecdsa_signature_t *signature,
                                 const uint32_t digest[kP384ScalarWords],
                                 const p384_point_t *public_key) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_ecdsa_verify_start(&desc, signature->r, signature->s,
                                       digest, public_key->x, public_key->y);
}

status_t p384_ecdsa_verify_finalize(const p384_ecdsa_signature_t *signature,
                                    hardened_bool_t *result) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_ecdsa_verify_finalize(&desc, signature->r, result);
}

status_t p384_ecdh_start(p384_masked_scalar_t *private_key,
                         const p384_point_t *public_key) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_ecdh_start(&desc, private_key->share0, private_key->share1,
                               private_key->checksum, public_key->x,
                               public_key->y);
}

status_t p384_ecdh_finalize(p384_ecdh_shared_key_t *shared_key,
                            hardened_bool_t *is_sideloaded) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_ecdh_finalize(
      &desc, shared_key->x_share0, shared_key->x_share1, shared_key->y_share0,
      shared_key->y_share1, &shared_key->checksum, is_sideloaded);
}

status_t p384_sideload_ecdh_start(const p384_point_t *public_key) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_sideload_ecdh_start(&desc, public_key->x, public_key->y);
}

status_t p384_point_on_curve_check(const p384_point_t *point,
                                   hardened_bool_t *result) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_point_on_curve_check(&desc, point->x, point->y, result);
}

status_t p384_base_point_mult(p384_masked_scalar_t *private_key,
                              p384_point_t *public_key) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_base_point_mult(&desc, private_key->share0,
                                    private_key->share1, private_key->checksum,
                                    public_key->x, public_key->y);
}

status_t p384_arith_share_private_key(p384_masked_scalar_t *boolean_private_key,
                                      p384_masked_scalar_t *arith_private_key) {
  nist_curve_desc_t desc = p384_get_curve_desc();
  return nist_curve_arith_share_private_key(
      &desc, boolean_private_key->share0, boolean_private_key->share1,
      boolean_private_key->checksum, arith_private_key->share0,
      arith_private_key->share1);
}
