// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_ECC_NIST_CURVE_H_
#define OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_ECC_NIST_CURVE_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/crypto/drivers/otbn.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

/**
 * Hardened curve identifier for NIST prime curves (P-256 / P-384).
 *
 * Values are 11-bit bitwise complements (Hamming distance 11) that fit in a
 * single RISC-V immediate load instruction.
 */
typedef enum nist_curve_id {
  kNistCurveP256 = 0x2a5,
  kNistCurveP384 = 0x55a,
} nist_curve_id_t;

enum {
  /**
   * Maximum word lengths across supported NIST curves (P-256 and P-384).
   */
  kNistCurveMaxScalarWords = 12,
  kNistCurveMaxCoordWords = 12,
  kNistCurveMaxMaskedScalarShareWords = 14,
  kNistCurveMaxMaskedScalarTotalShareWords =
      2 * kNistCurveMaxMaskedScalarShareWords,
  kNistCurveMaxSharedSecretWords = 2 * kNistCurveMaxCoordWords,
};

/**
 * Pure-integer curve parameters safe to store in `.rodata` under PIC.
 */
typedef struct nist_curve_params {
  uint8_t scalar_words;
  uint8_t coord_words;
  uint8_t masked_scalar_share_words;
  uint8_t scalar_padding_words;
  uint8_t coord_padding_words;
  uint8_t masked_scalar_padding_words;
  uint8_t has_attestation_seed;
  uint8_t check_invalid_point_cnts;
  uint32_t ins_cnt_keygen;
  uint32_t ins_cnt_keygen_sideload;
  uint32_t ins_cnt_ecdh;
  uint32_t ins_cnt_ecdh_sideload;
  uint32_t ins_cnt_ecdsa_sign_config_k;
  uint32_t ins_cnt_ecdsa_sign;
  uint32_t ins_cnt_ecdsa_sign_sideload;
  uint32_t ins_cnt_point_on_curve;
  uint32_t ins_cnt_point_on_curve_invld1;
  uint32_t ins_cnt_point_on_curve_invld2;
  uint32_t ins_cnt_point_on_curve_invld_x;
  uint32_t ins_cnt_point_on_curve_invld_y;
  uint32_t ins_cnt_base_point_mult;
  uint32_t ins_cnt_arith_share;
} nist_curve_params_t;

/**
 * OTBN DMEM addresses and mode constants for a NIST curve OTBN application.
 */
typedef struct nist_curve_otbn_syms {
  otbn_addr_t mode;
  otbn_addr_t msg;
  otbn_addr_t r;
  otbn_addr_t s;
  otbn_addr_t x;
  otbn_addr_t y;
  otbn_addr_t d0_io;
  otbn_addr_t d1_io;
  otbn_addr_t k0_io;
  otbn_addr_t k1_io;
  otbn_addr_t x_r;
  otbn_addr_t ok;
  otbn_addr_t ecdh_x0;
  otbn_addr_t ecdh_x1;
  otbn_addr_t ecdh_y0;
  otbn_addr_t ecdh_y1;
  otbn_addr_t attestation_additional_seed;
  uint32_t mode_keygen;
  uint32_t mode_sign;
  uint32_t mode_sign_config_k;
  uint32_t mode_verify;
  uint32_t mode_ecdh;
  uint32_t mode_sideload_keygen;
  uint32_t mode_sideload_sign;
  uint32_t mode_sideload_ecdh;
  uint32_t mode_pointoncrv_check;
  uint32_t mode_base_point_mult;
  uint32_t mode_arith_share_secret_key;
} nist_curve_otbn_syms_t;

/**
 * Stack-allocated descriptor combining an OTBN app, symbol table, and
 * curve parameters (populated at runtime to remain position-independent).
 */
typedef struct nist_curve_desc {
  otbn_app_t app;
  const nist_curve_params_t *params;
  nist_curve_otbn_syms_t syms;
} nist_curve_desc_t;

/**
 * Compute the CRC32 checksum over share0 of a masked scalar.
 */
uint32_t nist_curve_masked_scalar_checksum(const uint32_t *share0,
                                           size_t share_bytes);

/**
 * Verify the CRC32 checksum over share0 of a masked scalar.
 */
OT_WARN_UNUSED_RESULT
hardened_bool_t nist_curve_masked_scalar_checksum_check(const uint32_t *share0,
                                                        uint32_t checksum,
                                                        size_t share_bytes);

/**
 * Compute the CRC32 checksum over share0 of an ECDH shared key point.
 */
uint32_t nist_curve_ecdh_shared_key_checksum(const uint32_t *x_share0,
                                             const uint32_t *y_share0,
                                             size_t coord_bytes);

/**
 * Verify the CRC32 checksum over share0 of an ECDH shared key point.
 */
OT_WARN_UNUSED_RESULT
hardened_bool_t nist_curve_ecdh_shared_key_checksum_check(
    const uint32_t *x_share0, const uint32_t *y_share0, uint32_t checksum,
    size_t coord_bytes);

OT_WARN_UNUSED_RESULT
status_t nist_curve_keygen_start(const nist_curve_desc_t *desc);

OT_WARN_UNUSED_RESULT
status_t nist_curve_sideload_keygen_start(
    const nist_curve_desc_t *desc,
    const otcrypto_const_word32_buf_t *attestation_seed);

OT_WARN_UNUSED_RESULT
status_t nist_curve_keygen_finalize(const nist_curve_desc_t *desc,
                                    uint32_t *share0, uint32_t *share1,
                                    uint32_t *checksum, uint32_t *pub_x,
                                    uint32_t *pub_y);

OT_WARN_UNUSED_RESULT
status_t nist_curve_sideload_keygen_finalize(const nist_curve_desc_t *desc,
                                             uint32_t *pub_x, uint32_t *pub_y);

OT_WARN_UNUSED_RESULT
status_t nist_curve_ecdsa_sign_start(const nist_curve_desc_t *desc,
                                     const uint32_t *digest,
                                     const uint32_t *priv_share0,
                                     const uint32_t *priv_share1,
                                     uint32_t priv_checksum);

OT_WARN_UNUSED_RESULT
status_t nist_curve_ecdsa_sign_config_k_start(
    const nist_curve_desc_t *desc, const uint32_t *digest,
    const uint32_t *priv_share0, const uint32_t *priv_share1,
    uint32_t priv_checksum, const uint32_t *k_share0, const uint32_t *k_share1,
    uint32_t k_checksum);

OT_WARN_UNUSED_RESULT
status_t nist_curve_ecdsa_sideload_sign_start(
    const nist_curve_desc_t *desc, const uint32_t *digest,
    const otcrypto_const_word32_buf_t *attestation_seed);

OT_WARN_UNUSED_RESULT
status_t nist_curve_ecdsa_sign_finalize(const nist_curve_desc_t *desc,
                                        uint32_t *sig_r, uint32_t *sig_s);

OT_WARN_UNUSED_RESULT
status_t nist_curve_ecdsa_verify_start(
    const nist_curve_desc_t *desc, const uint32_t *sig_r, const uint32_t *sig_s,
    const uint32_t *digest, const uint32_t *pub_x, const uint32_t *pub_y);

OT_WARN_UNUSED_RESULT
status_t nist_curve_ecdsa_verify_finalize(const nist_curve_desc_t *desc,
                                          const uint32_t *sig_r,
                                          hardened_bool_t *result);

OT_WARN_UNUSED_RESULT
status_t nist_curve_ecdh_start(const nist_curve_desc_t *desc,
                               const uint32_t *priv_share0,
                               const uint32_t *priv_share1,
                               uint32_t priv_checksum, const uint32_t *pub_x,
                               const uint32_t *pub_y);

OT_WARN_UNUSED_RESULT
status_t nist_curve_ecdh_finalize(const nist_curve_desc_t *desc,
                                  uint32_t *x_share0, uint32_t *x_share1,
                                  uint32_t *y_share0, uint32_t *y_share1,
                                  uint32_t *checksum,
                                  hardened_bool_t *is_sideloaded);

OT_WARN_UNUSED_RESULT
status_t nist_curve_sideload_ecdh_start(const nist_curve_desc_t *desc,
                                        const uint32_t *pub_x,
                                        const uint32_t *pub_y);

OT_WARN_UNUSED_RESULT
status_t nist_curve_point_on_curve_check(const nist_curve_desc_t *desc,
                                         const uint32_t *pt_x,
                                         const uint32_t *pt_y,
                                         hardened_bool_t *result);

OT_WARN_UNUSED_RESULT
status_t nist_curve_base_point_mult(const nist_curve_desc_t *desc,
                                    const uint32_t *priv_share0,
                                    const uint32_t *priv_share1,
                                    uint32_t priv_checksum, uint32_t *pub_x,
                                    uint32_t *pub_y);

OT_WARN_UNUSED_RESULT
status_t nist_curve_arith_share_private_key(const nist_curve_desc_t *desc,
                                            const uint32_t *bool_share0,
                                            const uint32_t *bool_share1,
                                            uint32_t bool_checksum,
                                            uint32_t *arith_share0,
                                            uint32_t *arith_share1);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_ECC_NIST_CURVE_H_
