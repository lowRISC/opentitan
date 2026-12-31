// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/impl/ecc/nist_curve.h"

#include "sw/device/lib/base/crc32.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/crypto/drivers/keymgr.h"
#include "sw/device/lib/crypto/drivers/otbn.h"
#include "sw/device/lib/crypto/include/integrity.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('n', 'c', 'r')

enum {
  /**
   * Mode is represented by a single word.
   */
  kNistCurveModeWords = 1,
  /**
   * Size of the OTBN attestation seed buffer in 32-bit words (P-256 DICE).
   */
  kOtbnAttestationSeedBufferWords = 2 * kOtbnWideWordNumWords,
  /**
   * Maximum attestation seed length in words (matches P-256 share size = 10).
   */
  kNistDiceAttestationMaxSeedLength = 10,
};

OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t nist_curve_init_otbn(
    const nist_curve_desc_t *desc, uint32_t mode) {
  HARDENED_TRY(otbn_load_app(desc->app));
  return otbn_dmem_write(kNistCurveModeWords, &mode, desc->params->syms.mode);
}

OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t nist_curve_write_point(
    const nist_curve_desc_t *desc, const uint32_t *pt_x, const uint32_t *pt_y) {
  const nist_curve_params_t *p = desc->params;
  HARDENED_TRY(otbn_dmem_write(p->coord_words, pt_x, desc->params->syms.x));
  HARDENED_TRY(otbn_dmem_write(p->coord_words, pt_y, desc->params->syms.y));
  if (p->coord_padding_words > 0) {
    size_t coord_bytes = p->coord_words * sizeof(uint32_t);
    HARDENED_TRY(otbn_dmem_set(p->coord_padding_words, 0,
                               desc->params->syms.x + coord_bytes));
    return otbn_dmem_set(p->coord_padding_words, 0,
                         desc->params->syms.y + coord_bytes);
  }
  return OTCRYPTO_OK;
}

OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t nist_curve_read_point(
    const nist_curve_desc_t *desc, uint32_t *pt_x, uint32_t *pt_y) {
  const nist_curve_params_t *p = desc->params;
  HARDENED_TRY(otbn_dmem_read(p->coord_words, desc->params->syms.x, pt_x));
  return otbn_dmem_read(p->coord_words, desc->params->syms.y, pt_y);
}

OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t
nist_curve_write_attestation_seed(
    const nist_curve_desc_t *desc,
    const otcrypto_const_word32_buf_t *attestation_seed) {
  otbn_addr_t seed_addr = desc->params->syms.attestation_additional_seed;
  if (attestation_seed == NULL) {
    return otbn_dmem_set(kOtbnAttestationSeedBufferWords, 0, seed_addr);
  }

  if (launder32(attestation_seed->len) > kNistDiceAttestationMaxSeedLength) {
    // COVERAGE (MISSING) We do not cover too long attestation seed inputs.
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(attestation_seed));

  HARDENED_TRY(otbn_dmem_write(attestation_seed->len, attestation_seed->data,
                               seed_addr));
  return otbn_dmem_set(kOtbnAttestationSeedBufferWords - attestation_seed->len,
                       0, seed_addr + attestation_seed->len * sizeof(uint32_t));
}

OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t nist_curve_check_otbn_status(
    const nist_curve_desc_t *desc) {
  uint32_t ok;
  HARDENED_TRY(otbn_dmem_read(1, desc->params->syms.ok, &ok));
  if (launder32(ok) != kHardenedBoolTrue) {
    HARDENED_TRY(otbn_dmem_sec_wipe());
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(ok, kHardenedBoolTrue);
  return OTCRYPTO_OK;
}

OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t
nist_curve_masked_scalar_write(const nist_curve_desc_t *desc,
                               const uint32_t *share0, const uint32_t *share1,
                               uint32_t checksum, otbn_addr_t share0_addr,
                               otbn_addr_t share1_addr) {
  const nist_curve_params_t *p = desc->params;
  size_t share_words = p->masked_scalar_share_words;
  size_t share_bytes = share_words * sizeof(uint32_t);
  HARDENED_TRY(otbn_dmem_write(share_words, share0, share0_addr));
  HARDENED_TRY(otbn_dmem_write(share_words, share1, share1_addr));
  HARDENED_CHECK_EQ(
      nist_curve_masked_scalar_checksum_check(share0, checksum, share_bytes),
      kHardenedBoolTrue);

  // Write trailing 0s so that OTBN's wide-word read of the share does not
  // cause an error.
  HARDENED_TRY(otbn_dmem_set(p->masked_scalar_padding_words, 0,
                             share0_addr + share_bytes));
  HARDENED_TRY(otbn_dmem_set(p->masked_scalar_padding_words, 0,
                             share1_addr + share_bytes));

  return OTCRYPTO_OK;
}

OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t nist_curve_scalar_write(
    const nist_curve_desc_t *desc, const uint32_t *src, otbn_addr_t addr) {
  const nist_curve_params_t *p = desc->params;
  HARDENED_TRY(otbn_dmem_write(p->scalar_words, src, addr));
  if (p->scalar_padding_words > 0) {
    return otbn_dmem_set(p->scalar_padding_words, 0,
                         addr + p->scalar_words * sizeof(uint32_t));
  }
  return OTCRYPTO_OK;
}

OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t nist_curve_set_message_digest(
    const nist_curve_desc_t *desc, const uint32_t *digest) {
  // Swap all bytes so OTBN can interpret the digest as a little-endian
  // integer instead of big-endian (FIPS 186-5, section B.2.1).
  size_t scalar_words = desc->params->scalar_words;
  uint32_t digest_little_endian[kNistCurveMaxScalarWords];
  size_t i = 0;
  for (; launder32(i) < scalar_words; i++) {
    digest_little_endian[i] = __builtin_bswap32(digest[scalar_words - 1 - i]);
  }
  HARDENED_CHECK_EQ(i, scalar_words);
  return nist_curve_scalar_write(desc, digest_little_endian,
                                 desc->params->syms.msg);
}

uint32_t nist_curve_masked_scalar_checksum(const uint32_t *share0,
                                           size_t share_bytes) {
  uint32_t ctx;
  crc32_init(&ctx);
  // Compute the checksum only over a single share to avoid side-channel
  // leakage.
  crc32_add(&ctx, (const unsigned char *)share0, share_bytes);
  return crc32_finish(&ctx);
}

hardened_bool_t nist_curve_masked_scalar_checksum_check(const uint32_t *share0,
                                                        uint32_t checksum,
                                                        size_t share_bytes) {
  if (checksum ==
      launder32(nist_curve_masked_scalar_checksum(share0, share_bytes))) {
    return kHardenedBoolTrue;
  }
  // COVERAGE (FI CM) We only provide correct encoded scalars, this is to check
  // for faults.
  return kHardenedBoolFalse;
}

uint32_t nist_curve_ecdh_shared_key_checksum(const uint32_t *x_share0,
                                             const uint32_t *y_share0,
                                             size_t coord_bytes) {
  uint32_t ctx;
  crc32_init(&ctx);
  // Compute the checksum only over a single share to avoid side-channel
  // leakage.
  crc32_add(&ctx, (const unsigned char *)x_share0, coord_bytes);
  crc32_add(&ctx, (const unsigned char *)y_share0, coord_bytes);
  return crc32_finish(&ctx);
}

hardened_bool_t nist_curve_ecdh_shared_key_checksum_check(
    const uint32_t *x_share0, const uint32_t *y_share0, uint32_t checksum,
    size_t coord_bytes) {
  if (checksum == launder32(nist_curve_ecdh_shared_key_checksum(
                      x_share0, y_share0, coord_bytes))) {
    return kHardenedBoolTrue;
  }
  // COVERAGE (FI CM) We only provide correct encoded keys, this is to check for
  // faults.
  return kHardenedBoolFalse;
}

status_t nist_curve_keygen_start(const nist_curve_desc_t *desc) {
  HARDENED_TRY(nist_curve_init_otbn(desc, desc->params->syms.mode_keygen));
  return otbn_execute();
}

status_t nist_curve_sideload_keygen_start(
    const nist_curve_desc_t *desc,
    const otcrypto_const_word32_buf_t *attestation_seed) {
  HARDENED_TRY(
      nist_curve_init_otbn(desc, desc->params->syms.mode_sideload_keygen));
  if (desc->params->has_attestation_seed) {
    HARDENED_TRY(nist_curve_write_attestation_seed(desc, attestation_seed));
  }
  return otbn_execute();
}

status_t nist_curve_keygen_finalize(const nist_curve_desc_t *desc,
                                    uint32_t *share0, uint32_t *share1,
                                    uint32_t *checksum, uint32_t *pub_x,
                                    uint32_t *pub_y) {
  const nist_curve_params_t *p = desc->params;
  HARDENED_TRY(otbn_busy_wait_for_done());
  HARDENED_CHECK_EQ(otbn_instruction_count_get(), p->ins_cnt_keygen);

  size_t share_words = p->masked_scalar_share_words;
  HARDENED_TRY(otbn_dmem_read(share_words, desc->params->syms.d0_io, share0));
  HARDENED_TRY(otbn_dmem_read(share_words, desc->params->syms.d1_io, share1));
  *checksum =
      nist_curve_masked_scalar_checksum(share0, share_words * sizeof(uint32_t));

  HARDENED_TRY(nist_curve_read_point(desc, pub_x, pub_y));
  return otbn_dmem_sec_wipe();
}

status_t nist_curve_sideload_keygen_finalize(const nist_curve_desc_t *desc,
                                             uint32_t *pub_x, uint32_t *pub_y) {
  HARDENED_TRY(otbn_busy_wait_for_done());
  HARDENED_TRY(keymgr_sideload_clear_otbn());
  HARDENED_CHECK_EQ(otbn_instruction_count_get(),
                    desc->params->ins_cnt_keygen_sideload);

  HARDENED_TRY(nist_curve_read_point(desc, pub_x, pub_y));
  return otbn_dmem_sec_wipe();
}

status_t nist_curve_ecdsa_sign_start(const nist_curve_desc_t *desc,
                                     const uint32_t *digest,
                                     const uint32_t *priv_share0,
                                     const uint32_t *priv_share1,
                                     uint32_t priv_checksum) {
  HARDENED_TRY(nist_curve_init_otbn(desc, desc->params->syms.mode_sign));
  HARDENED_TRY(nist_curve_set_message_digest(desc, digest));
  HARDENED_TRY(nist_curve_masked_scalar_write(
      desc, priv_share0, priv_share1, priv_checksum, desc->params->syms.d0_io,
      desc->params->syms.d1_io));
  return otbn_execute();
}

status_t nist_curve_ecdsa_sign_config_k_start(
    const nist_curve_desc_t *desc, const uint32_t *digest,
    const uint32_t *priv_share0, const uint32_t *priv_share1,
    uint32_t priv_checksum, const uint32_t *k_share0, const uint32_t *k_share1,
    uint32_t k_checksum) {
  HARDENED_TRY(
      nist_curve_init_otbn(desc, desc->params->syms.mode_sign_config_k));
  HARDENED_TRY(nist_curve_set_message_digest(desc, digest));
  HARDENED_TRY(nist_curve_masked_scalar_write(
      desc, priv_share0, priv_share1, priv_checksum, desc->params->syms.d0_io,
      desc->params->syms.d1_io));
  HARDENED_TRY(nist_curve_masked_scalar_write(
      desc, k_share0, k_share1, k_checksum, desc->params->syms.k0_io,
      desc->params->syms.k1_io));
  return otbn_execute();
}

status_t nist_curve_ecdsa_sideload_sign_start(
    const nist_curve_desc_t *desc, const uint32_t *digest,
    const otcrypto_const_word32_buf_t *attestation_seed) {
  HARDENED_TRY(
      nist_curve_init_otbn(desc, desc->params->syms.mode_sideload_sign));
  if (desc->params->has_attestation_seed) {
    HARDENED_TRY(nist_curve_write_attestation_seed(desc, attestation_seed));
  }
  HARDENED_TRY(nist_curve_set_message_digest(desc, digest));
  return otbn_execute();
}

status_t nist_curve_ecdsa_sign_finalize(const nist_curve_desc_t *desc,
                                        uint32_t *sig_r, uint32_t *sig_s) {
  const nist_curve_params_t *p = desc->params;
  HARDENED_TRY(otbn_busy_wait_for_done());
  HARDENED_TRY(keymgr_sideload_clear_otbn());
  uint32_t ins_cnt = otbn_instruction_count_get();
  if (launder32(ins_cnt) == p->ins_cnt_ecdsa_sign_sideload) {
    HARDENED_CHECK_EQ(ins_cnt, p->ins_cnt_ecdsa_sign_sideload);
  } else if (launder32(ins_cnt) == p->ins_cnt_ecdsa_sign_config_k) {
    HARDENED_CHECK_EQ(ins_cnt, p->ins_cnt_ecdsa_sign_config_k);
  } else {
    HARDENED_CHECK_EQ(ins_cnt, p->ins_cnt_ecdsa_sign);
  }

  HARDENED_TRY(otbn_dmem_read(p->scalar_words, desc->params->syms.r, sig_r));
  HARDENED_TRY(otbn_dmem_read(p->scalar_words, desc->params->syms.s, sig_s));
  return otbn_dmem_sec_wipe();
}

status_t nist_curve_ecdsa_verify_start(
    const nist_curve_desc_t *desc, const uint32_t *sig_r, const uint32_t *sig_s,
    const uint32_t *digest, const uint32_t *pub_x, const uint32_t *pub_y) {
  HARDENED_TRY(nist_curve_init_otbn(desc, desc->params->syms.mode_verify));
  HARDENED_TRY(nist_curve_set_message_digest(desc, digest));
  HARDENED_TRY(nist_curve_scalar_write(desc, sig_r, desc->params->syms.r));
  HARDENED_TRY(nist_curve_scalar_write(desc, sig_s, desc->params->syms.s));
  HARDENED_TRY(nist_curve_write_point(desc, pub_x, pub_y));
  return otbn_execute();
}

status_t nist_curve_ecdsa_verify_finalize(const nist_curve_desc_t *desc,
                                          const uint32_t *sig_r,
                                          hardened_bool_t *result) {
  *result = kHardenedBoolFalse;
  HARDENED_TRY(otbn_busy_wait_for_done());
  HARDENED_TRY(nist_curve_check_otbn_status(desc));

  size_t scalar_words = desc->params->scalar_words;
  uint32_t x_r[kNistCurveMaxScalarWords];
  HARDENED_TRY(otbn_dmem_read(scalar_words, desc->params->syms.x_r, x_r));

  *result = (hardened_bool_t)0;
  *result |= hardened_memeq(x_r, sig_r, scalar_words);
  return otbn_dmem_sec_wipe();
}

status_t nist_curve_ecdh_start(const nist_curve_desc_t *desc,
                               const uint32_t *priv_share0,
                               const uint32_t *priv_share1,
                               uint32_t priv_checksum, const uint32_t *pub_x,
                               const uint32_t *pub_y) {
  HARDENED_TRY(nist_curve_init_otbn(desc, desc->params->syms.mode_ecdh));
  HARDENED_TRY(nist_curve_masked_scalar_write(
      desc, priv_share0, priv_share1, priv_checksum, desc->params->syms.d0_io,
      desc->params->syms.d1_io));
  HARDENED_TRY(nist_curve_write_point(desc, pub_x, pub_y));
  return otbn_execute();
}

status_t nist_curve_ecdh_finalize(const nist_curve_desc_t *desc,
                                  uint32_t *x_share0, uint32_t *x_share1,
                                  uint32_t *y_share0, uint32_t *y_share1,
                                  uint32_t *checksum,
                                  hardened_bool_t *is_sideloaded) {
  const nist_curve_params_t *p = desc->params;
  HARDENED_TRY(otbn_busy_wait_for_done());
  HARDENED_TRY(keymgr_sideload_clear_otbn());
  HARDENED_TRY(nist_curve_check_otbn_status(desc));

  uint32_t ins_cnt = otbn_instruction_count_get();
  if (launder32(ins_cnt) == p->ins_cnt_ecdh_sideload) {
    HARDENED_CHECK_EQ(ins_cnt, p->ins_cnt_ecdh_sideload);
    if (is_sideloaded != NULL) {
      *is_sideloaded = kHardenedBoolTrue;
    }
  } else {
    HARDENED_CHECK_EQ(ins_cnt, p->ins_cnt_ecdh);
    if (is_sideloaded != NULL) {
      *is_sideloaded = kHardenedBoolFalse;
    }
  }

  size_t coord_words = p->coord_words;
  HARDENED_TRY(
      otbn_dmem_read(coord_words, desc->params->syms.ecdh_x0, x_share0));
  HARDENED_TRY(
      otbn_dmem_read(coord_words, desc->params->syms.ecdh_x1, x_share1));
  HARDENED_TRY(
      otbn_dmem_read(coord_words, desc->params->syms.ecdh_y0, y_share0));
  HARDENED_TRY(
      otbn_dmem_read(coord_words, desc->params->syms.ecdh_y1, y_share1));

  *checksum = nist_curve_ecdh_shared_key_checksum(
      x_share0, y_share0, coord_words * sizeof(uint32_t));
  return otbn_dmem_sec_wipe();
}

status_t nist_curve_sideload_ecdh_start(const nist_curve_desc_t *desc,
                                        const uint32_t *pub_x,
                                        const uint32_t *pub_y) {
  HARDENED_TRY(
      nist_curve_init_otbn(desc, desc->params->syms.mode_sideload_ecdh));
  HARDENED_TRY(nist_curve_write_point(desc, pub_x, pub_y));
  if (desc->params->has_attestation_seed) {
    HARDENED_TRY(nist_curve_write_attestation_seed(desc, NULL));
  }
  return otbn_execute();
}

status_t nist_curve_point_on_curve_check(const nist_curve_desc_t *desc,
                                         const uint32_t *pt_x,
                                         const uint32_t *pt_y,
                                         hardened_bool_t *result) {
  const nist_curve_params_t *p = desc->params;
  HARDENED_TRY(
      nist_curve_init_otbn(desc, desc->params->syms.mode_pointoncrv_check));
  HARDENED_TRY(nist_curve_write_point(desc, pt_x, pt_y));
  HARDENED_TRY(otbn_execute_sync());

  uint32_t ins_cnt = otbn_instruction_count_get();
  if (!p->check_invalid_point_cnts) {
    HARDENED_CHECK_EQ(ins_cnt, p->ins_cnt_point_on_curve);
  } else if (launder32(ins_cnt) == p->ins_cnt_point_on_curve) {
    HARDENED_CHECK_EQ(ins_cnt, p->ins_cnt_point_on_curve);
  } else if (launder32(ins_cnt) == p->ins_cnt_point_on_curve_invld1) {
    HARDENED_CHECK_EQ(ins_cnt, p->ins_cnt_point_on_curve_invld1);
  } else if (launder32(ins_cnt) == p->ins_cnt_point_on_curve_invld_x) {
    HARDENED_CHECK_EQ(ins_cnt, p->ins_cnt_point_on_curve_invld_x);
  } else if (launder32(ins_cnt) == p->ins_cnt_point_on_curve_invld_y) {
    HARDENED_CHECK_EQ(ins_cnt, p->ins_cnt_point_on_curve_invld_y);
  } else {
    // COVERAGE (MISSING) We do not cover PointOnCurveCheckInvld2.
    HARDENED_CHECK_EQ(ins_cnt, p->ins_cnt_point_on_curve_invld2);
  }

  HARDENED_TRY(otbn_dmem_read(1, desc->params->syms.ok, result));
  return otbn_dmem_sec_wipe();
}

status_t nist_curve_base_point_mult(const nist_curve_desc_t *desc,
                                    const uint32_t *priv_share0,
                                    const uint32_t *priv_share1,
                                    uint32_t priv_checksum, uint32_t *pub_x,
                                    uint32_t *pub_y) {
  HARDENED_TRY(
      nist_curve_init_otbn(desc, desc->params->syms.mode_base_point_mult));
  HARDENED_TRY(nist_curve_masked_scalar_write(
      desc, priv_share0, priv_share1, priv_checksum, desc->params->syms.d0_io,
      desc->params->syms.d1_io));
  HARDENED_TRY(otbn_execute_sync());
  HARDENED_CHECK_EQ(otbn_instruction_count_get(),
                    desc->params->ins_cnt_base_point_mult);

  HARDENED_TRY(nist_curve_read_point(desc, pub_x, pub_y));
  return otbn_dmem_sec_wipe();
}

status_t nist_curve_arith_share_private_key(const nist_curve_desc_t *desc,
                                            const uint32_t *bool_share0,
                                            const uint32_t *bool_share1,
                                            uint32_t bool_checksum,
                                            uint32_t *arith_share0,
                                            uint32_t *arith_share1) {
  const nist_curve_params_t *p = desc->params;
  HARDENED_TRY(nist_curve_init_otbn(
      desc, desc->params->syms.mode_arith_share_secret_key));
  HARDENED_TRY(nist_curve_masked_scalar_write(
      desc, bool_share0, bool_share1, bool_checksum, desc->params->syms.d0_io,
      desc->params->syms.d1_io));
  HARDENED_TRY(otbn_execute_sync());
  HARDENED_CHECK_EQ(otbn_instruction_count_get(), p->ins_cnt_arith_share);

  size_t share_words = p->masked_scalar_share_words;
  HARDENED_TRY(
      otbn_dmem_read(share_words, desc->params->syms.d0_io, arith_share0));
  HARDENED_TRY(
      otbn_dmem_read(share_words, desc->params->syms.d1_io, arith_share1));
  return otbn_dmem_sec_wipe();
}
