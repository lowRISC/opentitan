// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_VERIFY_OTBN_APP_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_VERIFY_OTBN_APP_H_

#include <stdint.h>

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/drivers/otbn.h"
#include "sw/device/silicon_creator/lib/error.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

enum {
  /** Magic identifier ("MLDO") for `mldsa87_otbn_desc_t`. */
  kMldsa87OtbnDescMagic = 0x4f444c4d,
  /** Version 1 of `mldsa87_otbn_desc_t`. */
  kMldsa87OtbnDescVersion1 = 1,
  /** Indicates the referenced `run_mldsa87` supports sideload keygen. */
  kMldsa87OtbnFlagKeygenSideload = 1u << 0,
};

/**
 * Stage-agnostic descriptor for an embedded `run_mldsa87` OTBN application.
 *
 * Because `sc_otbn_app_t` contains pointer fields, the 96-byte binary layout
 * and `imm_base_addr` validation are RV32-only (`OT_PLATFORM_RV32`). 64-bit
 * host unit tests use this type only through `mldsa_otbn_app_resolve()` mocks
 * and intentionally omit raw layout assertions.
 */
typedef struct mldsa87_otbn_desc {
  /** Must equal `kMldsa87OtbnDescMagic`. */
  uint32_t magic;
  /** Must equal `kMldsa87OtbnDescVersion1`. */
  uint32_t version;
  /** Must equal `sizeof(mldsa87_otbn_desc_t)` (96 B on RV32). */
  uint32_t size;
  /** Capability bitmask (e.g., `kMldsa87OtbnFlagKeygenSideload`). */
  uint32_t flags;
  /**
   * Link-time `_rom_ext_immutable_start` when emitted in `.imm_otbn_desc`
   * (0 when linked locally).
   */
  uint32_t imm_base_addr;
  /** Embedded `run_mldsa87` OTBN app image (20 B on RV32). */
  sc_otbn_app_t app;
  /** DMEM symbol addresses in `run_mldsa87`. */
  sc_otbn_addr_t sym_mode;
  sc_otbn_addr_t sym_pk_rho;
  sc_otbn_addr_t sym_sig_c_tilde;
  sc_otbn_addr_t sym_mu;
  sc_otbn_addr_t sym_verify_res_ok;
  sc_otbn_addr_t sym_verify_res_c_tilde_prime;
  sc_otbn_addr_t sym_sk_tr;
  sc_otbn_addr_t sym_keygen_xi_share0;
  sc_otbn_addr_t sym_sig_z;
  sc_otbn_addr_t sym_sig_h;
  /** Reserved for future expansion; must be zero. */
  uint32_t reserved[4];
} mldsa87_otbn_desc_t;

#ifdef OT_PLATFORM_RV32
OT_ASSERT_SIZE(sc_otbn_app_t, 20);
OT_ASSERT_SIZE(mldsa87_otbn_desc_t, 96);
#endif

/**
 * Resolves the `run_mldsa87` OTBN application descriptor for the active stage.
 *
 * Each boot stage links exactly one provider:
 * - Local provider (`:mldsa_verify_otbn_app`) for Mask ROM, functests, and
 *   host unit tests.
 * - Immutable-section `.rodata` provider (`:mldsa_verify_otbn_app_imm_desc`)
 *   for mutable `ROM_EXT` sharing `IMM_ROM_EXT`'s copy of `run_mldsa87`.
 *
 * @param[out] desc Pointer receiving the validated descriptor address.
 * @return `kErrorOk` on success, or `kErrorSigverifyBadMldsaOtbnDesc`.
 */
OT_WARN_UNUSED_RESULT
rom_error_t mldsa_otbn_app_resolve(const mldsa87_otbn_desc_t **desc);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_VERIFY_OTBN_APP_H_
