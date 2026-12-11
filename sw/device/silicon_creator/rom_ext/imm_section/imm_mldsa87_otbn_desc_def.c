// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdint.h>

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/drivers/otbn.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify_otbn_app.h"

extern const char _rom_ext_immutable_start[];

OTBN_DECLARE_APP_SYMBOLS(run_mldsa87);
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_mode);
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_pk_rho);
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_sig_c_tilde);
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_mu);
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_verify_res_ok);
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_verify_res_c_tilde_prime);
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_sk_tr);
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_keygen_xi_share0);
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_sig_z);
OTBN_DECLARE_SYMBOL_ADDR(run_mldsa87, mldsa87_sig_h);

/**
 * Shared `run_mldsa87` OTBN descriptor placed in `IMM_ROM_EXT`'s `.rodata`
 * (`.imm_otbn_desc` section) and discovered by mutable `ROM_EXT` via
 * `imm_section_version_t.otbn_desc_offset`.
 *
 * RV32-only: embeds pointer-bearing `sc_otbn_app_t` and link-time
 * `_rom_ext_immutable_start` directly.
 */
OT_USED
OT_SECTION(".imm_otbn_desc")
const mldsa87_otbn_desc_t kImmMldsa87OtbnDesc = {
    .magic = kMldsa87OtbnDescMagic,
    .version = kMldsa87OtbnDescVersion1,
    .size = sizeof(mldsa87_otbn_desc_t),
    .flags = kMldsa87OtbnFlagKeygenSideload,
    .imm_base_addr = (uint32_t)(uintptr_t)_rom_ext_immutable_start,
    .app = OTBN_APP_T_INIT(run_mldsa87),
    .sym_mode = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_mode),
    .sym_pk_rho = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_pk_rho),
    .sym_sig_c_tilde = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_sig_c_tilde),
    .sym_mu = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_mu),
    .sym_verify_res_ok = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_verify_res_ok),
    .sym_verify_res_c_tilde_prime =
        OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_verify_res_c_tilde_prime),
    .sym_sk_tr = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_sk_tr),
    .sym_keygen_xi_share0 =
        OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_keygen_xi_share0),
    .sym_sig_z = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_sig_z),
    .sym_sig_h = OTBN_ADDR_T_INIT(run_mldsa87, mldsa87_sig_h),
    .reserved = {0},
};
