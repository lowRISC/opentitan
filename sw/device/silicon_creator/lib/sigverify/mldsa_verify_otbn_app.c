// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify_otbn_app.h"

#include <stddef.h>

#include "sw/device/silicon_creator/lib/drivers/otbn.h"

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

static const mldsa87_otbn_desc_t kLocalMldsa87OtbnDesc = {
    .magic = kMldsa87OtbnDescMagic,
    .version = kMldsa87OtbnDescVersion1,
    .size = sizeof(mldsa87_otbn_desc_t),
    .flags = kMldsa87OtbnFlagKeygenSideload,
    .imm_base_addr = 0,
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

rom_error_t mldsa_otbn_app_resolve(const mldsa87_otbn_desc_t **desc) {
  if (desc == NULL) {
    return kErrorSigverifyBadMldsaOtbnDesc;
  }
  *desc = &kLocalMldsa87OtbnDesc;
  return kErrorOk;
}
