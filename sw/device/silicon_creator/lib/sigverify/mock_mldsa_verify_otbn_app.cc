// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/sigverify/mock_mldsa_verify_otbn_app.h"

namespace {
constexpr uint32_t kFakeImem[4] = {0x11111111, 0x22222222, 0x33333333,
                                   0x44444444};
constexpr uint32_t kFakeDmem[2] = {0x55555555, 0x66666666};
}  // namespace

namespace rom_test {

const mldsa87_otbn_desc_t kMockMldsa87OtbnDesc = {
    .magic = kMldsa87OtbnDescMagic,
    .version = kMldsa87OtbnDescVersion1,
    .size = sizeof(mldsa87_otbn_desc_t),
    .flags = kMldsa87OtbnFlagKeygenSideload,
    .imm_base_addr = 0,
    .app =
        {
            .imem_start = kFakeImem,
            .imem_end = kFakeImem + 4,
            .dmem_data_start = kFakeDmem,
            .dmem_data_end = kFakeDmem + 2,
            .dmem_data_start_addr = 0x0000,
        },
    .sym_mode = 0x0000,
    .sym_pk_rho = 0x1aa0,
    .sym_sig_c_tilde = 0x24c0,
    .sym_mu = 0x0080,
    .sym_verify_res_ok = 0x0240,
    .sym_verify_res_c_tilde_prime = 0x0280,
    .sym_sk_tr = 0x0220,
    .sym_keygen_xi_share0 = 0x3140,
    .sym_sig_z = 0x2500,
    .sym_sig_h = 0x3680,
    .reserved = {0},
};

}  // namespace rom_test

extern "C" {
rom_error_t mldsa_otbn_app_resolve(const mldsa87_otbn_desc_t **desc) {
  return rom_test::MockMldsaVerifyOtbnApp::Instance().Resolve(desc);
}
}  // extern "C"
