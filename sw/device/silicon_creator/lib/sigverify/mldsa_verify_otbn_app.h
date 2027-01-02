// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_VERIFY_OTBN_APP_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_VERIFY_OTBN_APP_H_

#include "sw/device/silicon_creator/lib/drivers/otbn.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

enum {
  /**
   * Mode selector written to `mldsa87_mode` in OTBN `run_mldsa87` DMEM.
   *
   * Must match `MLDSA87_MODE_VERIFY` in `sw/otbn/crypto/mldsa87/mldsa87.inc`.
   */
  kMldsa87ModeVerify = 0x1f9b0e52,

  /**
   * Multi-bit status tokens written to `mldsa87_verify_res_ok` by OTBN
   * `mldsa87_verify.s`.
   */
  kMldsa87StatusOk = 0x7baf73d2,
  kMldsa87StatusFail = 0xadf1aebd,
};

/**
 * OTBN binary image and DMEM symbol addresses for `run_mldsa87`.
 */
extern const sc_otbn_app_t kMldsaVerifyOtbnApp;
extern const sc_otbn_addr_t kMldsaVerifyOtbnMode;
extern const sc_otbn_addr_t kMldsaVerifyOtbnPk;
extern const sc_otbn_addr_t kMldsaVerifyOtbnSig;
extern const sc_otbn_addr_t kMldsaVerifyOtbnMu;
extern const sc_otbn_addr_t kMldsaVerifyOtbnResOk;
extern const sc_otbn_addr_t kMldsaVerifyOtbnResCTildePrime;

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_VERIFY_OTBN_APP_H_
