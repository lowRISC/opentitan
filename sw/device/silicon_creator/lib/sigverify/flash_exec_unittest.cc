// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/sigverify/flash_exec.h"

#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify.h"
#include "sw/device/silicon_creator/lib/sigverify/rsa_verify.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_verify.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/flash_ctrl_regs.h"

static_assert((kSigverifyMldsaSuccess ^ kSigverifySpxSuccess) ==
                  kSigverifyFlashExec,
              "ML-DSA and SPHINCS+ success tokens must XOR to flash_exec.");
static_assert((kSigverifyMldsaSuccess ^ kSigverifySpxDisabledOtp) ==
                  kSigverifyFlashExec,
              "ML-DSA success and SPX-disabled tokens must XOR to flash_exec.");

namespace flash_exec_unittest {
namespace {

TEST(FlashExec, MagicValues) {
  EXPECT_EQ(kSigverifyFlashExec, FLASH_CTRL_PARAM_EXEC_EN);
  EXPECT_EQ(kSigverifyRsaSuccess ^ kSigverifySpxSuccess,
            FLASH_CTRL_PARAM_EXEC_EN);
  EXPECT_EQ(kSigverifyMldsaSuccess ^ kSigverifySpxSuccess,
            FLASH_CTRL_PARAM_EXEC_EN);
  EXPECT_EQ(kSigverifyMldsaSuccess ^ kSigverifySpxDisabledOtp,
            FLASH_CTRL_PARAM_EXEC_EN);
  EXPECT_EQ(kSigverifyMldsaSuccess, kSigverifyRsaSuccess);
  EXPECT_EQ(kSigverifySpxDisabledOtp, kSigverifySpxSuccess);
}

}  // namespace
}  // namespace flash_exec_unittest
