// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdbool.h>
#include <stdint.h>

#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/drivers/otp.h"
#include "sw/device/silicon_creator/lib/manifest_def.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_verify.h"

#include "hw/top/otp_ctrl_regs.h"

OTTF_DEFINE_TEST_CONFIG();

bool test_main(void) {
  lifecycle_state_t lc = lifecycle_state_get();
  uintptr_t manifest_addr = (uintptr_t)manifest_def_get();
  char slot =
      manifest_addr >= NVM_DATA_BASE_ADDR + NVM_SLOT_B_START_BYTES ? 'B' : 'A';
  LOG_INFO("rom_ext_slot=%c, lc_state=0x%08x, spx_en=0x%08x, spx_en_otp=0x%08x",
           slot, lc, sigverify_spx_verify_enabled(lc),
           otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_SIGVERIFY_SPX_EN_OFFSET));
  return true;
}
