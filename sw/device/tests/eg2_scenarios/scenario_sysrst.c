// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "hw/top/top_earlgrey.h"
#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/pinmux_regs.h"
#include "hw/top/sysrst_ctrl_regs.h"

scenario_result_t scenario_sysrst(const scenario_command_t *command) {
  static const uint32_t kInput[] = {
      kTopEarlgreyPinmuxPeripheralInSysrstCtrlKey0In,
      kTopEarlgreyPinmuxPeripheralInSysrstCtrlKey1In,
      kTopEarlgreyPinmuxPeripheralInSysrstCtrlKey2In,
  };
  static const uint32_t kPad[] = {
      kTopEarlgreyPinmuxInselIor1,
      kTopEarlgreyPinmuxInselIor3,
      kTopEarlgreyPinmuxInselIor5,
  };
  static const uint32_t kBit[] = {
      SYSRST_CTRL_PIN_IN_VALUE_KEY0_IN_BIT,
      SYSRST_CTRL_PIN_IN_VALUE_KEY1_IN_BIT,
      SYSRST_CTRL_PIN_IN_VALUE_KEY2_IN_BIT,
  };
  scenario_result_t r = {.digest = kScenarioHashStart};
  uint32_t key = command->arg[0];
  uint32_t offset = PINMUX_MIO_PERIPH_INSEL_0_REG_OFFSET + 4 * kInput[key];
  uint32_t saved = eg2_dev_read32(kDtInstanceIdPinmux, offset);
  eg2_dev_write32(kDtInstanceIdPinmux, offset, kPad[key]);
  scenario_equal(&r, eg2_dev_read32(kDtInstanceIdPinmux, offset), kPad[key]);
  for (uint32_t step = 0; step < 2; ++step) {
    scenario_check(&r, scenario_bench_sync(command, 12, step, key), true,
                   kScenarioTimeout);
    uint32_t pins = eg2_dev_read32(kDtInstanceIdSysrstCtrl,
                                   SYSRST_CTRL_PIN_IN_VALUE_REG_OFFSET);
    uint32_t level = (pins >> kBit[key]) & 1;
    scenario_equal(&r, level, command->arg[1] ^ step);
    r.observation |= level << step;
  }
  scenario_check(&r, scenario_bench_sync(command, 12, 2, key), true,
                 kScenarioTimeout);
  eg2_dev_write32(kDtInstanceIdPinmux, offset, saved);
  scenario_check(&r, eg2_dev_read32(kDtInstanceIdPinmux, offset), saved,
                 kScenarioCleanupFailure);
  r.has_observation = true;
  return r;
}
