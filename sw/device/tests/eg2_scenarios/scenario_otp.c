// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/lc_ctrl_regs.h"
#include "hw/top/otp_ctrl_regs.h"

static bool dai_idle(void) {
  for (unsigned i = 0; i < 10000; ++i) {
    uint32_t status =
        eg2_dev_read32(kDtInstanceIdOtpCtrl, OTP_CTRL_STATUS_REG_OFFSET);
    if (status & (1u << OTP_CTRL_STATUS_DAI_IDLE_BIT))
      return true;
  }
  return false;
}

scenario_result_t scenario_otp(const scenario_command_t *c) {
  scenario_result_t r = {.digest = kScenarioHashStart};
  const dt_instance_id_t dev = kDtInstanceIdOtpCtrl;
  const uint32_t address = OTP_CTRL_PARAM_SCRATCH_OFFSET + 4 * c->arg[0];
  const uint32_t window = OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET + address;
  const uint32_t expected = 0xa5730000u + c->arg[0];
  const uint32_t error =
      OTP_CTRL_ERR_CODE_0_REG_OFFSET + 4 * OTP_CTRL_PARAM_NUM_PART;

  scenario_equal(
      &r, eg2_dev_read32(kDtInstanceIdLcCtrl, LC_CTRL_LC_STATE_REG_OFFSET),
      LC_CTRL_LC_STATE_STATE_VALUE_RMA);
  if (!scenario_check(&r, dai_idle(), true, kScenarioTimeout))
    return r;
  eg2_dev_write32(dev, OTP_CTRL_DIRECT_ACCESS_ADDRESS_REG_OFFSET, address);
  eg2_dev_write32(dev, OTP_CTRL_DIRECT_ACCESS_CMD_REG_OFFSET,
                  1u << OTP_CTRL_DIRECT_ACCESS_CMD_RD_BIT);
  if (!scenario_check(&r, dai_idle(), true, kScenarioTimeout))
    return r;
  scenario_equal(&r, eg2_dev_read32(dev, error), 0);
  scenario_equal(&r,
                 eg2_dev_read32(dev, OTP_CTRL_DIRECT_ACCESS_RDATA_0_REG_OFFSET),
                 expected);
  scenario_equal(&r, eg2_dev_read32(dev, window), expected);
  eg2_dev_write32(dev, OTP_CTRL_INTR_STATE_REG_OFFSET,
                  1u << OTP_CTRL_INTR_STATE_OTP_OPERATION_DONE_BIT);
  if (c->id != kScenarioOtpLock || r.status != kScenarioOk)
    return r;

  // Terminal command. Software cannot reopen the DAI before reset.
  const uint32_t lock = OTP_CTRL_DIRECT_ACCESS_REGWEN_REG_OFFSET;
  scenario_equal(&r, eg2_dev_read32(dev, lock), 1);
  eg2_dev_write32(dev, lock, 0);
  scenario_equal(&r, eg2_dev_read32(dev, lock), 0);
  eg2_dev_write32(dev, lock, 1);
  scenario_equal(&r, eg2_dev_read32(dev, lock), 0);
  eg2_dev_write32(dev, OTP_CTRL_DIRECT_ACCESS_ADDRESS_REG_OFFSET, address ^ 4);
  scenario_equal(&r,
                 eg2_dev_read32(dev, OTP_CTRL_DIRECT_ACCESS_ADDRESS_REG_OFFSET),
                 address);
  scenario_equal(&r, eg2_dev_read32(dev, window), expected);
  scenario_equal(&r, eg2_dev_read32(dev, window ^ 4), expected ^ 1);
  return r;
}
