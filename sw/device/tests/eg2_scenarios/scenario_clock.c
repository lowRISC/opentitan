// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/clkmgr_regs.h"
#include "hw/top/hmac_regs.h"
#include "hw/top/kmac_regs.h"

static bool set_hint(uint32_t hints, uint32_t mask) {
  eg2_dev_write32(kDtInstanceIdClkmgr, CLKMGR_CLK_HINTS_REG_OFFSET, hints);
  for (uint32_t i = 0; i < 10000; ++i) {
    uint32_t active =
        eg2_dev_read32(kDtInstanceIdClkmgr, CLKMGR_CLK_HINTS_STATUS_REG_OFFSET);
    if ((active & mask) == (hints & mask))
      return true;
  }
  return false;
}

scenario_result_t scenario_clock(const scenario_command_t *c) {
  scenario_result_t r = {.digest = kScenarioHashStart};
  // CLK_HINTS bit 1 controls HMAC and bit 2 controls KMAC.
  const uint32_t mask = 1u << c->arg[0];
  const uint32_t saved =
      eg2_dev_read32(kDtInstanceIdClkmgr, CLKMGR_CLK_HINTS_REG_OFFSET);
  const bool hmac = c->arg[0] == 1;
  const dt_instance_id_t dev = hmac ? kDtInstanceIdHmac : kDtInstanceIdKmac;
  const uint32_t offset =
      hmac ? HMAC_INTR_ENABLE_REG_OFFSET : KMAC_INTR_ENABLE_REG_OFFSET;
  if (!scenario_check(&r, set_hint(saved | mask, mask), true,
                      kScenarioTimeout) ||
      !scenario_check(&r, set_hint(saved & ~mask, mask), true,
                      kScenarioTimeout) ||
      !scenario_check(&r, set_hint(saved | mask, mask), true,
                      kScenarioTimeout)) {
    goto restore;
  }

  // A status bit alone does not establish that the peripheral works.
  // Both interrupt enables have three writable bits.
  uint32_t original = eg2_dev_read32(dev, offset);
  eg2_dev_write32(dev, offset, c->arg[1]);
  scenario_equal(&r, eg2_dev_read32(dev, offset), c->arg[1]);
  eg2_dev_write32(dev, offset, c->arg[1] ^ 7);
  scenario_equal(&r, eg2_dev_read32(dev, offset), c->arg[1] ^ 7);
  eg2_dev_write32(dev, offset, original);
  scenario_check(&r, eg2_dev_read32(dev, offset), original,
                 kScenarioCleanupFailure);
restore:
  scenario_check(&r, set_hint(saved, mask), true, kScenarioCleanupFailure);
  scenario_check(
      &r, eg2_dev_read32(kDtInstanceIdClkmgr, CLKMGR_CLK_HINTS_REG_OFFSET),
      saved, kScenarioCleanupFailure);
  return r;
}
