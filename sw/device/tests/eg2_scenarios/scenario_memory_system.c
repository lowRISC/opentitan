// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/gpio_regs.h"

scenario_result_t scenario_fabric(const scenario_command_t *c) {
  scenario_result_t r = {.digest = kScenarioHashStart};
  const dt_instance_id_t devs[] = {kDtInstanceIdGpio0, kDtInstanceIdGpio1};
  const uint32_t selected = c->arg[0];
  uint32_t out[2], oe[2];
  uint32_t expected[] = {c->arg[2], ~c->arg[2]};
  // Save both instances before changing either. Keep the pads undriven.
  for (unsigned i = 0; i < 2; ++i) {
    out[i] = eg2_dev_read32(devs[i], GPIO_DIRECT_OUT_REG_OFFSET);
    oe[i] = eg2_dev_read32(devs[i], GPIO_DIRECT_OE_REG_OFFSET);
  }
  for (unsigned i = 0; i < 2; ++i) {
    eg2_dev_write32(devs[i], GPIO_DIRECT_OE_REG_OFFSET, 0);
    eg2_dev_write32(devs[i], GPIO_DIRECT_OUT_REG_OFFSET, expected[i]);
  }
  for (unsigned i = 0; i < 2; ++i) {
    scenario_equal(&r, eg2_dev_read32(devs[i], GPIO_DIRECT_OUT_REG_OFFSET),
                   expected[i]);
  }

  expected[selected] = c->arg[3];
  eg2_dev_write32(devs[selected], GPIO_DIRECT_OUT_REG_OFFSET, c->arg[3]);
  if (c->id != kScenarioConnectivity) {
    scenario_send_event(c, 7, selected, c->arg[3]);
    if (c->id == kScenarioConcurrent) {
      uint32_t reads = 0;
      uint32_t mismatch = 0;
      const uint32_t other = selected ^ 1;
      while (!scenario_reply_available() && reads < 100000) {
        mismatch |= eg2_dev_read32(devs[other], GPIO_DIRECT_OUT_REG_OFFSET) ^
                    expected[other];
        ++reads;
      }
      scenario_check(&r, reads > 0 && reads < 100000, true, kScenarioTimeout);
      scenario_equal(&r, mismatch, 0);
    }
    scenario_check(&r, scenario_read_ack(c, 7, selected, c->arg[3]), true,
                   kScenarioTimeout);
  }
  for (unsigned i = 0; i < 2; ++i) {
    scenario_equal(&r, eg2_dev_read32(devs[i], GPIO_DIRECT_OUT_REG_OFFSET),
                   expected[i]);
  }
  for (unsigned i = 0; i < 2; ++i) {
    eg2_dev_write32(devs[i], GPIO_DIRECT_OUT_REG_OFFSET, out[i]);
    eg2_dev_write32(devs[i], GPIO_DIRECT_OE_REG_OFFSET, oe[i]);
    scenario_check(&r, eg2_dev_read32(devs[i], GPIO_DIRECT_OUT_REG_OFFSET),
                   out[i], kScenarioCleanupFailure);
    scenario_check(&r, eg2_dev_read32(devs[i], GPIO_DIRECT_OE_REG_OFFSET),
                   oe[i], kScenarioCleanupFailure);
  }
  return r;
}
