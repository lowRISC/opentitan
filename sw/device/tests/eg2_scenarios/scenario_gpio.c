// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "hw/top/top_earlgrey.h"
#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/gpio_regs.h"
#include "hw/top/pinmux_regs.h"

scenario_result_t scenario_gpio(const scenario_command_t *c) {
  scenario_result_t r = {.digest = kScenarioHashStart};
  const dt_instance_id_t gpio = kDtInstanceIdGpio1;
  const dt_instance_id_t mux = kDtInstanceIdPinmux;
  static const uint32_t kPads[] = {kTopEarlgreyMuxedPadsIor10,
                                   kTopEarlgreyMuxedPadsIor11,
                                   kTopEarlgreyMuxedPadsIor12};
  const uint32_t index = c->arg[0];
  const uint32_t bit = 25 + index;
  const uint32_t mask = 1u << bit;
  const uint32_t outsel = PINMUX_MIO_OUTSEL_0_REG_OFFSET + 4 * kPads[index];
  const uint32_t attr = PINMUX_MIO_PAD_ATTR_0_REG_OFFSET + 4 * kPads[index];
  const uint32_t route = kTopEarlgreyPinmuxOutselGpio1Gpio0 + bit;
  const uint32_t invert = 1u << PINMUX_MIO_PAD_ATTR_0_INVERT_0_BIT;
  uint32_t saved_out = eg2_dev_read32(gpio, GPIO_DIRECT_OUT_REG_OFFSET);
  uint32_t saved_oe = eg2_dev_read32(gpio, GPIO_DIRECT_OE_REG_OFFSET);
  uint32_t saved_attr = eg2_dev_read32(mux, attr);
  uint32_t idle = eg2_dev_read32(mux, outsel);
  eg2_dev_write32(mux, attr, (saved_attr & ~invert) | (c->arg[2] ? invert : 0));
  eg2_dev_write32(mux, outsel, route);
  scenario_equal(&r, eg2_dev_read32(mux, outsel), route);
  for (unsigned flip = 0; flip < 2; ++flip) {
    uint32_t value = c->arg[1] ^ flip;
    eg2_dev_write32(gpio, GPIO_DIRECT_OUT_REG_OFFSET,
                    (saved_out & ~mask) | (value << bit));
    eg2_dev_write32(gpio, GPIO_DIRECT_OE_REG_OFFSET, saved_oe | mask);
    scenario_check(&r, scenario_bench_sync(c, 16, index, value ^ c->arg[2]),
                   true, kScenarioTimeout);
  }
  eg2_dev_write32(mux, outsel, idle);
  eg2_dev_write32(mux, attr, saved_attr);
  eg2_dev_write32(gpio, GPIO_DIRECT_OE_REG_OFFSET, saved_oe);
  eg2_dev_write32(gpio, GPIO_DIRECT_OUT_REG_OFFSET, saved_out);
  scenario_check(&r, eg2_dev_read32(mux, outsel), idle,
                 kScenarioCleanupFailure);
  scenario_check(&r, eg2_dev_read32(mux, attr), saved_attr,
                 kScenarioCleanupFailure);
  scenario_check(&r, eg2_dev_read32(gpio, GPIO_DIRECT_OE_REG_OFFSET), saved_oe,
                 kScenarioCleanupFailure);
  scenario_check(&r, eg2_dev_read32(gpio, GPIO_DIRECT_OUT_REG_OFFSET),
                 saved_out, kScenarioCleanupFailure);
  return r;
}
