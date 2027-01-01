// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/gpio_regs.h"

#ifdef __CHERIOT__
// Return the trap cause and record the subcause. A successful load returns
// zero. Only the single load in this routine runs under the temporary vector.
uint32_t scenario_load_word(volatile uint32_t *address, uint32_t *detail,
                            uint32_t *value);

static void check_window(scenario_result_t *r, uint32_t instance) {
  dt_instance_id_t dev = instance ? kDtInstanceIdGpio1 : kDtInstanceIdGpio0;
  volatile uint32_t *reg = eg2_dev(dev) + GPIO_DIRECT_OUT_REG_OFFSET / 4;
  volatile uint32_t *word = __builtin_cheri_bounds_set_exact(reg, 4);
  uint32_t saved = eg2_dev_read32(dev, GPIO_DIRECT_OUT_REG_OFFSET);
  uint32_t enable = eg2_dev_read32(dev, GPIO_DIRECT_OE_REG_OFFSET);
  uint32_t expected = instance ? 0x55aa55aa : 0xaa55aa55;
  eg2_dev_write32(dev, GPIO_DIRECT_OE_REG_OFFSET, 0);
  eg2_dev_write32(dev, GPIO_DIRECT_OUT_REG_OFFSET, expected);
  uint32_t detail, value;
  scenario_equal(r, __builtin_cheri_tag_get(word), 1);
  scenario_equal(r, __builtin_cheri_length_get(word), 4);
  scenario_equal(r, scenario_load_word(word, &detail, &value), 0);
  scenario_equal(r, value, expected);
  // One-past is a legal address to form. The load must raise the CHERIoT
  // exception with the upper-bound subcause.
  scenario_equal(r, scenario_load_word(word + 1, &detail, &value), 0x1c);
  scenario_equal(r, detail & 0x1f, 1);
  scenario_equal(r, scenario_load_word(word, &detail, &value), 0);
  scenario_equal(r, value, expected);
  eg2_dev_write32(dev, GPIO_DIRECT_OUT_REG_OFFSET, saved);
  eg2_dev_write32(dev, GPIO_DIRECT_OE_REG_OFFSET, enable);
  scenario_check(r,
                 eg2_dev_read32(dev, GPIO_DIRECT_OUT_REG_OFFSET) == saved &&
                     eg2_dev_read32(dev, GPIO_DIRECT_OE_REG_OFFSET) == enable,
                 true, kScenarioCleanupFailure);
}
#endif

scenario_result_t scenario_capability(const scenario_command_t *c) {
#ifndef __CHERIOT__
  (void)c;
  return (scenario_result_t){.status = kScenarioUnsupported};
#else
  scenario_result_t r = {.digest = kScenarioHashStart};
  if (c->id == kScenarioMmioCapability) {
    check_window(&r, c->arg[0]);
    return r;
  }
  typedef union {
    uint32_t *cap;
    uint32_t words[2];
    uint16_t halves[4];
    uint8_t bytes[8];
  } slot_t;
  volatile slot_t slot;
  uint32_t data[16] = {0};
  uint32_t *cap = __builtin_cheri_bounds_set_exact(data, sizeof(data));
  cap += c->arg[0];
  *cap = c->arg[1];
  slot.cap = cap;
  uint32_t *loaded = slot.cap;
  scenario_equal(&r, __builtin_cheri_tag_get(loaded), 1);
  scenario_equal(&r, __builtin_cheri_address_get(loaded),
                 __builtin_cheri_address_get(cap));
  scenario_equal(&r, __builtin_cheri_length_get(loaded), sizeof(data));
  if (r.status == kScenarioOk)
    scenario_equal(&r, *loaded, c->arg[1]);
  if (c->arg[4] == 0) {
    slot.words[c->arg[5] / 4] = c->arg[2];
  } else if (c->arg[4] == 1) {
    slot.halves[c->arg[5] / 2] = (uint16_t)c->arg[2];
  } else {
    slot.bytes[c->arg[5]] = (uint8_t)c->arg[2];
  }
  scenario_equal(&r, __builtin_cheri_tag_get(slot.cap), 0);
  slot.cap = cap;
  scenario_equal(&r, __builtin_cheri_tag_get(slot.cap), 1);
  slot.words[0] = 0;
  slot.words[1] = 0;
  scenario_check(&r, __builtin_cheri_tag_get(slot.cap), 0,
                 kScenarioCleanupFailure);
  scenario_check(&r, slot.words[0] | slot.words[1], 0, kScenarioCleanupFailure);
  return r;
#endif
}
