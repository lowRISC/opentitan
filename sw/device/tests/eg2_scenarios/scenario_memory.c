// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/drivers/retention_sram.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

// The first 256 bytes of the owner area belong to the scenario session.
// Keep this separate from the handover marker at retention offset 0xd00.
static volatile uint32_t scratch[64];

static uint32_t pattern(uint32_t seed, uint32_t index) {
  return seed ^ (0x9e3779b9u * index);
}

scenario_result_t scenario_sram(const scenario_command_t *c) {
  scenario_result_t r = {.digest = kScenarioHashStart};
  volatile uint32_t *words =
      c->arg[3] == 2 ? retention_sram_get()->owner.reserved : scratch;
  const uint32_t begin = c->arg[0];
  const uint32_t end = begin + c->arg[1];
  const uint32_t seed = c->arg[2];
  const uint32_t width = c->arg[4];
  const uint32_t lane = c->arg[5];
  const uint32_t mask = width == 0   ? UINT32_MAX
                        : width == 1 ? 0xffffu << (8 * lane)
                                     : 0xffu << (8 * lane);

  // Complement every byte so a missing write cannot match the old data.
  for (uint32_t i = 0; i < 64; ++i) {
    words[i] = ~pattern(seed, i);
  }
  for (uint32_t i = begin; i < end; ++i) {
    uint32_t data = pattern(seed, i);
    if (width == 0) {
      words[i] = data;
    } else if (width == 1) {
      ((volatile uint16_t *)&words[i])[lane / 2] =
          (uint16_t)(data >> (8 * lane));
    } else {
      ((volatile uint8_t *)&words[i])[lane] = (uint8_t)(data >> (8 * lane));
    }
  }
  for (uint32_t i = 0; i < 64; ++i) {
    uint32_t data = pattern(seed, i);
    uint32_t changed = i >= begin && i < end ? mask : 0;
    scenario_equal(&r, words[i], ~data ^ changed);
  }
  for (uint32_t i = 0; i < 64; ++i) {
    words[i] = 0;
    scenario_check(&r, words[i], 0, kScenarioCleanupFailure);
  }
  return r;
}
