// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

scenario_result_t scenario_data_control(const scenario_command_t *c) {
  scenario_result_t r = {.digest = kScenarioHashStart};
  const uint32_t expected = c->arg[1];
  volatile uint32_t word = expected;
  scenario_equal(&r, word, expected);
  bool ack = scenario_bench_sync(c, 17, (uint32_t)(uintptr_t)&word, expected);
  scenario_check(&r, ack, true, kScenarioTimeout);
  uint32_t actual = word;
  scenario_equal(&r, actual, expected ^ (1u << c->arg[0]));
  r.injected_check = 4;
  scenario_equal(&r, actual, expected);
  word = 0;
  scenario_check(&r, word, 0, kScenarioCleanupFailure);
  return r;
}
