// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

// The debugger reads the request through SBA, checks the debug registers
// and replaces the request with its completion token while the CPU runs.
scenario_result_t scenario_jtag(const scenario_command_t *command) {
  scenario_result_t r = {.digest = kScenarioHashStart};
  volatile uint32_t mailbox = 0x51a70001;
  scenario_send_event(command, 5, (uint32_t)(uintptr_t)&mailbox,
                      command->arg[0]);
  uint32_t remaining = 5000000;
  while (mailbox == 0x51a70001 && remaining != 0) {
    --remaining;
  }
  scenario_check(&r, remaining != 0, true, kScenarioTimeout);
  scenario_equal(&r, mailbox, 0x600d0002);
  mailbox = 0;
  scenario_check(&r, mailbox, 0, kScenarioCleanupFailure);
  return r;
}
