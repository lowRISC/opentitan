// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_TESTS_EG2_SCENARIOS_SCENARIO_INTERNAL_H_
#define OPENTITAN_SW_DEVICE_TESTS_EG2_SCENARIOS_SCENARIO_INTERNAL_H_

// The check helpers of the scenario handlers.

#include "sw/device/tests/eg2_scenarios/scenario.h"

/**
 * Counts one check, mixes the checked value into the digest and, on the first
 * failure, records the check's number and `failure`.
 *
 * @param[in,out] r The scenario's result.
 * @param actual The value read.
 * @param expected The value it must have.
 * @param failure The status of a mismatch.
 * @return True if the values match.
 */
static inline bool scenario_check(scenario_result_t *r, uint32_t actual,
                                  uint32_t expected,
                                  scenario_status_t failure) {
  ++r->checks;
  r->digest = scenario_hash(r->digest, actual);
  if (actual == expected) {
    return true;
  }
  if (r->status == kScenarioOk) {
    r->failed_check = r->checks;
    r->status = failure;
  }
  return false;
}

/** A check that must match exactly; a mismatch is kScenarioDataMismatch. */
static inline void scenario_equal(scenario_result_t *r, uint32_t actual,
                                  uint32_t expected) {
  scenario_check(r, actual, expected, kScenarioDataMismatch);
}

/** Scenario 1: what this boot left. */
scenario_result_t scenario_cold_boot(const scenario_command_t *command);

/**
 * Scenario 2: saves the command in the retention SRAM and resets the chip.
 *
 * @param command The decoded command; argument 0 is the seed of the pattern the
 * retention SRAM must keep.
 * @return Only if the chip did not reset, with a failing status. The result of
 * a reset comes from scenario_reset_resume on the next boot.
 */
scenario_result_t scenario_warm_reset(const scenario_command_t *command);

/** The reset reason of this boot, as a RESET_INFO value. */
uint32_t scenario_expected_reset_reason(void);

#endif  // OPENTITAN_SW_DEVICE_TESTS_EG2_SCENARIOS_SCENARIO_INTERNAL_H_
