// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_TESTS_EG2_SCENARIOS_SCENARIO_H_
#define OPENTITAN_SW_DEVICE_TESTS_EG2_SCENARIOS_SCENARIO_H_

// The scenario firmware's shared declarations: the result of a scenario, the
// digest of its checked values and the session rules.

#include <stdbool.h>
#include <stdint.h>

#include "sw/device/tests/eg2_scenarios/scenario_ids.h"
#include "sw/device/tests/eg2_scenarios/scenario_protocol.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

enum {
  // The most commands in one session, STOP excluded.
  kScenarioMaxCommands = 64,
};

// The digest (scenario_hash): FNV-1a's 32-bit offset basis and prime, applied a
// whole word per step.
static const uint32_t kScenarioHashStart = 2166136261u;
static const uint32_t kScenarioHashPrime = 16777619u;

typedef enum scenario_status {
  kScenarioOk = 0,
  kScenarioBadArgument = 1,
  kScenarioDataMismatch = 2,
  kScenarioTimeout = 3,
  kScenarioCleanupFailure = 4,
  kScenarioBadFrame = 5,
  kScenarioUnsupported = 6,
  kScenarioIncomplete = 7,
} scenario_status_t;

// A scenario's result, reported in its SC_DONE line.
typedef struct scenario_result {
  scenario_status_t status;
  // The number of checks made.
  uint32_t checks;
  // The digest of every checked value, in order.
  uint32_t digest;
  // The number of the first failed check; 0 if none failed.
  uint32_t failed_check;
  // Count later failures too, including a failed cleanup.
  uint32_t failures;
  // The number of the check a must-fail run broke on purpose; 0 if none.
  uint32_t injected_check;
  // Optional value read from the hardware and checked by the handler.
  bool has_observation;
  uint32_t observation;
} scenario_result_t;

/**
 * Mixes one word into a digest: XOR, then multiply by kScenarioHashPrime.
 *
 * @param hash The digest so far; kScenarioHashStart before the first word.
 * @param word The word.
 * @return The new digest.
 */
uint32_t scenario_hash(uint32_t hash, uint32_t word);

/**
 * Checks a command's arguments against its scenario's rules.
 *
 * @param command The decoded command.
 * @return False for an unknown scenario or an argument out of range.
 */
bool scenario_arguments_valid(const scenario_command_t *command);

/**
 * Checks a finished scenario before its reply: a passing scenario must have
 * made at least one check, else it is incomplete.
 *
 * @param[in,out] result The scenario's result.
 */
void scenario_finish(scenario_result_t *result);

/** Only the intended data mismatch, followed by successful cleanup. */
bool scenario_control_detected(const scenario_result_t *result);

/**
 * Whether STOP may end the session: only after at least one other command.
 *
 * @param sequence STOP's sequence number.
 * @return True if the session may end.
 */
bool scenario_stop_valid(uint32_t sequence);

/**
 * Runs a command's scenario.
 *
 * @param command The decoded command, its arguments already checked.
 * @return The scenario's result; kScenarioUnsupported for a scenario this image
 * does not have.
 */
scenario_result_t scenario_run(const scenario_command_t *command);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_TESTS_EG2_SCENARIOS_SCENARIO_H_
