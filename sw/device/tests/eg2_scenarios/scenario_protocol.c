// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/tests/eg2_scenarios/scenario_protocol.h"

#include "sw/device/tests/eg2_scenarios/scenario.h"

uint32_t scenario_crc32(const uint32_t *words, size_t count) {
  uint32_t crc = UINT32_MAX;
  for (size_t i = 0; i < count; ++i) {
    crc ^= words[i];
    // One bit at a time: shift right, and XOR the polynomial in when the bit
    // shifted out was 1.
    for (int bit = 0; bit < 32; ++bit) {
      crc = (crc >> 1) ^ (kScenarioCrcPolynomial & (0u - (crc & 1u)));
    }
  }
  return ~crc;
}

void scenario_encode(const scenario_command_t *command,
                     uint32_t words[kScenarioWords]) {
  words[0] = kScenarioMagic;
  words[1] = kScenarioVersion;
  words[2] = command->sequence;
  words[3] = command->id;
  for (size_t i = 0; i < kScenarioArguments; ++i) {
    words[4 + i] = command->arg[i];
  }
  words[kScenarioWords - 1] = scenario_crc32(words, kScenarioWords - 1);
}

bool scenario_decode(const uint32_t words[kScenarioWords],
                     uint32_t expected_sequence, scenario_command_t *command) {
  if (words[0] != kScenarioMagic || words[1] != kScenarioVersion ||
      words[2] != expected_sequence ||
      words[kScenarioWords - 1] != scenario_crc32(words, kScenarioWords - 1)) {
    return false;
  }
  command->sequence = words[2];
  command->id = words[3];
  for (size_t i = 0; i < kScenarioArguments; ++i) {
    command->arg[i] = words[4 + i];
  }
  return true;
}

uint32_t scenario_hash(uint32_t hash, uint32_t word) {
  return (hash ^ word) * kScenarioHashPrime;
}

// STOP: no arguments.
static bool stop_arguments_valid(const uint32_t *a) {
  for (size_t i = 0; i < kScenarioArguments; ++i) {
    if (a[i] != 0) {
      return false;
    }
  }
  return true;
}

bool scenario_arguments_valid(const scenario_command_t *command) {
  switch (command->id) {
    case kScenarioStop:
      return stop_arguments_valid(command->arg);
    case kScenarioColdBoot:
      // Cold boot ignores its arguments.
      return true;
    case kScenarioWarmReset:
      // Argument 0 is any 32-bit seed; the others are ignored.
      return true;
    default:
      return false;
  }
}

void scenario_finish(scenario_result_t *result) {
  if (result->status == kScenarioOk && result->checks == 0) {
    result->status = kScenarioIncomplete;
    result->failed_check = ++result->checks;
  }
}

bool scenario_stop_valid(uint32_t sequence) { return sequence > 1; }
