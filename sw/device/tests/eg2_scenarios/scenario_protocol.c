// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/tests/eg2_scenarios/scenario_protocol.h"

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
