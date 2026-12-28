// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_TESTS_EG2_SCENARIOS_SCENARIO_PROTOCOL_H_
#define OPENTITAN_SW_DEVICE_TESTS_EG2_SCENARIOS_SCENARIO_PROTOCOL_H_

// The command format between a test sequence and the scenario firmware. A
// command is 13 little-endian 32-bit words of integers only, never addresses:
//
//   word 0      magic, kScenarioMagic
//   word 1      protocol version, kScenarioVersion
//   word 2      sequence number, one higher for each command
//   word 3      scenario ID
//   words 4-11  eight arguments
//   word 12     CRC-32 of words 0-11 (scenario_crc32)

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

enum {
  kScenarioMagic = 0x53434745,  // "EGCS"
  kScenarioVersion = 1,
  kScenarioArguments = 8,
  kScenarioWords = 13,
};

// The standard CRC-32 polynomial (IEEE 802.3), reflected: the least significant
// bit first.
static const uint32_t kScenarioCrcPolynomial = 0xedb88320u;

typedef struct scenario_command {
  uint32_t sequence;
  uint32_t id;
  uint32_t arg[kScenarioArguments];
} scenario_command_t;

/**
 * Computes the CRC-32 of `count` words, each taken least significant byte
 * first.
 *
 * This is the standard CRC-32 (initial value and final XOR all ones), the value
 * `sw/device/lib/base/crc32` gives for the same bytes.
 *
 * @param words The words.
 * @param count The number of words.
 * @return The CRC-32.
 */
uint32_t scenario_crc32(const uint32_t *words, size_t count);

/**
 * Packs a command into the frame scenario_decode accepts.
 *
 * @param command The command.
 * @param[out] words The 13 words.
 */
void scenario_encode(const scenario_command_t *command,
                     uint32_t words[kScenarioWords]);

/**
 * Unpacks a received command.
 *
 * @param words The 13 received words.
 * @param expected_sequence The sequence number the next command must carry.
 * @param[out] command The command, written only when the frame is valid.
 * @return False unless the magic, version, sequence number and CRC match.
 */
bool scenario_decode(const uint32_t words[kScenarioWords],
                     uint32_t expected_sequence, scenario_command_t *command);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_TESTS_EG2_SCENARIOS_SCENARIO_PROTOCOL_H_
