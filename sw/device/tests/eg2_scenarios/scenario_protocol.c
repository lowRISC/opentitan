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

bool scenario_ack_valid(const uint32_t words[kScenarioWords], uint32_t sequence,
                        uint32_t event, uint32_t first, uint32_t second) {
  scenario_command_t ack;
  if (!scenario_decode(words, sequence, &ack) || ack.id != 0xa11 ||
      ack.arg[0] != event || ack.arg[1] != first || ack.arg[2] != second) {
    return false;
  }
  for (size_t i = 3; i < kScenarioArguments; ++i) {
    if (ack.arg[i] != 0) {
      return false;
    }
  }
  return true;
}

// STOP and the two handover commands take no arguments.
static bool arguments_zero(const uint32_t *a) {
  for (size_t i = 0; i < kScenarioArguments; ++i) {
    if (a[i] != 0) {
      return false;
    }
  }
  return true;
}

bool scenario_arguments_valid(const scenario_command_t *command) {
  switch (command->id) {
    case kScenarioHandover:
    case kScenarioHandoverInterrupt:
    case kScenarioStop:
      return arguments_zero(command->arg);
    case kScenarioColdBoot:
      // Cold boot ignores its arguments.
      return true;
    case kScenarioJtag: {
      const uint32_t *a = command->arg;
      return a[0] >= 1 && a[0] <= 8 && a[1] != a[6] && a[2] == 0 && a[3] == 0 &&
             a[4] == 0 && a[5] == 0 && a[7] == 0;
    }
    case kScenarioSysrst:
      for (size_t i = 2; i < kScenarioArguments; ++i) {
        if (command->arg[i] != 0) {
          return false;
        }
      }
      return command->arg[0] < 3 && command->arg[1] <= 1;
    case kScenarioBusError:
    case kScenarioConcurrent:
    case kScenarioConnectivity: {
      const uint32_t *a = command->arg;
      return a[0] < 2 && a[3] != a[2] && a[3] != ~a[2] && a[1] == 0 &&
             a[4] == 0 && a[5] == 0 && a[6] == 0 && a[7] == 0;
    }
    case kScenarioInterrupt: {
      const uint32_t *a = command->arg;
      return a[0] >= 1 && a[0] <= 3 && a[1] >= 1 && a[1] <= 3 && a[2] == 0 &&
             a[3] == 0 && a[4] == 0 && a[5] == 0 && a[6] == 0 && a[7] == 0;
    }
    case kScenarioAlertRoute: {
      const uint32_t *a = command->arg;
      return a[0] < 3 && a[1] == 0 && a[2] == 0 && a[3] == 0 && a[4] == 0 &&
             a[5] == 0 && a[6] == 0 && a[7] == 0;
    }
    case kScenarioSram: {
      const uint32_t *a = command->arg;
      return a[0] < 64 && a[1] > 0 && a[1] <= 64 - a[0] &&
             (a[3] == 0 || a[3] == 2) &&
             ((a[4] == 0 && a[5] == 0) ||
              (a[4] == 1 && (a[5] == 0 || a[5] == 2)) ||
              (a[4] == 2 && a[5] < 4)) &&
             a[6] == 0 && a[7] == 0;
    }
    case kScenarioCapability: {
      const uint32_t *a = command->arg;
      return a[0] < 16 && a[3] == 0 && a[4] <= 2 && a[5] < 8 &&
             a[5] % (4u >> a[4]) == 0 && a[6] == 0 && a[7] == 0;
    }
    case kScenarioMmioCapability: {
      const uint32_t *a = command->arg;
      return a[0] < 2 && a[1] == 0 && a[2] == 0 && a[3] == 0 && a[4] == 0 &&
             a[5] == 0 && a[6] == 0 && a[7] == 0;
    }
    case kScenarioRevoke:
    case kScenarioRevokeTraffic: {
      const uint32_t *a = command->arg;
      return a[0] >= 2 && a[0] <= 16 && a[1] != 0 && a[3] == 0 && a[4] == 0 &&
             a[5] == 0 && a[6] == 0 && a[7] == 0;
    }
    case kScenarioRramOps:
    case kScenarioRramPaths: {
      const uint32_t *a = command->arg;
      return a[0] < 4 && a[1] == 0 && a[2] == 0 && a[4] == 0 && a[5] == 0 &&
             a[6] == 0 && a[7] <= 1;
    }
    case kScenarioRramRepair: {
      const uint32_t *a = command->arg;
      return a[0] < 4 && a[1] < 32 && (a[2] == 1 || a[2] == 2) && a[4] < 64 &&
             a[5] < 64 && a[6] < 2 && a[7] < 2;
    }
    case kScenarioOtpWindow:
    case kScenarioOtpLock: {
      const uint32_t *a = command->arg;
      return a[0] < 14 && a[1] == 0 && a[2] == 0 && a[3] == 0 && a[4] == 0 &&
             a[5] == 0 && a[6] == 0 && a[7] == 0;
    }
    case kScenarioDebugRun: {
      const uint32_t *a = command->arg;
      return a[0] >= 1 && a[0] <= 4 && a[1] == 0 && a[2] == 0 && a[3] == 0 &&
             a[4] == 0 && a[5] == 0 && a[6] == 0 && a[7] == 0;
    }
    case kScenarioClock: {
      const uint32_t *a = command->arg;
      return (a[0] == 1 || a[0] == 2) && a[1] < 8 && a[2] == 0 && a[3] == 0 &&
             a[4] == 0 && a[5] == 0 && a[6] == 0 && a[7] == 0;
    }
    case kScenarioHmac: {
      const uint32_t *a = command->arg;
      return a[0] < 3 && a[1] == 0 && a[2] == 0 && a[3] == 0 && a[4] == 0 &&
             a[5] == 0 && a[6] == 0 && a[7] == 0;
    }
    case kScenarioDataControl: {
      const uint32_t *a = command->arg;
      return a[0] < 32 && a[2] == 0 && a[3] == 0 && a[4] == 0 && a[5] == 0 &&
             a[6] == 0 && a[7] == 0;
    }
    case kScenarioGpio: {
      const uint32_t *a = command->arg;
      return a[0] < 3 && a[1] < 2 && a[2] < 2 && a[3] == 0 && a[4] == 0 &&
             a[5] == 0 && a[6] == 0 && a[7] == 0;
    }
    case kScenarioUart: {
      const uint32_t *a = command->arg;
      return a[0] >= 1 && a[0] <= 3 && a[1] <= 255 && a[2] < 2 && a[3] == 0 &&
             a[4] == 0 && a[5] == 0 && a[6] == 0 && a[7] == 0;
    }
    case kScenarioI2c: {
      const uint32_t *a = command->arg;
      return a[0] < 6 && a[1] == 4 && a[2] >= 8 && a[2] < 120 && a[4] <= 2 &&
             a[5] == 0 && a[6] == 0 && a[7] == 0;
    }
    case kScenarioAdc: {
      const uint32_t *a = command->arg;
      return a[0] < 8 && a[1] >= 32 && a[1] <= 991 && a[2] >= 1 && a[2] <= 31 &&
             a[3] >= 2 && a[3] <= 4 && a[4] <= 2 && a[5] == 0 && a[6] == 0 &&
             a[7] == 0;
    }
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

bool scenario_control_detected(const scenario_result_t *r) {
  return r->status == kScenarioDataMismatch && r->checks == 5 &&
         r->failed_check == 4 && r->injected_check == 4 && r->failures == 1;
}

bool scenario_stop_valid(uint32_t sequence) { return sequence > 1; }
