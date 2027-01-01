// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/tests/eg2_scenarios/scenario_protocol.h"

#include <array>
#include <cstdint>

#include "gtest/gtest.h"
#include "sw/device/tests/eg2_scenarios/scenario.h"

namespace scenario_protocol_unittest {
namespace {

using Frame = std::array<uint32_t, kScenarioWords>;

// A valid command: sequence 1, scenario 13, arguments 0 to 7 as 100 to 107.
Frame ValidFrame() {
  Frame frame = {kScenarioMagic, kScenarioVersion, 1, 13};
  for (size_t i = 0; i < kScenarioArguments; ++i) {
    frame[4 + i] = 100 + i;
  }
  frame[kScenarioWords - 1] = scenario_crc32(frame.data(), kScenarioWords - 1);
  return frame;
}

bool Decodes(const Frame &frame) {
  scenario_command_t command;
  return scenario_decode(frame.data(), 1, &command);
}

void FlipBit(Frame &frame, size_t bit) { frame[bit / 32] ^= 1u << (bit % 32); }

TEST(ScenarioCrc32, StandardCheckValue) {
  // The bytes "12345678", least significant byte first, as
  // zlib.crc32(b"12345678").
  const uint32_t words[] = {0x34333231, 0x38373635};
  EXPECT_EQ(scenario_crc32(words, 2), 0x9ae0daafu);
}

TEST(ScenarioDecode, ValidFrame) {
  Frame frame = ValidFrame();
  scenario_command_t command;
  ASSERT_TRUE(scenario_decode(frame.data(), 1, &command));
  EXPECT_EQ(command.sequence, 1u);
  EXPECT_EQ(command.id, 13u);
  for (size_t i = 0; i < kScenarioArguments; ++i) {
    EXPECT_EQ(command.arg[i], 100 + i);
  }
}

TEST(ScenarioDecode, WrongSequence) {
  Frame frame = ValidFrame();
  scenario_command_t command;
  EXPECT_FALSE(scenario_decode(frame.data(), 2, &command));
}

TEST(ScenarioDecode, WrongMagicOrVersionWithValidCrc) {
  for (size_t word : {0, 1}) {
    Frame frame = ValidFrame();
    frame[word] ^= 1;
    frame[kScenarioWords - 1] =
        scenario_crc32(frame.data(), kScenarioWords - 1);
    EXPECT_FALSE(Decodes(frame)) << "word " << word;
  }
}

TEST(ScenarioDecode, EverySingleBitError) {
  for (size_t bit = 0; bit < 32 * kScenarioWords; ++bit) {
    Frame frame = ValidFrame();
    FlipBit(frame, bit);
    EXPECT_FALSE(Decodes(frame)) << "bit " << bit;
  }
}

TEST(ScenarioDecode, EveryDoubleBitError) {
  for (size_t first = 0; first < 32 * kScenarioWords; ++first) {
    for (size_t second = first + 1; second < 32 * kScenarioWords; ++second) {
      Frame frame = ValidFrame();
      FlipBit(frame, first);
      FlipBit(frame, second);
      EXPECT_FALSE(Decodes(frame)) << "bits " << first << " and " << second;
    }
  }
}

TEST(ScenarioDecode, EveryBurstUpTo32Bits) {
  // A burst flips its first and last bit and any bits between; every pattern of
  // the inner bits is too many, so each position takes the all-ones and an
  // alternating pattern.
  for (uint32_t inner : {0xffffffffu, 0x55555555u}) {
    for (size_t start = 0; start < 32 * kScenarioWords; ++start) {
      for (size_t length = 2;
           length <= 32 && start + length <= 32 * kScenarioWords; ++length) {
        Frame frame = ValidFrame();
        for (size_t k = 0; k < length; ++k) {
          if (k == 0 || k == length - 1 || ((inner >> k) & 1)) {
            FlipBit(frame, start + k);
          }
        }
        EXPECT_FALSE(Decodes(frame))
            << "burst at " << start << " length " << length;
      }
    }
  }
}

scenario_command_t Command(uint32_t id) {
  scenario_command_t command = {};
  command.sequence = 1;
  command.id = id;
  return command;
}

TEST(ScenarioArguments, StopTakesNoArguments) {
  scenario_command_t command = Command(kScenarioStop);
  EXPECT_TRUE(scenario_arguments_valid(&command));
  for (size_t i = 0; i < kScenarioArguments; ++i) {
    command = Command(kScenarioStop);
    command.arg[i] = 1;
    EXPECT_FALSE(scenario_arguments_valid(&command)) << "argument " << i;
  }
}

TEST(ScenarioArguments, ColdBootIgnoresItsArguments) {
  scenario_command_t command = Command(kScenarioColdBoot);
  EXPECT_TRUE(scenario_arguments_valid(&command));
  for (size_t i = 0; i < kScenarioArguments; ++i) {
    command.arg[i] = 0xffffffffu;
  }
  EXPECT_TRUE(scenario_arguments_valid(&command));
}

TEST(ScenarioArguments, JtagRoundsAndPatterns) {
  scenario_command_t command = Command(kScenarioJtag);
  command.arg[6] = 1;
  for (uint32_t count : {0u, 1u, 8u, 9u, UINT32_MAX}) {
    command.arg[0] = count;
    EXPECT_EQ(scenario_arguments_valid(&command), count == 1 || count == 8);
  }
  command.arg[0] = 1;
  command.arg[1] = 1;
  EXPECT_FALSE(scenario_arguments_valid(&command));
  command.arg[1] = 0;
  for (size_t i : {2, 3, 4, 5, 7}) {
    command.arg[i] = 1;
    EXPECT_FALSE(scenario_arguments_valid(&command));
    command.arg[i] = 0;
  }
}

TEST(ScenarioArguments, KeyAndLevel) {
  scenario_command_t command = Command(kScenarioSysrst);
  for (uint32_t key = 0; key <= 3; ++key) {
    for (uint32_t level = 0; level <= 2; ++level) {
      command.arg[0] = key;
      command.arg[1] = level;
      EXPECT_EQ(scenario_arguments_valid(&command), key < 3 && level < 2);
    }
  }
  command = Command(kScenarioSysrst);
  command.arg[7] = 1;
  EXPECT_FALSE(scenario_arguments_valid(&command));
}

TEST(ScenarioDecode, EventAcknowledgment) {
  Frame ack = {kScenarioMagic, kScenarioVersion, 7, 0xa11, 12, 1, 2};
  ack.back() = scenario_crc32(ack.data(), ack.size() - 1);
  EXPECT_TRUE(scenario_ack_valid(ack.data(), 7, 12, 1, 2));
  for (size_t i = 0; i < ack.size(); ++i) {
    Frame bad = ack;
    bad[i] ^= 1;
    if (i != ack.size() - 1) {
      bad.back() = scenario_crc32(bad.data(), bad.size() - 1);
    }
    EXPECT_FALSE(scenario_ack_valid(bad.data(), 7, 12, 1, 2)) << i;
  }
}

TEST(ScenarioArguments, HandoverTakesNoArguments) {
  for (uint32_t id : {kScenarioHandover, kScenarioHandoverInterrupt}) {
    scenario_command_t command = Command(id);
    EXPECT_TRUE(scenario_arguments_valid(&command));
    for (auto &arg : command.arg) {
      arg = 1;
      EXPECT_FALSE(scenario_arguments_valid(&command));
      arg = 0;
    }
  }
}

TEST(ScenarioArguments, FabricNeedsDistinctPatterns) {
  for (uint32_t id :
       {kScenarioConnectivity, kScenarioBusError, kScenarioConcurrent}) {
    scenario_command_t command = Command(id);
    EXPECT_FALSE(scenario_arguments_valid(&command));
    command.arg[3] = UINT32_MAX;
    EXPECT_FALSE(scenario_arguments_valid(&command));
    command.arg[3] = 3;
    EXPECT_TRUE(scenario_arguments_valid(&command));
    command.arg[0] = 2;
    EXPECT_FALSE(scenario_arguments_valid(&command));
  }
}

TEST(ScenarioArguments, InterruptAndAlertSources) {
  scenario_command_t irq = Command(kScenarioInterrupt);
  scenario_command_t alert = Command(kScenarioAlertRoute);
  for (uint32_t i = 0; i < 5; ++i) {
    irq.arg[0] = i;
    alert.arg[0] = i;
    EXPECT_EQ(scenario_arguments_valid(&alert), i < 3);
    for (uint32_t priority = 0; priority < 5; ++priority) {
      irq.arg[1] = priority;
      EXPECT_EQ(scenario_arguments_valid(&irq),
                i > 0 && i < 4 && priority > 0 && priority < 4);
    }
  }
}

TEST(ScenarioArguments, SramBoundsAndAlignment) {
  scenario_command_t command = Command(kScenarioSram);
  command.arg[0] = 63;
  command.arg[1] = 1;
  for (uint32_t width = 0; width <= 3; ++width) {
    for (uint32_t lane = 0; lane <= 4; ++lane) {
      command.arg[4] = width;
      command.arg[5] = lane;
      EXPECT_EQ(scenario_arguments_valid(&command),
                width < 3 && lane < 4 && lane % (4u >> width) == 0);
    }
  }
  command.arg[4] = 0;
  command.arg[5] = 0;
  for (uint32_t count : {0u, 2u, UINT32_MAX}) {
    command.arg[1] = count;
    EXPECT_FALSE(scenario_arguments_valid(&command));
  }
  command.arg[0] = 0;
  command.arg[1] = 64;
  command.arg[3] = 2;
  EXPECT_TRUE(scenario_arguments_valid(&command));
}

TEST(ScenarioArguments, CapabilitySlotAlignment) {
  scenario_command_t command = Command(kScenarioCapability);
  for (uint32_t width = 0; width < 4; ++width) {
    for (uint32_t lane = 0; lane <= 8; ++lane) {
      command.arg[4] = width;
      command.arg[5] = lane;
      EXPECT_EQ(scenario_arguments_valid(&command),
                width < 3 && lane < 8 && lane % (4u >> width) == 0);
    }
  }
  command = Command(kScenarioMmioCapability);
  command.arg[0] = 1;
  EXPECT_TRUE(scenario_arguments_valid(&command));
  command.arg[0] = 2;
  EXPECT_FALSE(scenario_arguments_valid(&command));
}

TEST(ScenarioArguments, RevocationNeedsAControlSlot) {
  for (uint32_t id : {kScenarioRevoke, kScenarioRevokeTraffic}) {
    scenario_command_t command = Command(id);
    command.arg[1] = 1;
    for (uint32_t count : {1u, 2u, 16u, 17u}) {
      command.arg[0] = count;
      EXPECT_EQ(scenario_arguments_valid(&command), count == 2 || count == 16);
    }
    command.arg[0] = 2;
    command.arg[1] = 0;
    EXPECT_FALSE(scenario_arguments_valid(&command));
  }
}

TEST(ScenarioArguments, RramOwnedPages) {
  for (uint32_t id : {kScenarioRramOps, kScenarioRramPaths}) {
    scenario_command_t command = Command(id);
    for (uint32_t page : {0u, 3u, 4u, UINT32_MAX}) {
      command.arg[0] = page;
      EXPECT_EQ(scenario_arguments_valid(&command), page < 4);
    }
    command.arg[0] = 0;
    command.arg[7] = 2;
    EXPECT_FALSE(scenario_arguments_valid(&command));
  }
}

TEST(ScenarioArguments, RepairBounds) {
  scenario_command_t c = Command(kScenarioRramRepair);
  EXPECT_FALSE(scenario_arguments_valid(&c));
  c.arg[2] = 2;
  for (unsigned i : {0, 1, 2, 4, 5, 6, 7}) {
    const unsigned limit[] = {4, 32, 3, 0, 64, 64, 2, 2};
    c.arg[i] = limit[i] - 1;
    EXPECT_TRUE(scenario_arguments_valid(&c));
    c.arg[i]++;
    EXPECT_FALSE(scenario_arguments_valid(&c));
    c.arg[i]--;
  }
}

TEST(ScenarioArguments, OtpScratchBounds) {
  for (uint32_t id : {kScenarioOtpWindow, kScenarioOtpLock}) {
    scenario_command_t command = Command(id);
    for (uint32_t word : {0u, 13u, 14u, UINT32_MAX}) {
      command.arg[0] = word;
      EXPECT_EQ(scenario_arguments_valid(&command), word < 14);
    }
    command.arg[0] = 0;
    command.arg[3] = 4;
    EXPECT_FALSE(scenario_arguments_valid(&command));
  }
}

TEST(ScenarioArguments, DebugStepCount) {
  scenario_command_t command = Command(kScenarioDebugRun);
  for (uint32_t count : {0u, 1u, 4u, 5u, UINT32_MAX}) {
    command.arg[0] = count;
    EXPECT_EQ(scenario_arguments_valid(&command), count >= 1 && count <= 4);
  }
}

TEST(ScenarioArguments, ClockHintAndPattern) {
  scenario_command_t command = Command(kScenarioClock);
  for (uint32_t hint : {0u, 1u, 2u, 3u, UINT32_MAX}) {
    command.arg[0] = hint;
    command.arg[1] = 7;
    EXPECT_EQ(scenario_arguments_valid(&command), hint == 1 || hint == 2);
    command.arg[1] = 8;
    EXPECT_FALSE(scenario_arguments_valid(&command));
  }
}

TEST(ScenarioArguments, HashVectorBounds) {
  scenario_command_t command = Command(kScenarioHmac);
  for (uint32_t vector : {0u, 1u, 2u, 3u, UINT32_MAX}) {
    command.arg[0] = vector;
    EXPECT_EQ(scenario_arguments_valid(&command), vector < 3);
  }
}

TEST(ScenarioArguments, ControlBit) {
  scenario_command_t command = Command(kScenarioDataControl);
  for (uint32_t bit : {0u, 31u, 32u, UINT32_MAX}) {
    command.arg[0] = bit;
    EXPECT_EQ(scenario_arguments_valid(&command), bit < 32);
  }
}

TEST(ScenarioControl, RejectWrongMissingOrMultipleFailures) {
  scenario_result_t result = {};
  result.status = kScenarioDataMismatch;
  result.checks = 5;
  result.failed_check = result.injected_check = 4;
  result.failures = 1;
  EXPECT_TRUE(scenario_control_detected(&result));
  for (auto field :
       {&scenario_result_t::checks, &scenario_result_t::failed_check,
        &scenario_result_t::injected_check, &scenario_result_t::failures}) {
    auto other = result;
    other.*field = 0;
    EXPECT_FALSE(scenario_control_detected(&other));
    other.*field = 2;
    EXPECT_FALSE(scenario_control_detected(&other));
  }
  for (auto status : {kScenarioOk, kScenarioTimeout, kScenarioCleanupFailure}) {
    result.status = status;
    EXPECT_FALSE(scenario_control_detected(&result));
  }
}

TEST(ScenarioArguments, SerialBounds) {
  scenario_command_t gpio = Command(kScenarioGpio);
  scenario_command_t uart = Command(kScenarioUart);
  for (uint32_t index : {0u, 1u, 2u, 3u, 4u, UINT32_MAX}) {
    gpio.arg[0] = uart.arg[0] = index;
    EXPECT_EQ(scenario_arguments_valid(&gpio), index < 3);
    EXPECT_EQ(scenario_arguments_valid(&uart), index >= 1 && index <= 3);
  }
  uart.arg[0] = 1;
  uart.arg[1] = 256;
  EXPECT_FALSE(scenario_arguments_valid(&uart));
}

TEST(ScenarioArguments, I2cAddressAndPair) {
  scenario_command_t c = Command(kScenarioI2c);
  c.arg[1] = 4;
  for (uint32_t address : {7u, 8u, 119u, 120u}) {
    c.arg[2] = address;
    EXPECT_EQ(scenario_arguments_valid(&c), address >= 8 && address < 120);
  }
  c.arg[2] = 42;
  c.arg[0] = 6;
  EXPECT_FALSE(scenario_arguments_valid(&c));
}

TEST(ScenarioArguments, AdcWindowBounds) {
  scenario_command_t c = Command(kScenarioAdc);
  c.arg[2] = 31;
  c.arg[3] = 2;
  for (uint32_t sample : {31u, 32u, 991u, 992u}) {
    c.arg[1] = sample;
    EXPECT_EQ(scenario_arguments_valid(&c), sample >= 32 && sample <= 991);
  }
}

TEST(ScenarioArguments, UnknownScenarioRefused) {
  for (uint32_t id : {2u, 64u, 0xffffffffu}) {
    scenario_command_t command = Command(id);
    EXPECT_FALSE(scenario_arguments_valid(&command)) << "scenario " << id;
  }
}

TEST(ScenarioSession, StopOnlyAfterAnotherCommand) {
  EXPECT_FALSE(scenario_stop_valid(1));
  EXPECT_TRUE(scenario_stop_valid(2));
}

TEST(ScenarioSession, PassWithoutChecksIsIncomplete) {
  scenario_result_t result = {};
  result.status = kScenarioOk;
  scenario_finish(&result);
  EXPECT_EQ(result.status, kScenarioIncomplete);
  EXPECT_EQ(result.checks, 1u);
  EXPECT_EQ(result.failed_check, 1u);

  result = {};
  result.status = kScenarioOk;
  result.checks = 5;
  scenario_finish(&result);
  EXPECT_EQ(result.status, kScenarioOk);
  EXPECT_EQ(result.failed_check, 0u);

  // A failure keeps its own status and failed check.
  result = {};
  result.status = kScenarioDataMismatch;
  scenario_finish(&result);
  EXPECT_EQ(result.status, kScenarioDataMismatch);
}

TEST(ScenarioHash, Fnv1aWordSteps) {
  // FNV-1a's offset basis and prime, one whole word per step.
  EXPECT_EQ(scenario_hash(kScenarioHashStart, 0), 0x050c5d1fu);
  EXPECT_EQ(scenario_hash(scenario_hash(kScenarioHashStart, 1), 2),
            ((((kScenarioHashStart ^ 1u) * kScenarioHashPrime) ^ 2u) *
             kScenarioHashPrime));
}

}  // namespace
}  // namespace scenario_protocol_unittest
