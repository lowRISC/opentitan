// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/tests/eg2_scenarios/scenario_protocol.h"

#include <array>
#include <cstdint>

#include "gtest/gtest.h"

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

}  // namespace
}  // namespace scenario_protocol_unittest
