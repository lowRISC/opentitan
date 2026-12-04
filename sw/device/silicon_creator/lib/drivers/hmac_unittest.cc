// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/drivers/hmac.h"

#include <array>
#include <limits>

#include "gtest/gtest.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/base/mock_abs_mmio.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/hmac_regs.h"  // Generated.
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

namespace hmac_unittest {
namespace {
using ::testing::ElementsAreArray;

class HmacTest : public rom_test::RomTest {
 protected:
  void ExpectInit() {
    EXPECT_ABS_WRITE32(base_ + HMAC_CFG_REG_OFFSET, 0u);
    EXPECT_ABS_WRITE32(base_ + HMAC_INTR_ENABLE_REG_OFFSET, 0u);
    EXPECT_ABS_WRITE32(base_ + HMAC_INTR_STATE_REG_OFFSET,
                       std::numeric_limits<uint32_t>::max());

    uint32_t key_len_none = HMAC_CFG_KEY_LENGTH_VALUE_KEY_NONE;
    uint32_t digest_256 = HMAC_CFG_DIGEST_SIZE_VALUE_SHA2_256;

    EXPECT_ABS_WRITE32(base_ + HMAC_CFG_REG_OFFSET,
                       {
                           {HMAC_CFG_DIGEST_SWAP_BIT, false},
                           {HMAC_CFG_ENDIAN_SWAP_BIT, false},
                           {HMAC_CFG_SHA_EN_BIT, true},
                           {HMAC_CFG_HMAC_EN_BIT, false},
                           {HMAC_CFG_DIGEST_SIZE_OFFSET, digest_256},
                           {HMAC_CFG_KEY_LENGTH_OFFSET, key_len_none},
                       });
    EXPECT_ABS_WRITE32(base_ + HMAC_CMD_REG_OFFSET,
                       {{HMAC_CMD_HASH_START_BIT, true}});
  }

  void ExpectDigest(const std::array<uint32_t, 8> &digest) {
    // Request digest.
    EXPECT_ABS_WRITE32(base_ + HMAC_CMD_REG_OFFSET,
                       {{HMAC_CMD_HASH_PROCESS_BIT, true}});

    // Poll a couple of times before returning the result
    EXPECT_ABS_READ32(base_ + HMAC_INTR_STATE_REG_OFFSET,
                      {
                          {HMAC_INTR_STATE_HMAC_DONE_BIT, false},
                      });
    EXPECT_ABS_READ32(base_ + HMAC_INTR_STATE_REG_OFFSET,
                      {
                          {HMAC_INTR_STATE_HMAC_DONE_BIT, true},
                      });
    EXPECT_ABS_WRITE32(base_ + HMAC_INTR_STATE_REG_OFFSET,
                       {
                           {HMAC_INTR_STATE_HMAC_DONE_BIT, true},
                       });
    // The `final` function checks the DIGEST_SWAP bit to know
    // the endianness of the result.  We're testing little-endian
    // in the unit test.
    EXPECT_ABS_READ32(base_ + HMAC_CFG_REG_OFFSET, 0u);

    // Set expectations explicitly to ensure that the registers
    // are contiguous.
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_7_REG_OFFSET, digest[0]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_6_REG_OFFSET, digest[1]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_5_REG_OFFSET, digest[2]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_4_REG_OFFSET, digest[3]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_3_REG_OFFSET, digest[4]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_2_REG_OFFSET, digest[5]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_1_REG_OFFSET, digest[6]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_0_REG_OFFSET, digest[7]);
  }

  uint32_t base_ = TOP_EARLGREY_HMAC_BASE_ADDR;
  rom_test::MockAbsMmio mmio_;
};

class Sha256InitTest : public HmacTest {};

TEST_F(Sha256InitTest, Initialize) {
  ExpectInit();

  hmac_sha256_init();
}

class Sha256UpdateTest : public HmacTest {};

TEST_F(Sha256UpdateTest, SendData) {
  constexpr std::array<uint8_t, 16> kData = {
      0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
      0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
  };

  // Trigger 8bit aligned writes.
  EXPECT_ABS_WRITE8(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x01);
  EXPECT_ABS_WRITE8(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x02);
  hmac_sha256_update(&kData[1], 2);

  // Trigger a single 32bit aligned write.
  EXPECT_ABS_WRITE32(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x03020100);
  hmac_sha256_update(&kData[0], 4);

  // Trigger 8bit/32bit/8bit sequence.
  EXPECT_ABS_WRITE8(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x02);
  EXPECT_ABS_WRITE8(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x03);
  EXPECT_ABS_WRITE32(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x07060504);
  EXPECT_ABS_WRITE8(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x08);
  EXPECT_ABS_WRITE8(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x09);
  hmac_sha256_update(&kData[2], 8);
}

class Sha256FinalTest : public HmacTest {};

TEST_F(Sha256FinalTest, GetDigest) {
  constexpr std::array<uint32_t, 8> kExpectedDigest = {
      0x00000000, 0x11111111, 0x22222222, 0x33333333,
      0x44444444, 0x55555555, 0x66666666, 0x77777777,
  };
  ExpectDigest(kExpectedDigest);

  hmac_sha256_process();
  hmac_digest_t got_digest;
  hmac_sha256_final(&got_digest);
  EXPECT_THAT(got_digest.digest, ElementsAreArray(kExpectedDigest));
}

class Sha256Test : public HmacTest {};

TEST_F(Sha256Test, Sha256) {
  constexpr std::array<uint32_t, 2> kData = {
      0x0a0b0c0d,
      0x01020304,
  };
  constexpr std::array<uint32_t, 8> kExpectedDigest = {
      0x00000000, 0x11111111, 0x22222222, 0x33333333,
      0x44444444, 0x55555555, 0x66666666, 0x77777777,
  };
  ExpectInit();
  EXPECT_ABS_WRITE32(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x0a0b0c0d);
  EXPECT_ABS_WRITE32(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x01020304);
  ExpectDigest(kExpectedDigest);

  hmac_digest_t act_digest;
  hmac_sha256(&kData, sizeof(kData), &act_digest);
  EXPECT_THAT(act_digest.digest, ElementsAreArray(kExpectedDigest));
}

class Sha384Test : public HmacTest {
 protected:
  void ExpectSha384Init() {
    EXPECT_ABS_WRITE32(base_ + HMAC_CFG_REG_OFFSET, 0u);
    EXPECT_ABS_WRITE32(base_ + HMAC_INTR_ENABLE_REG_OFFSET, 0u);
    EXPECT_ABS_WRITE32(base_ + HMAC_INTR_STATE_REG_OFFSET,
                       std::numeric_limits<uint32_t>::max());

    uint32_t key_len_none = HMAC_CFG_KEY_LENGTH_VALUE_KEY_NONE;
    uint32_t digest_384 = HMAC_CFG_DIGEST_SIZE_VALUE_SHA2_384;

    EXPECT_ABS_WRITE32(base_ + HMAC_CFG_REG_OFFSET,
                       {
                           {HMAC_CFG_DIGEST_SWAP_BIT, true},
                           {HMAC_CFG_ENDIAN_SWAP_BIT, false},
                           {HMAC_CFG_SHA_EN_BIT, true},
                           {HMAC_CFG_HMAC_EN_BIT, false},
                           {HMAC_CFG_DIGEST_SIZE_OFFSET, digest_384},
                           {HMAC_CFG_KEY_LENGTH_OFFSET, key_len_none},
                       });
    EXPECT_ABS_WRITE32(base_ + HMAC_CMD_REG_OFFSET,
                       {{HMAC_CMD_HASH_START_BIT, true}});
  }

  void ExpectSha384Digest(const std::array<uint32_t, 12> &digest) {
    EXPECT_ABS_WRITE32(base_ + HMAC_CMD_REG_OFFSET,
                       {{HMAC_CMD_HASH_PROCESS_BIT, true}});

    EXPECT_ABS_READ32(base_ + HMAC_INTR_STATE_REG_OFFSET,
                      {
                          {HMAC_INTR_STATE_HMAC_DONE_BIT, false},
                      });
    EXPECT_ABS_READ32(base_ + HMAC_INTR_STATE_REG_OFFSET,
                      {
                          {HMAC_INTR_STATE_HMAC_DONE_BIT, true},
                      });
    EXPECT_ABS_WRITE32(base_ + HMAC_INTR_STATE_REG_OFFSET,
                       {
                           {HMAC_INTR_STATE_HMAC_DONE_BIT, true},
                       });

    // SHA-384 reads all 12 digest words in ascending order (DIGEST_0 .. 11).
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_0_REG_OFFSET, digest[0]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_1_REG_OFFSET, digest[1]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_2_REG_OFFSET, digest[2]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_3_REG_OFFSET, digest[3]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_4_REG_OFFSET, digest[4]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_5_REG_OFFSET, digest[5]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_6_REG_OFFSET, digest[6]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_7_REG_OFFSET, digest[7]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_8_REG_OFFSET, digest[8]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_9_REG_OFFSET, digest[9]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_10_REG_OFFSET, digest[10]);
    EXPECT_ABS_READ32(base_ + HMAC_DIGEST_11_REG_OFFSET, digest[11]);
  }
};

TEST_F(Sha384Test, Sha384InitConfigure) {
  ExpectSha384Init();
  hmac_sha384_init();
}

TEST_F(Sha384Test, Sha384FinalAscendingOrder) {
  constexpr std::array<uint32_t, 12> kExpectedDigest = {
      0x00000000, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x55555555,
      0x66666666, 0x77777777, 0x88888888, 0x99999999, 0xaaaaaaaa, 0xbbbbbbbb,
  };
  ExpectSha384Digest(kExpectedDigest);

  hmac_sha384_process();
  hmac_sha384_digest_t got_digest;
  hmac_sha384_final(&got_digest);
  EXPECT_THAT(got_digest.digest, ElementsAreArray(kExpectedDigest));
}

TEST_F(Sha384Test, Sha384UpdateUnalignedAndSingleShot) {
  alignas(uint32_t) constexpr std::array<uint8_t, 10> kData = {
      0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09,
  };
  constexpr std::array<uint32_t, 12> kExpectedDigest = {
      0x10111213, 0x14151617, 0x18191a1b, 0x1c1d1e1f, 0x20212223, 0x24252627,
      0x28292a2b, 0x2c2d2e2f, 0x30313233, 0x34353637, 0x38393a3b, 0x3c3d3e3f,
  };

  ExpectSha384Init();
  // Starting at &kData[1] (unaligned by 1 byte) for 8 bytes -> 3x write8,
  // 1x write32, 1x write8.
  EXPECT_ABS_WRITE8(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x01);
  EXPECT_ABS_WRITE8(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x02);
  EXPECT_ABS_WRITE8(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x03);
  EXPECT_ABS_WRITE32(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x07060504);
  EXPECT_ABS_WRITE8(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x08);
  ExpectSha384Digest(kExpectedDigest);

  hmac_sha384_digest_t act_digest;
  hmac_sha384(&kData[1], 8, &act_digest);
  EXPECT_THAT(act_digest.digest, ElementsAreArray(kExpectedDigest));
}

}  // namespace
}  // namespace hmac_unittest
