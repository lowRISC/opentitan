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
  void ExpectInit(uint32_t digest_size = HMAC_CFG_DIGEST_SIZE_VALUE_SHA2_256,
                  bool big_endian_digest = false) {
    EXPECT_ABS_READ32(base_ + HMAC_STATUS_REG_OFFSET,
                      {{HMAC_STATUS_HMAC_IDLE_BIT, false}});
    EXPECT_ABS_READ32(base_ + HMAC_STATUS_REG_OFFSET,
                      {{HMAC_STATUS_HMAC_IDLE_BIT, true}});
    EXPECT_ABS_WRITE32(base_ + HMAC_CFG_REG_OFFSET, 0u);
    EXPECT_ABS_WRITE32(base_ + HMAC_INTR_ENABLE_REG_OFFSET, 0u);
    EXPECT_ABS_WRITE32(base_ + HMAC_INTR_STATE_REG_OFFSET,
                       std::numeric_limits<uint32_t>::max());

    uint32_t key_len_256 = HMAC_CFG_KEY_LENGTH_VALUE_KEY_256;

    EXPECT_ABS_WRITE32(base_ + HMAC_CFG_REG_OFFSET,
                       {
                           {HMAC_CFG_DIGEST_SWAP_BIT, big_endian_digest},
                           {HMAC_CFG_ENDIAN_SWAP_BIT, false},
                           {HMAC_CFG_SHA_EN_BIT, true},
                           {HMAC_CFG_HMAC_EN_BIT, false},
                           {HMAC_CFG_DIGEST_SIZE_OFFSET, digest_size},
                           {HMAC_CFG_KEY_LENGTH_OFFSET, key_len_256},
                       });
    EXPECT_ABS_WRITE32(base_ + HMAC_CMD_REG_OFFSET,
                       {{HMAC_CMD_HASH_START_BIT, true}});
  }

  template <size_t N>
  void ExpectDigest(const std::array<uint32_t, N> &digest,
                    bool big_endian_digest = false) {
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
    // the endianness of the result.
    EXPECT_ABS_READ32(base_ + HMAC_CFG_REG_OFFSET,
                      {{HMAC_CFG_DIGEST_SWAP_BIT, big_endian_digest}});

    // Set expectations explicitly to ensure that the registers
    // are contiguous.
    for (size_t i = 0; i < N; ++i) {
      size_t reg_idx = big_endian_digest ? i : (N - 1 - i);
      EXPECT_ABS_READ32(
          base_ + HMAC_DIGEST_0_REG_OFFSET + reg_idx * sizeof(uint32_t),
          digest[i]);
    }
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

class Sha384InitTest : public HmacTest {};

TEST_F(Sha384InitTest, Initialize) {
  ExpectInit(HMAC_CFG_DIGEST_SIZE_VALUE_SHA2_384);

  hmac_sha384_init();
}

class Sha384Test : public HmacTest {};

TEST_F(Sha384Test, SendData) {
  constexpr std::array<uint32_t, 2> kData = {
      0x0a0b0c0d,
      0x01020304,
  };
  constexpr std::array<uint32_t, 12> kExpectedDigest = {
      0x00000000, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x55555555,
      0x66666666, 0x77777777, 0x88888888, 0x99999999, 0xaaaaaaaa, 0xbbbbbbbb,
  };
  ExpectInit(HMAC_CFG_DIGEST_SIZE_VALUE_SHA2_384, /*big_endian_digest=*/false);
  EXPECT_ABS_WRITE32(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x0a0b0c0d);
  EXPECT_ABS_WRITE32(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x01020304);
  ExpectDigest(kExpectedDigest, /*big_endian_digest=*/false);

  hmac_digest_sha384_t act_digest;
  hmac_sha384(&kData, sizeof(kData), /*big_endian_digest=*/false, &act_digest);
  EXPECT_THAT(act_digest.digest, ElementsAreArray(kExpectedDigest));
}

TEST_F(Sha384Test, SendDataBigEndian) {
  constexpr std::array<uint32_t, 2> kData = {
      0x0a0b0c0d,
      0x01020304,
  };
  constexpr std::array<uint32_t, 12> kExpectedDigest = {
      0x00000000, 0x11111111, 0x22222222, 0x33333333, 0x44444444, 0x55555555,
      0x66666666, 0x77777777, 0x88888888, 0x99999999, 0xaaaaaaaa, 0xbbbbbbbb,
  };
  ExpectInit(HMAC_CFG_DIGEST_SIZE_VALUE_SHA2_384, /*big_endian_digest=*/true);
  EXPECT_ABS_WRITE32(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x0a0b0c0d);
  EXPECT_ABS_WRITE32(base_ + HMAC_MSG_FIFO_REG_OFFSET, 0x01020304);
  ExpectDigest(kExpectedDigest, /*big_endian_digest=*/true);

  hmac_digest_sha384_t act_digest;
  hmac_sha384(&kData, sizeof(kData), /*big_endian_digest=*/true, &act_digest);
  EXPECT_THAT(act_digest.digest, ElementsAreArray(kExpectedDigest));
}

class WipeTest : public HmacTest {};

TEST_F(WipeTest, Wipe) {
  uint32_t kEntropy = 0x5a5a5a5a;
  EXPECT_ABS_WRITE32(base_ + HMAC_WIPE_SECRET_REG_OFFSET, kEntropy);
  hmac_wipe(kEntropy);
}

TEST_F(Sha256FinalTest, ErrorInterruptTraps) {
  EXPECT_DEATH(
      {
        EXPECT_ABS_READ32(base_ + HMAC_INTR_STATE_REG_OFFSET,
                          {{HMAC_INTR_STATE_HMAC_ERR_BIT, true}});
        hmac_digest_t got_digest;
        hmac_sha256_final(&got_digest);
      },
      "");
}

}  // namespace
}  // namespace hmac_unittest
