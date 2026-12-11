// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/drivers/rram_ctrl.h"

#include <array>
#include <cstdint>
#include <vector>

#include "gmock/gmock.h"
#include "gtest/gtest.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/mock_abs_mmio.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/silicon_creator/lib/base/mock_sec_mmio.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/rram_ctrl_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

// Satisfy the absolute linker symbol referenced by `rram_ctrl_init()`.
extern "C" char _nvm_slot_reserved_bytes[1];
char _nvm_slot_reserved_bytes[1];

namespace rram_ctrl_unittest {
namespace {

using ::testing::Each;
using ::testing::InSequence;

constexpr uint32_t kMaxWordsPerTxn = RRAM_CTRL_CONTROL_NUM_MASK + 1;
constexpr uint32_t kAllErrCodeBits = (1u << RRAM_CTRL_ERR_CODE_OP_ERR_BIT) |
                                     (1u << RRAM_CTRL_ERR_CODE_MP_ERR_BIT) |
                                     (1u << RRAM_CTRL_ERR_CODE_RD_ERR_BIT) |
                                     (1u << RRAM_CTRL_ERR_CODE_WR_ERR_BIT);
constexpr uint32_t kPhyRelblErrBit =
    1u << RRAM_CTRL_FAULT_STATUS_PHY_RELBL_ERR_BIT;
constexpr uint32_t kErrFillWord = 0xffffffffu;

uint32_t MakeReadControl(bool is_info, uint32_t word_count) {
  uint32_t reg = bitfield_bit32_write(0, RRAM_CTRL_CONTROL_START_BIT, true);
  reg = bitfield_field32_write(reg, RRAM_CTRL_CONTROL_OP_FIELD,
                               RRAM_CTRL_CONTROL_OP_VALUE_READ);
  reg = bitfield_bit32_write(reg, RRAM_CTRL_CONTROL_PARTITION_BIT, is_info);
  reg =
      bitfield_field32_write(reg, RRAM_CTRL_CONTROL_NUM_FIELD, word_count - 1);
  return reg;
}

class RramCtrlTest : public rom_test::RomTest {
 protected:
  void ExpectReadTxn(uint32_t addr, bool is_info,
                     const std::vector<uint32_t> &words, bool err = false) {
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_ADDR_REG_OFFSET, addr);
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_CONTROL_REG_OFFSET,
                       MakeReadControl(is_info, words.size()));
    for (uint32_t w : words) {
      EXPECT_ABS_READ32(base_ + RRAM_CTRL_RD_FIFO_REG_OFFSET, w);
    }
    uint32_t op_status =
        bitfield_bit32_write(0, RRAM_CTRL_OP_STATUS_DONE_BIT, true);
    if (err) {
      op_status =
          bitfield_bit32_write(op_status, RRAM_CTRL_OP_STATUS_ERR_BIT, true);
    }
    EXPECT_ABS_READ32(base_ + RRAM_CTRL_OP_STATUS_REG_OFFSET, op_status);
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_OP_STATUS_REG_OFFSET, 0u);
  }

  uint32_t base_ = TOP_EARLGREY_RRAM_CTRL_CORE_BASE_ADDR;
  rom_test::MockAbsMmio mmio_;
  rom_test::MockSecMmio sec_mmio_;
};

TEST_F(RramCtrlTest, ErrorCodeClearWritesAllFourW1cBits) {
  EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET, kAllErrCodeBits);
  rram_ctrl_error_code_clear();
}

TEST_F(RramCtrlTest, DataReadZeroWordsIssuesNoTransactions) {
  uint32_t sentinel = 0xa5a5a5a5u;
  EXPECT_EQ(rram_ctrl_data_read(0x1000, 0, &sentinel), kErrorOk);
  EXPECT_EQ(sentinel, 0xa5a5a5a5u);
}

TEST_F(RramCtrlTest, DataReadExactMaxWordsUsesSingleTransaction) {
  constexpr uint32_t kAddr = 0x1000;
  std::vector<uint32_t> words(kMaxWordsPerTxn, 0x33445566u);
  ExpectReadTxn(kAddr, /*is_info=*/false, words);
  std::vector<uint32_t> out(kMaxWordsPerTxn, 0);
  EXPECT_EQ(rram_ctrl_data_read(kAddr, kMaxWordsPerTxn, out.data()), kErrorOk);
  EXPECT_EQ(out, words);
}

TEST_F(RramCtrlTest, DataReadMultiChunkSplitsAtMaxWords) {
  constexpr uint32_t kAddr = 0x1234;
  constexpr uint32_t kTailWords = 5;
  constexpr uint32_t kTotalWords = kMaxWordsPerTxn + kTailWords;

  std::vector<uint32_t> chunk0(kMaxWordsPerTxn);
  for (uint32_t i = 0; i < kMaxWordsPerTxn; ++i) {
    chunk0[i] = 0x10000000u + i;
  }
  std::vector<uint32_t> chunk1(kTailWords);
  for (uint32_t i = 0; i < kTailWords; ++i) {
    chunk1[i] = 0x20000000u + i;
  }

  {
    InSequence seq;
    ExpectReadTxn(kAddr, /*is_info=*/false, chunk0);
    ExpectReadTxn(kAddr + kMaxWordsPerTxn * sizeof(uint32_t), /*is_info=*/false,
                  chunk1);
  }

  std::vector<uint32_t> out(kTotalWords, 0);
  EXPECT_EQ(rram_ctrl_data_read(kAddr, kTotalWords, out.data()), kErrorOk);
  for (uint32_t i = 0; i < kMaxWordsPerTxn; ++i) {
    EXPECT_EQ(out[i], chunk0[i]);
  }
  for (uint32_t i = 0; i < kTailWords; ++i) {
    EXPECT_EQ(out[kMaxWordsPerTxn + i], chunk1[i]);
  }
}

TEST_F(RramCtrlTest, DataReadMultiChunkAbortsOnFirstChunkError) {
  constexpr uint32_t kAddr = 0x2000;
  constexpr uint32_t kTotalWords = kMaxWordsPerTxn + 4;
  std::vector<uint32_t> chunk0(kMaxWordsPerTxn, kErrFillWord);

  {
    InSequence seq;
    ExpectReadTxn(kAddr, /*is_info=*/false, chunk0, /*err=*/true);
  }

  std::vector<uint32_t> out(kTotalWords, 0);
  EXPECT_EQ(rram_ctrl_data_read(kAddr, kTotalWords, out.data()),
            kErrorRramCtrlDataRead);
  for (uint32_t i = kMaxWordsPerTxn; i < kTotalWords; ++i) {
    EXPECT_EQ(out[i], 0u);
  }
}

TEST_F(RramCtrlTest, DataReadMultiChunkReturnsErrorOnSecondChunk) {
  constexpr uint32_t kAddr = 0x3000;
  constexpr uint32_t kTailWords = 4;
  std::vector<uint32_t> chunk0(kMaxWordsPerTxn, 0x12345678u);
  std::vector<uint32_t> chunk1(kTailWords, kErrFillWord);

  {
    InSequence seq;
    ExpectReadTxn(kAddr, /*is_info=*/false, chunk0);
    ExpectReadTxn(kAddr + kMaxWordsPerTxn * sizeof(uint32_t), /*is_info=*/false,
                  chunk1, /*err=*/true);
  }

  std::vector<uint32_t> out(kMaxWordsPerTxn + kTailWords, 0);
  EXPECT_EQ(rram_ctrl_data_read(kAddr, out.size(), out.data()),
            kErrorRramCtrlDataRead);
}

TEST_F(RramCtrlTest, InfoReadZerosOnReadErrorCleanReadPreservesData) {
  constexpr uint32_t kOffset = 0;
  const std::vector<uint32_t> kWords = {0x11112222u, 0x33334444u};
  const uint32_t kAddr =
      kRramCtrlInfoPageFactoryId.page_id * RRAM_CTRL_PARAM_BYTES_PER_PAGE +
      kOffset;

  {
    InSequence seq;
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET, kAllErrCodeBits);
    ExpectReadTxn(kAddr, /*is_info=*/true, kWords);
  }

  std::array<uint32_t, 2> out = {0u, 0u};
  EXPECT_EQ(rram_ctrl_info_read_zeros_on_read_error(
                &kRramCtrlInfoPageFactoryId, kOffset, out.size(), out.data()),
            kErrorOk);
  EXPECT_EQ(out[0], kWords[0]);
  EXPECT_EQ(out[1], kWords[1]);
}

TEST_F(RramCtrlTest, InfoReadZerosOnReadErrorRecoversOnPhyRelblErrOnly) {
  constexpr uint32_t kOffset = 16;
  const std::vector<uint32_t> kWords = {0xaaaa1111u, kErrFillWord, kErrFillWord,
                                        kErrFillWord};
  const uint32_t kAddr =
      kRramCtrlInfoPageFactoryId.page_id * RRAM_CTRL_PARAM_BYTES_PER_PAGE +
      kOffset;

  {
    InSequence seq;
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET, kAllErrCodeBits);
    ExpectReadTxn(kAddr, /*is_info=*/true, kWords, /*err=*/true);
    EXPECT_ABS_READ32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET,
                      1u << RRAM_CTRL_ERR_CODE_RD_ERR_BIT);
    EXPECT_ABS_READ32(base_ + RRAM_CTRL_FAULT_STATUS_REG_OFFSET,
                      kPhyRelblErrBit);
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET, kAllErrCodeBits);
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_FAULT_STATUS_REG_OFFSET, 0u);
    EXPECT_ABS_READ32(base_ + RRAM_CTRL_FAULT_STATUS_REG_OFFSET, 0u);
  }

  std::array<uint32_t, 4> out;
  out.fill(0x55555555u);
  EXPECT_EQ(rram_ctrl_info_read_zeros_on_read_error(
                &kRramCtrlInfoPageFactoryId, kOffset, out.size(), out.data()),
            kErrorOk);
  EXPECT_THAT(out, Each(0u));
}

TEST_F(RramCtrlTest, DataReadZerosOnReadErrorClearsShadowRelatch) {
  constexpr uint32_t kAddr = 0x0f9000;
  const std::vector<uint32_t> kWords(4, kErrFillWord);

  {
    InSequence seq;
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET, kAllErrCodeBits);
    ExpectReadTxn(kAddr, /*is_info=*/false, kWords, /*err=*/true);
    EXPECT_ABS_READ32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET,
                      1u << RRAM_CTRL_ERR_CODE_RD_ERR_BIT);
    EXPECT_ABS_READ32(base_ + RRAM_CTRL_FAULT_STATUS_REG_OFFSET,
                      kPhyRelblErrBit);
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET, kAllErrCodeBits);
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_FAULT_STATUS_REG_OFFSET, 0u);
    // Simulate a background shadow verify read re-latching `PHY_RELBL_ERR`.
    EXPECT_ABS_READ32(base_ + RRAM_CTRL_FAULT_STATUS_REG_OFFSET,
                      kPhyRelblErrBit);
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_FAULT_STATUS_REG_OFFSET, 0u);
  }

  std::array<uint32_t, 4> out;
  out.fill(0x55555555u);
  EXPECT_EQ(
      rram_ctrl_data_read_zeros_on_read_error(kAddr, out.size(), out.data()),
      kErrorOk);
  EXPECT_THAT(out, Each(0u));
}

TEST_F(RramCtrlTest, InfoReadZerosOnReadErrorDoesNotRecoverOnOtherErrBits) {
  constexpr uint32_t kOffset = 0;
  const std::vector<uint32_t> kWords(2, kErrFillWord);
  const uint32_t kAddr =
      kRramCtrlInfoPageFactoryId.page_id * RRAM_CTRL_PARAM_BYTES_PER_PAGE +
      kOffset;

  const std::array<uint32_t, 7> kNonRecoverableMasks = {
      0u,
      1u << RRAM_CTRL_ERR_CODE_MP_ERR_BIT,
      1u << RRAM_CTRL_ERR_CODE_OP_ERR_BIT,
      1u << RRAM_CTRL_ERR_CODE_WR_ERR_BIT,
      (1u << RRAM_CTRL_ERR_CODE_RD_ERR_BIT) |
          (1u << RRAM_CTRL_ERR_CODE_MP_ERR_BIT),
      (1u << RRAM_CTRL_ERR_CODE_RD_ERR_BIT) |
          (1u << RRAM_CTRL_ERR_CODE_OP_ERR_BIT),
      (1u << RRAM_CTRL_ERR_CODE_RD_ERR_BIT) |
          (1u << RRAM_CTRL_ERR_CODE_WR_ERR_BIT),
  };

  for (uint32_t err_mask : kNonRecoverableMasks) {
    SCOPED_TRACE(err_mask);
    {
      InSequence seq;
      EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET,
                         kAllErrCodeBits);
      ExpectReadTxn(kAddr, /*is_info=*/true, kWords, /*err=*/true);
      EXPECT_ABS_READ32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET, err_mask);
      EXPECT_ABS_READ32(base_ + RRAM_CTRL_FAULT_STATUS_REG_OFFSET, 0u);
    }

    std::array<uint32_t, 2> out = {0xdeadbeefu, 0xcafebabeu};
    EXPECT_EQ(rram_ctrl_info_read_zeros_on_read_error(
                  &kRramCtrlInfoPageFactoryId, kOffset, out.size(), out.data()),
              kErrorRramCtrlInfoRead);
    EXPECT_THAT(out, Each(kErrFillWord));
    testing::Mock::VerifyAndClearExpectations(&mmio_);
  }
}

TEST_F(RramCtrlTest, InfoReadZerosOnReadErrorRejectsNonRelblFaultStatus) {
  constexpr uint32_t kOffset = 0;
  const std::vector<uint32_t> kWords(2, kErrFillWord);
  const uint32_t kAddr =
      kRramCtrlInfoPageFactoryId.page_id * RRAM_CTRL_PARAM_BYTES_PER_PAGE +
      kOffset;
  constexpr uint32_t kCtrlErrBit =
      1u << RRAM_CTRL_FAULT_STATUS_PHY_RD_CTRL_ERR_BIT;

  for (uint32_t fault_mask : {0u, kCtrlErrBit, kPhyRelblErrBit | kCtrlErrBit}) {
    SCOPED_TRACE(fault_mask);
    {
      InSequence seq;
      EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET,
                         kAllErrCodeBits);
      ExpectReadTxn(kAddr, /*is_info=*/true, kWords, /*err=*/true);
      EXPECT_ABS_READ32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET,
                        1u << RRAM_CTRL_ERR_CODE_RD_ERR_BIT);
      EXPECT_ABS_READ32(base_ + RRAM_CTRL_FAULT_STATUS_REG_OFFSET, fault_mask);
    }

    std::array<uint32_t, 2> out = {0xdeadbeefu, 0xcafebabeu};
    EXPECT_EQ(rram_ctrl_info_read_zeros_on_read_error(
                  &kRramCtrlInfoPageFactoryId, kOffset, out.size(), out.data()),
              kErrorRramCtrlInfoRead);
    EXPECT_THAT(out, Each(kErrFillWord));
    testing::Mock::VerifyAndClearExpectations(&mmio_);
  }
}

TEST_F(RramCtrlTest, InfoReadZerosOnReadErrorRejectsPostClearFaultBit) {
  constexpr uint32_t kOffset = 0;
  const std::vector<uint32_t> kWords(2, kErrFillWord);
  const uint32_t kAddr =
      kRramCtrlInfoPageFactoryId.page_id * RRAM_CTRL_PARAM_BYTES_PER_PAGE +
      kOffset;
  constexpr uint32_t kCtrlErrBit =
      1u << RRAM_CTRL_FAULT_STATUS_PHY_RD_CTRL_ERR_BIT;

  {
    InSequence seq;
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET, kAllErrCodeBits);
    ExpectReadTxn(kAddr, /*is_info=*/true, kWords, /*err=*/true);
    EXPECT_ABS_READ32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET,
                      1u << RRAM_CTRL_ERR_CODE_RD_ERR_BIT);
    EXPECT_ABS_READ32(base_ + RRAM_CTRL_FAULT_STATUS_REG_OFFSET,
                      kPhyRelblErrBit);
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET, kAllErrCodeBits);
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_FAULT_STATUS_REG_OFFSET, 0u);
    EXPECT_ABS_READ32(base_ + RRAM_CTRL_FAULT_STATUS_REG_OFFSET, kCtrlErrBit);
  }

  std::array<uint32_t, 2> out = {0xdeadbeefu, 0xcafebabeu};
  EXPECT_EQ(rram_ctrl_info_read_zeros_on_read_error(
                &kRramCtrlInfoPageFactoryId, kOffset, out.size(), out.data()),
            kErrorRramCtrlInfoRead);
  EXPECT_THAT(out, Each(kErrFillWord));
}

TEST_F(RramCtrlTest, EmulRegionALockdownWritesAndLocksAllSubregionsInOrder) {
  uint32_t default_region = RRAM_CTRL_DEFAULT_REGION_REG_RESVAL;
  default_region = bitfield_field32_write(
      default_region, RRAM_CTRL_DEFAULT_REGION_RD_EN_FIELD, kMultiBitBool4True);
  default_region = bitfield_field32_write(
      default_region, RRAM_CTRL_DEFAULT_REGION_WR_EN_FIELD, kMultiBitBool4True);
  default_region = bitfield_field32_write(
      default_region, RRAM_CTRL_DEFAULT_REGION_SCRAMBLE_EN_FIELD,
      kMultiBitBool4True);
  default_region = bitfield_field32_write(default_region,
                                          RRAM_CTRL_DEFAULT_REGION_ECC_EN_FIELD,
                                          kMultiBitBool4False);

  uint32_t expected_sub0 =
      bitfield_field32_write(RRAM_CTRL_EMUL_INFO_SUBREGION_0_REG_RESVAL,
                             RRAM_CTRL_EMUL_INFO_SUBREGION_0_TOP_0_FIELD, 3u);
  uint32_t expected_sub0_cfg = RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_0_REG_RESVAL;
  expected_sub0_cfg = bitfield_field32_write(
      expected_sub0_cfg, RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_0_RD_EN_0_FIELD,
      kMultiBitBool4False);
  expected_sub0_cfg = bitfield_field32_write(
      expected_sub0_cfg, RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_0_WR_EN_0_FIELD,
      kMultiBitBool4False);
  expected_sub0_cfg = bitfield_field32_write(
      expected_sub0_cfg,
      RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_0_SCRAMBLE_EN_0_FIELD,
      kMultiBitBool4False);
  expected_sub0_cfg = bitfield_field32_write(
      expected_sub0_cfg, RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_0_ECC_EN_0_FIELD,
      kMultiBitBool4False);

  uint32_t expected_sub1 =
      bitfield_field32_write(RRAM_CTRL_EMUL_INFO_SUBREGION_1_REG_RESVAL,
                             RRAM_CTRL_EMUL_INFO_SUBREGION_1_TOP_1_FIELD, 63u);
  uint32_t expected_sub1_cfg = RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_1_REG_RESVAL;
  expected_sub1_cfg = bitfield_field32_write(
      expected_sub1_cfg, RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_1_RD_EN_1_FIELD,
      kMultiBitBool4True);
  expected_sub1_cfg = bitfield_field32_write(
      expected_sub1_cfg, RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_1_WR_EN_1_FIELD,
      kMultiBitBool4False);
  expected_sub1_cfg = bitfield_field32_write(
      expected_sub1_cfg,
      RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_1_SCRAMBLE_EN_1_FIELD,
      kMultiBitBool4True);
  expected_sub1_cfg = bitfield_field32_write(
      expected_sub1_cfg, RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_1_ECC_EN_1_FIELD,
      kMultiBitBool4False);

  uint32_t expected_reg0 = RRAM_CTRL_EMUL_INFO_REGION_0_REG_RESVAL;
  expected_reg0 = bitfield_field32_write(
      expected_reg0, RRAM_CTRL_EMUL_INFO_REGION_0_BASE_0_FIELD, 1984u);
  expected_reg0 = bitfield_field32_write(
      expected_reg0, RRAM_CTRL_EMUL_INFO_REGION_0_SIZE_0_FIELD, 63u);
  expected_reg0 = bitfield_field32_write(
      expected_reg0, RRAM_CTRL_EMUL_INFO_REGION_0_EN_0_FIELD,
      kMultiBitBool4True);

  uint32_t expected_reg1 = RRAM_CTRL_EMUL_INFO_REGION_1_REG_RESVAL;
  expected_reg1 = bitfield_field32_write(
      expected_reg1, RRAM_CTRL_EMUL_INFO_REGION_1_EN_1_FIELD,
      kMultiBitBool4False);

  // Pre-set an unrelated `DIS` field to confirm the RMW preserves it.
  uint32_t initial_dis = bitfield_field32_write(
      RRAM_CTRL_DIS_REG_RESVAL, RRAM_CTRL_DIS_DIS_OTP_REWRITE_FIELD,
      kMultiBitBool4True);
  uint32_t expected_dis = bitfield_field32_write(
      initial_dis, RRAM_CTRL_DIS_DIS_ALL_REWRITE_FIELD, kMultiBitBool4True);

  uint32_t write_count = 0;
  auto expect_sec_write = [&](uint32_t offset, uint32_t value) {
    ++write_count;
    EXPECT_SEC_WRITE32(base_ + offset, value);
  };

  {
    InSequence seq;
    EXPECT_SEC_READ32(base_ + RRAM_CTRL_DEFAULT_REGION_REG_OFFSET,
                      default_region);
    expect_sec_write(RRAM_CTRL_EMUL_INFO_SUBREGION_0_REG_OFFSET, expected_sub0);
    expect_sec_write(RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_0_REG_OFFSET,
                     expected_sub0_cfg);
    expect_sec_write(RRAM_CTRL_EMUL_INFO_SUBREGION_1_REG_OFFSET, expected_sub1);
    expect_sec_write(RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_1_REG_OFFSET,
                     expected_sub1_cfg);
    expect_sec_write(RRAM_CTRL_EMUL_INFO_REGION_0_REG_OFFSET, expected_reg0);
    expect_sec_write(RRAM_CTRL_EMUL_INFO_REGWEN_0_REG_OFFSET, 0u);
    expect_sec_write(RRAM_CTRL_EMUL_INFO_REGION_1_REG_OFFSET, expected_reg1);
    expect_sec_write(RRAM_CTRL_EMUL_INFO_REGWEN_1_REG_OFFSET, 0u);
    for (uint32_t i = 0; i < RRAM_CTRL_PARAM_NUM_EMUL_INFO_SUBREGIONS; ++i) {
      expect_sec_write(RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_REGWEN_0_REG_OFFSET +
                           i * sizeof(uint32_t),
                       0u);
      expect_sec_write(RRAM_CTRL_EMUL_INFO_SUBREGION_REGWEN_0_REG_OFFSET +
                           i * sizeof(uint32_t),
                       0u);
    }
    EXPECT_SEC_READ32(base_ + RRAM_CTRL_DIS_REG_OFFSET, initial_dis);
    expect_sec_write(RRAM_CTRL_DIS_REG_OFFSET, expected_dis);
  }
  EXPECT_EQ(write_count, kRramCtrlSecMmioEmulRegionALockdown);

  rram_ctrl_emul_region_a_lockdown();
}

}  // namespace
}  // namespace rram_ctrl_unittest
