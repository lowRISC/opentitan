// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/drivers/rram_ctrl.h"

#include <array>
#include <cstring>
#include <map>
#include <memory>
#include <numeric>
#include <tuple>
#include <vector>

#include "absl/strings/str_cat.h"
#include "gtest/gtest.h"
#include "sw/device/lib/base/mock_abs_mmio.h"
#include "sw/device/lib/base/mock_mmio_test_utils.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/silicon_creator/lib/base/mock_sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/mock_otp.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/otp_ctrl_regs.h"
#include "hw/top/rram_ctrl_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

namespace rram_ctrl_unittest {
namespace {
using ::testing::_;
using ::testing::Each;
using ::testing::Return;
using ::testing::SizeIs;

/**
 * Returns a map from `rram_ctrl_info_page_t` to its name, to be used in tests.
 */
const std::map<const rram_ctrl_info_page_t *, const char *> &InfoPages() {
#define INFO_PAGE_MAP_INIT(name_, page_id_, emulated_, num_pages_) \
  {&name_, #name_},
  static const std::map<const rram_ctrl_info_page_t *, const char *> *const
      kInfoPages = new std::map<const rram_ctrl_info_page_t *, const char *>{
          RRAM_CTRL_INFO_PAGES_DEFINE(INFO_PAGE_MAP_INIT)};
#undef INFO_PAGE_MAP_INIT
  return *kInfoPages;
}

/**
 * Returns the info pages that are backed by a physical info page.
 */
std::vector<const rram_ctrl_info_page_t *> RealInfoPages() {
  std::vector<const rram_ctrl_info_page_t *> pages;
  for (const auto &it : InfoPages()) {
    if (!it.first->emulated) {
      pages.push_back(it.first);
    }
  }
  return pages;
}

/**
 * Returns the offset of the config register of a physical info page.
 */
uint32_t InfoCfgOffset(const rram_ctrl_info_page_t *page) {
  static constexpr std::array<uint32_t, RRAM_CTRL_PARAM_NUM_INFO_PAGES>
      kOffsets = {
          RRAM_CTRL_INFO_PAGE_CFG_0_REG_OFFSET,
          RRAM_CTRL_INFO_PAGE_CFG_1_REG_OFFSET,
          RRAM_CTRL_INFO_PAGE_CFG_2_REG_OFFSET,
          RRAM_CTRL_INFO_PAGE_CFG_3_REG_OFFSET,
          RRAM_CTRL_INFO_PAGE_CFG_4_REG_OFFSET,
          RRAM_CTRL_INFO_PAGE_CFG_5_REG_OFFSET,
          RRAM_CTRL_INFO_PAGE_CFG_6_REG_OFFSET,
          RRAM_CTRL_INFO_PAGE_CFG_7_REG_OFFSET,
      };
  return kOffsets.at(page->page_id);
}

/**
 * Returns the offset of the write-enable register of a physical info page.
 */
uint32_t InfoRegwenOffset(const rram_ctrl_info_page_t *page) {
  static constexpr std::array<uint32_t, RRAM_CTRL_PARAM_NUM_INFO_PAGES>
      kOffsets = {
          RRAM_CTRL_INFO_REGWEN_0_REG_OFFSET,
          RRAM_CTRL_INFO_REGWEN_1_REG_OFFSET,
          RRAM_CTRL_INFO_REGWEN_2_REG_OFFSET,
          RRAM_CTRL_INFO_REGWEN_3_REG_OFFSET,
          RRAM_CTRL_INFO_REGWEN_4_REG_OFFSET,
          RRAM_CTRL_INFO_REGWEN_5_REG_OFFSET,
          RRAM_CTRL_INFO_REGWEN_6_REG_OFFSET,
          RRAM_CTRL_INFO_REGWEN_7_REG_OFFSET,
      };
  return kOffsets.at(page->page_id);
}

class RramCtrlTest : public rom_test::RomTest {
 protected:
  void SetUp() override {
    // The driver polls these registers without a timeout.
    // Return "done" for unexpected reads, which still fail the test, so that a
    // failing test ends instead of polling forever.
    ON_CALL(mmio_, Read32(base_ + RRAM_CTRL_OP_STATUS_REG_OFFSET))
        .WillByDefault(Return(1u << RRAM_CTRL_OP_STATUS_DONE_BIT));
    ON_CALL(mmio_, Read32(base_ + RRAM_CTRL_STATUS_REG_OFFSET))
        .WillByDefault(Return(1u << RRAM_CTRL_STATUS_INIT_DONE_BIT));
  }

  uint32_t base_ = TOP_EARLGREY_RRAM_CTRL_CORE_BASE_ADDR;
  rom_test::MockAbsMmio mmio_;
  rom_test::MockSecMmio sec_mmio_;
  rom_test::MockOtp otp_;
};

class InfoPagesTest : public RramCtrlTest {};

TEST_F(InfoPagesTest, NumberOfPages) {
  EXPECT_THAT(InfoPages(), SizeIs(20));
  EXPECT_THAT(RealInfoPages(), SizeIs(5));
}

TEST_F(InfoPagesTest, RealPagesAreDistinct) {
  std::array<uint32_t, RRAM_CTRL_PARAM_NUM_INFO_PAGES> users = {};
  for (const auto *page : RealInfoPages()) {
    SCOPED_TRACE(InfoPages().at(page));
    ASSERT_LT(page->page_id, users.size());
    EXPECT_EQ(page->num_pages, 1);
    EXPECT_EQ(++users[page->page_id], 1);
  }
}

TEST_F(InfoPagesTest, EmulatedPagesAreDistinctAndInReservedWindows) {
  std::vector<uint32_t> users(RRAM_CTRL_PARAM_NUM_DATA_PAGES, 0);
  for (const auto &it : InfoPages()) {
    const rram_ctrl_info_page_t *page = it.first;
    if (!page->emulated) {
      continue;
    }
    SCOPED_TRACE(it.second);
    const uint32_t end = page->page_id + page->num_pages;
    const bool in_region_a =
        page->page_id >= kRramCtrlEmulPageBaseA && end <= kRramCtrlEmulPageEndA;
    // The OTP pages at the end of region B must never be used.
    const bool in_region_b =
        page->page_id >= kRramCtrlEmulPageBaseB &&
        end <= kRramCtrlEmulPageEndB - kRramCtrlOtpPageCount;
    ASSERT_TRUE(in_region_a || in_region_b);
    for (uint32_t i = page->page_id; i < end; ++i) {
      EXPECT_EQ(++users[i], 1) << "data page " << i;
    }
  }
}

struct InitCase {
  /**
   * Configuration settings to be read from OTP.
   */
  rram_ctrl_cfg_t cfg;
  /**
   * Configuration override settings to be read from OTP.
   */
  uint32_t override_val;
  /**
   * Expected value to be written to the cfg override register.
   * Zero if no write is expected.
   */
  uint32_t override_write_val;
  /**
   * Expected value to be written to the default region register.
   */
  uint32_t data_write_val;
};

class InitTest : public RramCtrlTest,
                 public testing::WithParamInterface<InitCase> {};

uint32_t CfgToOtp(rram_ctrl_cfg_t cfg) {
  uint32_t val =
      bitfield_field32_write(0, RRAM_CTRL_OTP_FIELD_SCRAMBLING, cfg.scrambling);
  return bitfield_field32_write(val, RRAM_CTRL_OTP_FIELD_ECC, cfg.ecc);
}

TEST_P(InitTest, Initialize) {
  EXPECT_CALL(
      otp_,
      read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_NVM_HW_INFO_CFG_OVERRIDE_OFFSET))
      .WillOnce(Return(GetParam().override_val));
  if (GetParam().override_write_val != 0) {
    EXPECT_SEC_WRITE32(base_ + RRAM_CTRL_HW_INFO_CFG_OVERRIDE_REG_OFFSET,
                       GetParam().override_write_val);
  }

  EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_INIT_REG_OFFSET,
                     {{RRAM_CTRL_INIT_VAL_BIT, true}});
  // The driver must poll until the controller is initialized.
  EXPECT_ABS_READ32(base_ + RRAM_CTRL_STATUS_REG_OFFSET,
                    {{RRAM_CTRL_STATUS_INIT_DONE_BIT, false}});
  EXPECT_ABS_READ32(base_ + RRAM_CTRL_STATUS_REG_OFFSET,
                    {{RRAM_CTRL_STATUS_INIT_DONE_BIT, true}});

  EXPECT_CALL(otp_,
              read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_NVM_DATA_DEFAULT_CFG_OFFSET))
      .WillOnce(Return(CfgToOtp(GetParam().cfg)));
  EXPECT_SEC_READ32(base_ + RRAM_CTRL_DEFAULT_REGION_REG_OFFSET,
                    RRAM_CTRL_DEFAULT_REGION_REG_RESVAL);
  EXPECT_SEC_WRITE32(base_ + RRAM_CTRL_DEFAULT_REGION_REG_OFFSET,
                     GetParam().data_write_val);

  rram_ctrl_init();
}

INSTANTIATE_TEST_SUITE_P(AllCases, InitTest,
                         testing::Values(
                             // Scrambling.
                             InitCase{
                                 .cfg = {.scrambling = kMultiBitBool4True,
                                         .ecc = kMultiBitBool4False},
                                 .override_val = 0,
                                 .override_write_val = 0,
                                 .data_write_val = 0x9699,
                             },
                             // ECC.
                             InitCase{
                                 .cfg = {.scrambling = kMultiBitBool4False,
                                         .ecc = kMultiBitBool4True},
                                 .override_val = 0,
                                 .override_write_val = 0,
                                 .data_write_val = 0x6999,
                             },
                             // Scrambling and ECC.
                             InitCase{
                                 .cfg = {.scrambling = kMultiBitBool4True,
                                         .ecc = kMultiBitBool4True},
                                 .override_val = 0,
                                 .override_write_val = 0,
                                 .data_write_val = 0x6699,
                             },
                             // Override explicitly set to false.
                             InitCase{
                                 .cfg = {.scrambling = kMultiBitBool4True,
                                         .ecc = kMultiBitBool4True},
                                 .override_val = 0x0909,
                                 .override_write_val = 0,
                                 .data_write_val = 0x6699,
                             },
                             // Override scrambling disable.
                             InitCase{
                                 .cfg = {.scrambling = kMultiBitBool4True,
                                         .ecc = kMultiBitBool4False},
                                 .override_val = 0x0006,
                                 .override_write_val = 0x96,
                                 .data_write_val = 0x9699,
                             },
                             // Override ECC disable.
                             InitCase{
                                 .cfg = {.scrambling = kMultiBitBool4False,
                                         .ecc = kMultiBitBool4True},
                                 .override_val = 0x0600,
                                 .override_write_val = 0x69,
                                 .data_write_val = 0x6999,
                             },
                             // Override scrambling and ECC disable.
                             InitCase{
                                 .cfg = {.scrambling = kMultiBitBool4True,
                                         .ecc = kMultiBitBool4True},
                                 .override_val = 0x0606,
                                 .override_write_val = 0x66,
                                 .data_write_val = 0x6699,
                             }));

TEST_F(RramCtrlTest, Disable) {
  // Only `SW_DIS` may be set to true.
  EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_DIS_REG_OFFSET, 0x99996);
  rram_ctrl_disable();
}

TEST_F(RramCtrlTest, StatusGet) {
  // Set one bit at a time to check that each bit maps to the right field.
  for (uint32_t bit = 0; bit < 32; ++bit) {
    SCOPED_TRACE(bit);
    EXPECT_ABS_READ32(base_ + RRAM_CTRL_STATUS_REG_OFFSET, 1u << bit);
    rram_ctrl_status_t status;
    rram_ctrl_status_get(&status);
    EXPECT_EQ(status.rd_full, bit == RRAM_CTRL_STATUS_RD_FULL_BIT);
    EXPECT_EQ(status.rd_empty, bit == RRAM_CTRL_STATUS_RD_EMPTY_BIT);
    EXPECT_EQ(status.wr_full, bit == RRAM_CTRL_STATUS_WR_FULL_BIT);
    EXPECT_EQ(status.wr_empty, bit == RRAM_CTRL_STATUS_WR_EMPTY_BIT);
    EXPECT_EQ(status.init_done, bit == RRAM_CTRL_STATUS_INIT_DONE_BIT);
  }
}

TEST_F(RramCtrlTest, ErrorCodeGet) {
  // Set one bit at a time to check that each bit maps to the right field.
  for (uint32_t bit = 0; bit < 32; ++bit) {
    SCOPED_TRACE(bit);
    EXPECT_ABS_READ32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET, 1u << bit);
    rram_ctrl_error_code_t error_code;
    rram_ctrl_error_code_get(&error_code);
    EXPECT_EQ(error_code.op_err, bit == RRAM_CTRL_ERR_CODE_OP_ERR_BIT);
    EXPECT_EQ(error_code.mp_err, bit == RRAM_CTRL_ERR_CODE_MP_ERR_BIT);
    EXPECT_EQ(error_code.rd_err, bit == RRAM_CTRL_ERR_CODE_RD_ERR_BIT);
    EXPECT_EQ(error_code.wr_err, bit == RRAM_CTRL_ERR_CODE_WR_ERR_BIT);
  }
}

class TransferTest : public RramCtrlTest {
 protected:
  const std::vector<uint32_t> words_ = {0x12345678, 0x90ABCDEF, 0x0F1E2D3C,
                                        0x4B5A6978};
  // Previous content of an RRAM granule in read-modify-write tests.
  const std::vector<uint32_t> old_ = {0xA0A0A0A0, 0xA1A1A1A1, 0xA2A2A2A2,
                                      0xA3A3A3A3};

  void ExpectWaitForDone(bool done, bool error) {
    EXPECT_ABS_READ32(base_ + RRAM_CTRL_OP_STATUS_REG_OFFSET,
                      {{RRAM_CTRL_OP_STATUS_DONE_BIT, done},
                       {RRAM_CTRL_OP_STATUS_ERR_BIT, error}});
    if (done) {
      EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_OP_STATUS_REG_OFFSET, 0u);
    }
  }

  void ExpectTransferStart(bool is_info, uint32_t op, uint32_t addr,
                           uint32_t word_count) {
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_ADDR_REG_OFFSET, addr);
    EXPECT_ABS_WRITE32(base_ + RRAM_CTRL_CONTROL_REG_OFFSET,
                       {
                           {RRAM_CTRL_CONTROL_START_BIT, 1},
                           {RRAM_CTRL_CONTROL_OP_OFFSET, op},
                           {RRAM_CTRL_CONTROL_PARTITION_BIT, is_info},
                           {RRAM_CTRL_CONTROL_NUM_OFFSET, word_count - 1},
                       });
  }

  void ExpectRead(bool is_info, uint32_t addr,
                  const std::vector<uint32_t> &data, bool error = false) {
    ExpectTransferStart(is_info, RRAM_CTRL_CONTROL_OP_VALUE_READ, addr,
                        data.size());
    // Use a single expectation for all words, see `ExpectWrite()`.
    auto index = std::make_shared<size_t>(0);
    EXPECT_CALL(mmio_, Read32(base_ + RRAM_CTRL_RD_FIFO_REG_OFFSET))
        .Times(data.size())
        .WillRepeatedly(
            [data, index](uint32_t) { return data.at((*index)++); });
    ExpectWaitForDone(true, error);
  }

  void ExpectWrite(bool is_info, uint32_t addr,
                   const std::vector<uint32_t> &data, bool error = false) {
    ExpectTransferStart(is_info, RRAM_CTRL_CONTROL_OP_VALUE_WRITE, addr,
                        data.size());
    // Use a single expectation for all words.
    // One expectation per word makes the failure output of long transfers
    // unusable, because gMock lists every expectation for each mismatch.
    auto index = std::make_shared<size_t>(0);
    EXPECT_CALL(mmio_, Write32(base_ + RRAM_CTRL_WR_FIFO_REG_OFFSET, _))
        .Times(data.size())
        .WillRepeatedly([data, index](uint32_t, uint32_t val) {
          EXPECT_EQ(val, data.at(*index)) << "at word " << *index;
          ++*index;
        });
    ExpectWaitForDone(true, error);
  }

  static std::vector<uint32_t> CountingWords(size_t count) {
    std::vector<uint32_t> words(count);
    std::iota(words.begin(), words.end(), 0x100);
    return words;
  }
};

TEST_F(TransferTest, ReadDataOk) {
  ExpectRead(/*is_info=*/false, 0x01234560, words_);
  std::vector<uint32_t> words_out(words_.size());
  EXPECT_EQ(rram_ctrl_data_read(0x01234560, words_.size(), words_out.data()),
            kErrorOk);
  EXPECT_EQ(words_out, words_);
}

TEST_F(TransferTest, ReadDataPollsUntilDone) {
  ExpectTransferStart(/*is_info=*/false, RRAM_CTRL_CONTROL_OP_VALUE_READ, 0x40,
                      1);
  EXPECT_ABS_READ32(base_ + RRAM_CTRL_RD_FIFO_REG_OFFSET, words_[0]);
  ExpectWaitForDone(false, false);
  ExpectWaitForDone(false, false);
  ExpectWaitForDone(true, false);
  uint32_t word_out = 0;
  EXPECT_EQ(rram_ctrl_data_read(0x40, 1, &word_out), kErrorOk);
  EXPECT_EQ(word_out, words_[0]);
}

TEST_F(TransferTest, ReadInfoOk) {
  for (const auto *page : RealInfoPages()) {
    SCOPED_TRACE(InfoPages().at(page));
    ExpectRead(/*is_info=*/true,
               page->page_id * RRAM_CTRL_PARAM_BYTES_PER_PAGE + 0x20, words_);
    std::vector<uint32_t> words_out(words_.size());
    EXPECT_EQ(rram_ctrl_info_read(page, 0x20, words_.size(), words_out.data()),
              kErrorOk);
    EXPECT_EQ(words_out, words_);
  }
}

TEST_F(TransferTest, ReadNothing) {
  // No register access is expected.
  uint32_t word_out = 0;
  EXPECT_EQ(rram_ctrl_data_read(0x40, 0, &word_out), kErrorOk);
}

TEST_F(TransferTest, ReadSplitsLongTransfers) {
  constexpr size_t kMaxWords = RRAM_CTRL_CONTROL_NUM_MASK + 1;
  const std::vector<uint32_t> data = CountingWords(kMaxWords + 3);
  const auto split = data.begin() + kMaxWords;
  ExpectRead(/*is_info=*/false, 0x204, {data.begin(), split});
  ExpectRead(/*is_info=*/false, 0x204 + kMaxWords * sizeof(uint32_t),
             {split, data.end()});
  std::vector<uint32_t> words_out(data.size());
  EXPECT_EQ(rram_ctrl_data_read(0x204, words_out.size(), words_out.data()),
            kErrorOk);
  EXPECT_EQ(words_out, data);
}

TEST_F(TransferTest, ReadStopsAtFirstError) {
  constexpr size_t kMaxWords = RRAM_CTRL_CONTROL_NUM_MASK + 1;
  const std::vector<uint32_t> data = CountingWords(kMaxWords);
  ExpectRead(/*is_info=*/false, 0, data, /*error=*/true);
  std::vector<uint32_t> words_out(kMaxWords + 3);
  EXPECT_EQ(rram_ctrl_data_read(0, words_out.size(), words_out.data()),
            kErrorRramCtrlDataRead);
}

TEST_F(TransferTest, ReadErrors) {
  std::vector<uint32_t> words_out(words_.size());
  ExpectRead(/*is_info=*/false, 0x40, words_, /*error=*/true);
  EXPECT_EQ(rram_ctrl_data_read(0x40, words_.size(), words_out.data()),
            kErrorRramCtrlDataRead);

  ExpectRead(/*is_info=*/true, 0, words_, /*error=*/true);
  EXPECT_EQ(rram_ctrl_info_read(&kRramCtrlInfoPageFactoryId, 0, words_.size(),
                                words_out.data()),
            kErrorRramCtrlInfoRead);
}

TEST_F(TransferTest, ReadInfoZerosOnReadErrorNoError) {
  // The error code register must not be read if there is no error.
  ExpectRead(/*is_info=*/true, 0, words_);
  std::vector<uint32_t> words_out(words_.size());
  EXPECT_EQ(
      rram_ctrl_info_read_zeros_on_read_error(&kRramCtrlInfoPageFactoryId, 0,
                                              words_.size(), words_out.data()),
      kErrorOk);
  EXPECT_EQ(words_out, words_);
}

TEST_F(TransferTest, ReadInfoZerosOnReadErrorReadError) {
  ExpectRead(/*is_info=*/true, 0, words_, /*error=*/true);
  EXPECT_ABS_READ32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET,
                    {{RRAM_CTRL_ERR_CODE_RD_ERR_BIT, true}});
  std::vector<uint32_t> words_out(words_.size(), UINT32_MAX);
  EXPECT_EQ(
      rram_ctrl_info_read_zeros_on_read_error(&kRramCtrlInfoPageFactoryId, 0,
                                              words_.size(), words_out.data()),
      kErrorOk);
  EXPECT_THAT(words_out, Each(0));
}

TEST_F(TransferTest, ReadInfoZerosOnReadErrorOtherError) {
  ExpectRead(/*is_info=*/true, 0, words_, /*error=*/true);
  EXPECT_ABS_READ32(base_ + RRAM_CTRL_ERR_CODE_REG_OFFSET,
                    {{RRAM_CTRL_ERR_CODE_MP_ERR_BIT, true}});
  std::vector<uint32_t> words_out(words_.size());
  EXPECT_EQ(
      rram_ctrl_info_read_zeros_on_read_error(&kRramCtrlInfoPageFactoryId, 0,
                                              words_.size(), words_out.data()),
      kErrorRramCtrlInfoRead);
}

TEST_F(TransferTest, WriteDataAligned) {
  ExpectWrite(/*is_info=*/false, 0x01234560, words_);
  EXPECT_EQ(rram_ctrl_data_write(0x01234560, words_.size(), words_.data()),
            kErrorOk);
}

TEST_F(TransferTest, WriteInfoAligned) {
  for (const auto *page : RealInfoPages()) {
    SCOPED_TRACE(InfoPages().at(page));
    ExpectWrite(/*is_info=*/true,
                page->page_id * RRAM_CTRL_PARAM_BYTES_PER_PAGE + 0x20, words_);
    EXPECT_EQ(rram_ctrl_info_write(page, 0x20, words_.size(), words_.data()),
              kErrorOk);
  }
}

TEST_F(TransferTest, WriteNothing) {
  // No register access is expected.
  EXPECT_EQ(rram_ctrl_data_write(0x40, 0, words_.data()), kErrorOk);
}

TEST_F(TransferTest, WriteSplitsLongTransfers) {
  constexpr size_t kMaxWords = RRAM_CTRL_CONTROL_NUM_MASK + 1;
  const std::vector<uint32_t> data = CountingWords(kMaxWords + 4);
  const auto split = data.begin() + kMaxWords;
  ExpectWrite(/*is_info=*/false, 0x200, {data.begin(), split});
  ExpectWrite(/*is_info=*/false, 0x200 + kMaxWords * sizeof(uint32_t),
              {split, data.end()});
  EXPECT_EQ(rram_ctrl_data_write(0x200, data.size(), data.data()), kErrorOk);
}

TEST_F(TransferTest, WriteWithinOneGranule) {
  ExpectRead(/*is_info=*/false, 0x100, old_);
  ExpectWrite(/*is_info=*/false, 0x100,
              {old_[0], words_[0], words_[1], old_[3]});
  EXPECT_EQ(rram_ctrl_data_write(0x104, 2, words_.data()), kErrorOk);
}

TEST_F(TransferTest, WriteUnalignedStartAndEnd) {
  // Covers the upper half of the granule at 0x100, the two granules at 0x110
  // and 0x120, and the first word of the granule at 0x130.
  const std::vector<uint32_t> data = CountingWords(11);
  ExpectRead(/*is_info=*/false, 0x100, old_);
  ExpectWrite(/*is_info=*/false, 0x100, {old_[0], old_[1], data[0], data[1]});
  ExpectWrite(/*is_info=*/false, 0x110, {data.begin() + 2, data.begin() + 10});
  ExpectRead(/*is_info=*/false, 0x130, old_);
  ExpectWrite(/*is_info=*/false, 0x130, {data[10], old_[1], old_[2], old_[3]});
  EXPECT_EQ(rram_ctrl_data_write(0x108, data.size(), data.data()), kErrorOk);
}

TEST_F(TransferTest, WriteAlignedStartUnalignedEnd) {
  // The granule at 0x100 is fully overwritten and must not be read.
  const std::vector<uint32_t> data = CountingWords(5);
  ExpectWrite(/*is_info=*/false, 0x100, {data.begin(), data.begin() + 4});
  ExpectRead(/*is_info=*/false, 0x110, old_);
  ExpectWrite(/*is_info=*/false, 0x110, {data[4], old_[1], old_[2], old_[3]});
  EXPECT_EQ(rram_ctrl_data_write(0x100, data.size(), data.data()), kErrorOk);
}

TEST_F(TransferTest, WriteAlignedStartWithinOneGranule) {
  ExpectRead(/*is_info=*/false, 0x100, old_);
  ExpectWrite(/*is_info=*/false, 0x100,
              {words_[0], words_[1], old_[2], old_[3]});
  EXPECT_EQ(rram_ctrl_data_write(0x100, 2, words_.data()), kErrorOk);
}

TEST_F(TransferTest, WriteUnalignedStartAlignedEnd) {
  const std::vector<uint32_t> data = CountingWords(5);
  ExpectRead(/*is_info=*/false, 0x100, old_);
  ExpectWrite(/*is_info=*/false, 0x100, {old_[0], old_[1], old_[2], data[0]});
  ExpectWrite(/*is_info=*/false, 0x110, {data.begin() + 1, data.end()});
  EXPECT_EQ(rram_ctrl_data_write(0x10c, data.size(), data.data()), kErrorOk);
}

TEST_F(TransferTest, WriteInfoUnaligned) {
  const uint32_t addr =
      kRramCtrlInfoPageOwnerSecret.page_id * RRAM_CTRL_PARAM_BYTES_PER_PAGE;
  ExpectRead(/*is_info=*/true, addr, old_);
  ExpectWrite(/*is_info=*/true, addr, {old_[0], old_[1], old_[2], words_[0]});
  EXPECT_EQ(rram_ctrl_info_write(&kRramCtrlInfoPageOwnerSecret, 0xc, 1,
                                 words_.data()),
            kErrorOk);
}

TEST_F(TransferTest, WriteErrors) {
  ExpectWrite(/*is_info=*/false, 0x40, words_, /*error=*/true);
  EXPECT_EQ(rram_ctrl_data_write(0x40, words_.size(), words_.data()),
            kErrorRramCtrlDataWrite);

  ExpectWrite(/*is_info=*/true, 0, words_, /*error=*/true);
  EXPECT_EQ(rram_ctrl_info_write(&kRramCtrlInfoPageFactoryId, 0, words_.size(),
                                 words_.data()),
            kErrorRramCtrlInfoWrite);
}

TEST_F(TransferTest, WriteStopsAtFirstError) {
  constexpr size_t kMaxWords = RRAM_CTRL_CONTROL_NUM_MASK + 1;
  const std::vector<uint32_t> data = CountingWords(kMaxWords + 4);
  ExpectWrite(/*is_info=*/false, 0, {data.begin(), data.begin() + kMaxWords},
              /*error=*/true);
  EXPECT_EQ(rram_ctrl_data_write(0, data.size(), data.data()),
            kErrorRramCtrlDataWrite);
}

TEST_F(TransferTest, WriteUnalignedReadError) {
  // The granule must not be written back if it could not be read.
  ExpectRead(/*is_info=*/false, 0x100, old_, /*error=*/true);
  EXPECT_EQ(rram_ctrl_data_write(0x104, 2, words_.data()),
            kErrorRramCtrlDataRead);

  ExpectRead(/*is_info=*/true, 0, old_, /*error=*/true);
  EXPECT_EQ(
      rram_ctrl_info_write(&kRramCtrlInfoPageFactoryId, 4, 2, words_.data()),
      kErrorRramCtrlInfoRead);
}

TEST_F(RramCtrlTest, ExecSet) {
  EXPECT_SEC_WRITE32(base_ + RRAM_CTRL_EXEC_REG_OFFSET, UINT32_MAX);
  rram_ctrl_exec_set(UINT32_MAX);
}

struct PermsSetCase {
  /**
   * Access permissions to set.
   */
  rram_ctrl_perms_t perms;
  /**
   * Expected value to be read from the info config register.
   */
  uint32_t info_read_val;
  /**
   * Expected value to be written to the info config register.
   */
  uint32_t info_write_val;
  /**
   * Expected value to be read from the default region register.
   */
  uint32_t data_read_val;
  /**
   * Expected value to be written to the default region register.
   */
  uint32_t data_write_val;
};

class PermsSetTest : public RramCtrlTest,
                     public testing::WithParamInterface<PermsSetCase> {};

TEST_P(PermsSetTest, InfoPermsSet) {
  for (const auto *page : RealInfoPages()) {
    SCOPED_TRACE(InfoPages().at(page));
    EXPECT_SEC_READ32(base_ + InfoCfgOffset(page), GetParam().info_read_val);
    EXPECT_SEC_WRITE32(base_ + InfoCfgOffset(page), GetParam().info_write_val);
    rram_ctrl_info_perms_set(page, GetParam().perms);
  }
}

TEST_P(PermsSetTest, DataDefaultPermsSet) {
  EXPECT_SEC_READ32(base_ + RRAM_CTRL_DEFAULT_REGION_REG_OFFSET,
                    GetParam().data_read_val);
  EXPECT_SEC_WRITE32(base_ + RRAM_CTRL_DEFAULT_REGION_REG_OFFSET,
                     GetParam().data_write_val);
  rram_ctrl_data_default_perms_set(GetParam().perms);
}

INSTANTIATE_TEST_SUITE_P(
    AllCases, PermsSetTest,
    testing::Values(
        // Read.
        PermsSetCase{
            .perms = {.read = kMultiBitBool4True, .write = kMultiBitBool4False},
            .info_read_val = 0x99999,
            .info_write_val = 0x99966,
            .data_read_val = 0x9999,
            .data_write_val = 0x9996,
        },
        PermsSetCase{
            .perms = {.read = kMultiBitBool4True, .write = kMultiBitBool4False},
            .info_read_val = 0x66666,
            .info_write_val = 0x66966,
            .data_read_val = 0x6666,
            .data_write_val = 0x6696,
        },
        // Write.
        PermsSetCase{
            .perms = {.read = kMultiBitBool4False, .write = kMultiBitBool4True},
            .info_read_val = 0x99999,
            .info_write_val = 0x99696,
            .data_read_val = 0x9999,
            .data_write_val = 0x9969,
        },
        PermsSetCase{
            .perms = {.read = kMultiBitBool4False, .write = kMultiBitBool4True},
            .info_read_val = 0x66666,
            .info_write_val = 0x66696,
            .data_read_val = 0x6666,
            .data_write_val = 0x6669,
        }));

struct CfgSetCase {
  /**
   * Configuration settings to set.
   */
  rram_ctrl_cfg_t cfg;
  /**
   * Expected value to be read from the info config register.
   */
  uint32_t info_read_val;
  /**
   * Expected value to be written to the info config register.
   */
  uint32_t info_write_val;
  /**
   * Expected value to be read from the default region register.
   */
  uint32_t data_read_val;
  /**
   * Expected value to be written to the default region register.
   */
  uint32_t data_write_val;
};

class CfgSetTest : public RramCtrlTest,
                   public testing::WithParamInterface<CfgSetCase> {};

TEST_P(CfgSetTest, InfoCfgSet) {
  for (const auto *page : RealInfoPages()) {
    SCOPED_TRACE(InfoPages().at(page));
    EXPECT_SEC_READ32(base_ + InfoCfgOffset(page), GetParam().info_read_val);
    EXPECT_SEC_WRITE32(base_ + InfoCfgOffset(page), GetParam().info_write_val);
    rram_ctrl_info_cfg_set(page, GetParam().cfg);
  }
}

TEST_P(CfgSetTest, DataDefaultCfgSet) {
  EXPECT_SEC_READ32(base_ + RRAM_CTRL_DEFAULT_REGION_REG_OFFSET,
                    GetParam().data_read_val);
  EXPECT_SEC_WRITE32(base_ + RRAM_CTRL_DEFAULT_REGION_REG_OFFSET,
                     GetParam().data_write_val);
  rram_ctrl_data_default_cfg_set(GetParam().cfg);
}

TEST_P(CfgSetTest, DataDefaultCfgGet) {
  EXPECT_SEC_READ32(base_ + RRAM_CTRL_DEFAULT_REGION_REG_OFFSET,
                    GetParam().data_write_val);
  const rram_ctrl_cfg_t cfg = rram_ctrl_data_default_cfg_get();
  EXPECT_EQ(cfg.scrambling, GetParam().cfg.scrambling);
  EXPECT_EQ(cfg.ecc, GetParam().cfg.ecc);
}

TEST_P(CfgSetTest, BootDataCfgGet) {
  EXPECT_CALL(
      otp_, read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_NVM_INFO_BOOT_DATA_CFG_OFFSET))
      .WillOnce(Return(CfgToOtp(GetParam().cfg)));
  const rram_ctrl_cfg_t cfg = rram_ctrl_boot_data_cfg_get();
  EXPECT_EQ(cfg.scrambling, GetParam().cfg.scrambling);
  EXPECT_EQ(cfg.ecc, GetParam().cfg.ecc);
}

INSTANTIATE_TEST_SUITE_P(AllCases, CfgSetTest,
                         testing::Values(
                             // Scrambling.
                             CfgSetCase{
                                 .cfg = {.scrambling = kMultiBitBool4True,
                                         .ecc = kMultiBitBool4False},
                                 .info_read_val = 0x99999,
                                 .info_write_val = 0x96996,
                                 .data_read_val = 0x9999,
                                 .data_write_val = 0x9699,
                             },
                             CfgSetCase{
                                 .cfg = {.scrambling = kMultiBitBool4True,
                                         .ecc = kMultiBitBool4False},
                                 .info_read_val = 0x66666,
                                 .info_write_val = 0x96666,
                                 .data_read_val = 0x6666,
                                 .data_write_val = 0x9666,
                             },
                             // ECC.
                             CfgSetCase{
                                 .cfg = {.scrambling = kMultiBitBool4False,
                                         .ecc = kMultiBitBool4True},
                                 .info_read_val = 0x99999,
                                 .info_write_val = 0x69996,
                                 .data_read_val = 0x9999,
                                 .data_write_val = 0x6999,
                             },
                             CfgSetCase{
                                 .cfg = {.scrambling = kMultiBitBool4False,
                                         .ecc = kMultiBitBool4True},
                                 .info_read_val = 0x66666,
                                 .info_write_val = 0x69666,
                                 .data_read_val = 0x6666,
                                 .data_write_val = 0x6966,
                             },
                             // Scrambling and ECC.
                             CfgSetCase{
                                 .cfg = {.scrambling = kMultiBitBool4True,
                                         .ecc = kMultiBitBool4True},
                                 .info_read_val = 0x99999,
                                 .info_write_val = 0x66996,
                                 .data_read_val = 0x9999,
                                 .data_write_val = 0x6699,
                             }));

TEST_F(RramCtrlTest, InfoCfgLock) {
  for (const auto *page : RealInfoPages()) {
    SCOPED_TRACE(InfoPages().at(page));
    EXPECT_SEC_WRITE32(base_ + InfoRegwenOffset(page), 0);
    rram_ctrl_info_cfg_lock(page);
  }
}

TEST_F(RramCtrlTest, InfoPageLockdown) {
  for (const auto *page : RealInfoPages()) {
    SCOPED_TRACE(InfoPages().at(page));
    // The config must be cleared before it is locked.
    EXPECT_SEC_WRITE32(base_ + InfoCfgOffset(page), 0);
    EXPECT_SEC_WRITE32(base_ + InfoRegwenOffset(page), 0);
    rram_ctrl_info_page_lockdown(page);
  }
}

TEST_F(RramCtrlTest, CreatorInfoLockdown) {
  // `BootData0`, `BootData1` and `CreatorReserved0` are emulated and have no
  // info page registers to lock.
  for (const auto *page :
       {&kRramCtrlInfoPageFactoryId, &kRramCtrlInfoPageCreatorSecret,
        &kRramCtrlInfoPageOwnerSecret, &kRramCtrlInfoPageWaferAuthSecret}) {
    EXPECT_SEC_WRITE32(base_ + InfoCfgOffset(page), 0);
    EXPECT_SEC_WRITE32(base_ + InfoRegwenOffset(page), 0);
  }
  nvm_ctrl_creator_info_pages_lockdown();
}

TEST_F(RramCtrlTest, CertInfoCreatorCfg) {
  const uint32_t cfg_addr =
      base_ + InfoCfgOffset(&kRramCtrlInfoPageAttestationKeySeeds);
  EXPECT_SEC_READ32(cfg_addr, RRAM_CTRL_INFO_PAGE_CFG_0_REG_RESVAL);
  EXPECT_SEC_WRITE32(cfg_addr, 0x66996);
  EXPECT_SEC_READ32(cfg_addr, 0x66996);
  EXPECT_SEC_WRITE32(cfg_addr, 0x66666);
  nvm_ctrl_cert_info_page_creator_cfg(kNvmInfoPageAttestationKeySeeds);

  // `DiceCerts` is emulated, so no register access is expected.
  nvm_ctrl_cert_info_page_creator_cfg(kNvmInfoPageDiceCerts);
}

TEST_F(RramCtrlTest, CertInfoOwnerRestrict) {
  const auto *page = &kRramCtrlInfoPageAttestationKeySeeds;
  EXPECT_SEC_READ32(base_ + InfoCfgOffset(page), 0x66666);
  EXPECT_SEC_WRITE32(base_ + InfoCfgOffset(page), 0x66966);
  EXPECT_SEC_WRITE32(base_ + InfoRegwenOffset(page), 0);
  nvm_ctrl_cert_info_page_owner_restrict(kNvmInfoPageAttestationKeySeeds);

  // `DiceCerts` is emulated, so no register access is expected.
  nvm_ctrl_cert_info_page_owner_restrict(kNvmInfoPageDiceCerts);
}

class RramCtrlDeathTest : public RramCtrlTest {};

TEST_F(RramCtrlDeathTest, EmulatedInfoPage) {
  // Emulated pages live in the data partition.
  // Using their page index on the info partition would hit an unrelated page.
  const rram_ctrl_info_page_t *page = &kRramCtrlInfoPageBootData0;
  uint32_t word = 0;
  EXPECT_DEATH(OT_DISCARD(rram_ctrl_info_read(page, 0, 1, &word)), "emulated");
  EXPECT_DEATH(OT_DISCARD(rram_ctrl_info_write(page, 0, 1, &word)), "emulated");
  EXPECT_DEATH(rram_ctrl_info_perms_set(page, {}), "emulated");
  EXPECT_DEATH(rram_ctrl_info_cfg_set(page, {}), "emulated");
  EXPECT_DEATH(rram_ctrl_info_cfg_lock(page), "emulated");
  EXPECT_DEATH(rram_ctrl_info_page_lockdown(page), "emulated");
}

TEST_F(RramCtrlDeathTest, DataRegionProtectBadArgs) {
  EXPECT_DEATH(rram_ctrl_data_region_protect(RRAM_CTRL_PARAM_NUM_REGIONS, 0, 1,
                                             {}, {}, kHardenedBoolFalse),
               "\\(region\\)");
  // The hardware cannot express an empty region.
  EXPECT_DEATH(
      rram_ctrl_data_region_protect(0, 0, 0, {}, {}, kHardenedBoolFalse),
      "\\(num_pages\\)");
}

// Regions 8 and 9 are going to be removed, so they are not tested.
constexpr uint32_t kTestedRegions = 8;

class DataRegionProtectTest
    : public RramCtrlTest,
      public testing::WithParamInterface<
          std::tuple<uint32_t, uint32_t, uint32_t, bool, bool, bool>> {
 public:
  /// Return a human-readable suffix for an instance of this parameterized test.
  static std::string HumanReadableTestNameSuffix(
      const testing::TestParamInfo<ParamType> info) {
    return absl::StrCat("RegionIndex", std::get<0>(info.param),  //
                        "_PageOffset", std::get<1>(info.param),  //
                        "_NumPages", std::get<2>(info.param),    //
                        "_Read", std::get<3>(info.param),        //
                        "_Write", std::get<4>(info.param),       //
                        "_Lock", std::get<5>(info.param));
  }

 protected:
  static constexpr std::array<uint32_t, kTestedRegions> kRegionOffsets = {
      RRAM_CTRL_MP_REGION_0_REG_OFFSET, RRAM_CTRL_MP_REGION_1_REG_OFFSET,
      RRAM_CTRL_MP_REGION_2_REG_OFFSET, RRAM_CTRL_MP_REGION_3_REG_OFFSET,
      RRAM_CTRL_MP_REGION_4_REG_OFFSET, RRAM_CTRL_MP_REGION_5_REG_OFFSET,
      RRAM_CTRL_MP_REGION_6_REG_OFFSET, RRAM_CTRL_MP_REGION_7_REG_OFFSET,
  };
  static constexpr std::array<uint32_t, kTestedRegions> kRegionCfgOffsets = {
      RRAM_CTRL_MP_REGION_CFG_0_REG_OFFSET,
      RRAM_CTRL_MP_REGION_CFG_1_REG_OFFSET,
      RRAM_CTRL_MP_REGION_CFG_2_REG_OFFSET,
      RRAM_CTRL_MP_REGION_CFG_3_REG_OFFSET,
      RRAM_CTRL_MP_REGION_CFG_4_REG_OFFSET,
      RRAM_CTRL_MP_REGION_CFG_5_REG_OFFSET,
      RRAM_CTRL_MP_REGION_CFG_6_REG_OFFSET,
      RRAM_CTRL_MP_REGION_CFG_7_REG_OFFSET,
  };
  static constexpr std::array<uint32_t, kTestedRegions> kRegionRegwenOffsets = {
      RRAM_CTRL_REGION_CFG_REGWEN_0_REG_OFFSET,
      RRAM_CTRL_REGION_CFG_REGWEN_1_REG_OFFSET,
      RRAM_CTRL_REGION_CFG_REGWEN_2_REG_OFFSET,
      RRAM_CTRL_REGION_CFG_REGWEN_3_REG_OFFSET,
      RRAM_CTRL_REGION_CFG_REGWEN_4_REG_OFFSET,
      RRAM_CTRL_REGION_CFG_REGWEN_5_REG_OFFSET,
      RRAM_CTRL_REGION_CFG_REGWEN_6_REG_OFFSET,
      RRAM_CTRL_REGION_CFG_REGWEN_7_REG_OFFSET,
  };
};

TEST_P(DataRegionProtectTest, ProtectRegion) {
  const auto [region, page_offset, num_pages, read, write, lock] = GetParam();
  const multi_bit_bool_t read_en =
      read ? kMultiBitBool4True : kMultiBitBool4False;
  const multi_bit_bool_t write_en =
      write ? kMultiBitBool4True : kMultiBitBool4False;

  // The region is disabled while its bounds are updated.
  EXPECT_ABS_WRITE32(base_ + kRegionCfgOffsets[region],
                     RRAM_CTRL_MP_REGION_CFG_0_REG_RESVAL);
  // The hardware includes the page at `BASE + SIZE` in the region.
  EXPECT_SEC_WRITE32(base_ + kRegionOffsets[region],
                     ((num_pages - 1) << 12) | page_offset);
  // Use different values for scrambling and ECC to detect swapped fields.
  EXPECT_SEC_WRITE32(
      base_ + kRegionCfgOffsets[region],
      {
          {RRAM_CTRL_MP_REGION_CFG_0_EN_0_OFFSET, kMultiBitBool4True},
          {RRAM_CTRL_MP_REGION_CFG_0_RD_EN_0_OFFSET, read_en},
          {RRAM_CTRL_MP_REGION_CFG_0_WR_EN_0_OFFSET, write_en},
          {RRAM_CTRL_MP_REGION_CFG_0_SCRAMBLE_EN_0_OFFSET, kMultiBitBool4True},
          {RRAM_CTRL_MP_REGION_CFG_0_ECC_EN_0_OFFSET, kMultiBitBool4False},
      });
  if (lock) {
    EXPECT_SEC_WRITE32(base_ + kRegionRegwenOffsets[region], 0);
  }

  rram_ctrl_data_region_protect(
      region, page_offset, num_pages,
      rram_ctrl_perms_t{.read = read_en, .write = write_en},
      rram_ctrl_cfg_t{.scrambling = kMultiBitBool4True,
                      .ecc = kMultiBitBool4False},
      lock ? kHardenedBoolTrue : kHardenedBoolFalse);
}

INSTANTIATE_TEST_SUITE_P(
    AllCases, DataRegionProtectTest,
    testing::Combine(testing::Range<uint32_t>(0, kTestedRegions),
                     testing::Values(0, 1, 42, 2048),  // Page offset
                     testing::Values(1, 2, 64, 2048),  // Number of pages
                     testing::Bool(),                  // Read
                     testing::Bool(),                  // Write
                     testing::Bool()                   // Lock
                     ),
    DataRegionProtectTest::HumanReadableTestNameSuffix);

TEST(RramCtrl, PermissionBits) {
  const rram_ctrl_perms_t perms = {.read = 1, .write = 2};
  uint32_t raw;
  static_assert(sizeof(raw) == sizeof(perms), "Unexpected size");
  std::memcpy(&raw, &perms, sizeof(raw));
  EXPECT_EQ(bitfield_field32_read(raw, RRAM_CTRL_MP_REGION_CFG_0_RD_EN_0_FIELD),
            1);
  EXPECT_EQ(bitfield_field32_read(raw, RRAM_CTRL_MP_REGION_CFG_0_WR_EN_0_FIELD),
            2);
}

TEST(RramCtrl, ConfigurationBits) {
  const rram_ctrl_cfg_t cfg = {.scrambling = 1, .ecc = 2};
  uint32_t raw;
  static_assert(sizeof(raw) == sizeof(cfg), "Unexpected size");
  std::memcpy(&raw, &cfg, sizeof(raw));
  EXPECT_EQ(
      bitfield_field32_read(raw, RRAM_CTRL_MP_REGION_CFG_0_SCRAMBLE_EN_0_FIELD),
      1);
  EXPECT_EQ(
      bitfield_field32_read(raw, RRAM_CTRL_MP_REGION_CFG_0_ECC_EN_0_FIELD), 2);
}

}  // namespace
}  // namespace rram_ctrl_unittest
