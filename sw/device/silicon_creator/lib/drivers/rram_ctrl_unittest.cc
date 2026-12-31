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

TEST_F(RramCtrlTest, ExecSet) {
  EXPECT_SEC_WRITE32(base_ + RRAM_CTRL_EXEC_REG_OFFSET, UINT32_MAX);
  rram_ctrl_exec_set(UINT32_MAX);
}

}  // namespace
}  // namespace rram_ctrl_unittest
