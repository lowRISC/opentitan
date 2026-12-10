// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/drivers/ast.h"

#include <array>
#include <map>

#include "gtest/gtest.h"
#include "hw/top_earlgrey/ip/ast/data/ast_trim.h"
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/mock_abs_mmio.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/silicon_creator/lib/base/mock_csr.h"
#include "sw/device/silicon_creator/lib/base/mock_sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/mock_otp.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "ast_regs.h"
#include "clkmgr_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"
#include "otp_ctrl_regs.h"
#include "sensor_ctrl_regs.h"

namespace ast_unittest {
namespace {
using ::testing::_;
using ::testing::DoAll;
using ::testing::Return;
using ::testing::SetArrayArgument;
using ::testing::ValuesIn;

class AstTest : public rom_test::RomTest {
 protected:
  /**
   * Sets up expectations to read the STATUS register of sensor_ctrl twice.
   *
   * @param done1 Value of the AST_INIT_DONE bit for the first read.
   * @param done2 Value of the AST_INIT_DONE bit for the second read.
   *
   */
  void ExpectStatusRead(bool done1, bool done2) {
    EXPECT_ABS_READ32(base_ + SENSOR_CTRL_STATUS_REG_OFFSET,
                      {{SENSOR_CTRL_STATUS_AST_INIT_DONE_BIT, done1}});
    EXPECT_ABS_READ32(base_ + SENSOR_CTRL_STATUS_REG_OFFSET,
                      {{SENSOR_CTRL_STATUS_AST_INIT_DONE_BIT, done2}});
  }

  /**
   * Sets up an expectation to read the AST_INIT_EN OTP item.
   *
   * @param val Value to return;
   */
  void ExpectOtpRead(multi_bit_bool_t val) {
    EXPECT_CALL(otp_, read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_INIT_EN_OFFSET))
        .WillOnce(Return(val));
  }

  uint32_t base_ = TOP_EARLGREY_SENSOR_CTRL_AON_BASE_ADDR;
  rom_test::MockAbsMmio mmio_;
  rom_test::MockOtp otp_;
  rom_test::MockSecMmio sec_mmio_;
  mock_csr::MockCsr csr_;
};

TEST_F(AstTest, InitDoneTrue) {
  ExpectStatusRead(true, true);

  EXPECT_EQ(ast_init_done(), kHardenedBoolTrue);
}

TEST_F(AstTest, InitDoneFalse) {
  ExpectStatusRead(false, false);

  EXPECT_EQ(ast_init_done(), kHardenedBoolFalse);

  ExpectStatusRead(true, false);

  EXPECT_EQ(ast_init_done(), kHardenedBoolFalse);

  ExpectStatusRead(false, true);

  EXPECT_EQ(ast_init_done(), kHardenedBoolFalse);
}

class AstLcStateTest : public AstTest,
                       public testing::WithParamInterface<lifecycle_state_t> {};

constexpr std::array<lifecycle_state_t, 2> kLcStatesWithoutCheck{
    kLcStateTest,
    kLcStateRma,
};

class AstLcStatesWithoutCheckTest : public AstLcStateTest {};

TEST_P(AstLcStatesWithoutCheckTest, CheckLcSkip) {
  EXPECT_EQ(ast_check(GetParam()), kErrorOk);
}

INSTANTIATE_TEST_SUITE_P(LcStatesWithoutCheck, AstLcStatesWithoutCheckTest,
                         ValuesIn(kLcStatesWithoutCheck));

constexpr std::array<lifecycle_state_t, 3> kLcStatesWithCheck{
    kLcStateDev,
    kLcStateProd,
    kLcStateProdEnd,
};

class AstLcStatesWithCheckTest : public AstLcStateTest {};

TEST_P(AstLcStatesWithCheckTest, CheckOtpSkip) {
  ExpectOtpRead(kMultiBitBool4False);

  EXPECT_EQ(ast_check(GetParam()), kErrorOk);
}

TEST_P(AstLcStatesWithCheckTest, CheckTimeout) {
  ExpectOtpRead(kMultiBitBool4True);
  EXPECT_CSR_WRITE(CSR_REG_MCYCLE, 0);
  EXPECT_CSR_READ(CSR_REG_MCYCLE, 100);
  ExpectStatusRead(false, false);
  EXPECT_CSR_READ(CSR_REG_MCYCLE, kAstCheckPollCpuCycles);
  ExpectStatusRead(false, false);

  EXPECT_EQ(ast_check(GetParam()), kErrorAstInitNotDone);
}

TEST_P(AstLcStatesWithCheckTest, CheckSuccess) {
  ExpectOtpRead(kMultiBitBool4True);
  EXPECT_CSR_WRITE(CSR_REG_MCYCLE, 0);
  EXPECT_CSR_READ(CSR_REG_MCYCLE, 100);
  ExpectStatusRead(false, false);
  EXPECT_CSR_READ(CSR_REG_MCYCLE, kAstCheckPollCpuCycles);
  ExpectStatusRead(true, true);

  EXPECT_EQ(ast_check(GetParam()), kErrorOk);
}

INSTANTIATE_TEST_SUITE_P(LcStatesWithCheck, AstLcStatesWithCheckTest,
                         ValuesIn(kLcStatesWithCheck));

#ifndef AST_TRIM_FINAL_WRITE_REG_OFFSET
// The tests below follow the register map of this top, which has no register
// for the final write of the AST configuration map.

class AstTrimApplyTest : public AstTest {
 protected:
  static constexpr size_t kAstCfgWords =
      OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_SIZE / sizeof(uint32_t);
  static constexpr size_t kPatchWords = 7;

  struct Field {
    uint8_t otp_word;
    uint8_t reg_idx;
    uint8_t src_lsb;
    uint8_t dst_lsb;
    uint8_t width;
    uint8_t group;
  };

  /** Address of AST REGAn. */
  static uint32_t Rega(uint32_t n) {
    return TOP_EARLGREY_AST_BASE_ADDR + n * sizeof(uint32_t);
  }

  /** Expects the OTP read of CREATOR_SW_CFG_AST_CFG. */
  void ExpectAstCfgRead() {
    EXPECT_CALL(otp_, read(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET, _,
                           kAstCfgWords))
        .WillOnce(SetArrayArgument<1>(ast_cfg_.begin(), ast_cfg_.end()));
  }

  /** Expects the OTP read of the generic patch table. */
  void ExpectPatchRead() {
    EXPECT_CALL(otp_, read(OTP_CTRL_PARAM_CREATOR_SW_CFG_RESERVED_OFFSET, _,
                           kPatchWords))
        .WillOnce(SetArrayArgument<1>(patch_.begin(), patch_.end()));
  }

  /** Expects one settling wait that ends at the first `mcycle` read. */
  void ExpectSettle() {
    EXPECT_CSR_WRITE(CSR_REG_MCYCLE, 0);
    EXPECT_CSR_READ(CSR_REG_MCYCLE, UINT32_MAX);
  }

  /** Expects one register read-modify-write through sec_mmio. */
  void ExpectTrimRmw(uint32_t n, uint32_t read, uint32_t write) {
    EXPECT_ABS_READ32(Rega(n), read);
    EXPECT_SEC_WRITE32(Rega(n), write);
  }

  /** Expects the jittery clock to be enabled and locked. */
  void ExpectJitterEnable() {
    EXPECT_ABS_WRITE32(
        TOP_EARLGREY_CLKMGR_AON_BASE_ADDR + CLKMGR_JITTER_ENABLE_REG_OFFSET,
        kMultiBitBool4True);
#ifdef CLKMGR_JITTER_REGWEN_REG_OFFSET
    EXPECT_ABS_WRITE32(
        TOP_EARLGREY_CLKMGR_AON_BASE_ADDR + CLKMGR_JITTER_REGWEN_REG_OFFSET, 0);
#endif
  }

  /**
   * Expects the comparison with OTP: OTP is read again, then the register of
   * every valid-group field is read, early fields first.
   *
   * @param regs Value returned for each REGAn read.
   */
  void ExpectVerify(const std::map<uint32_t, uint32_t> &regs) {
    ExpectAstCfgRead();
    uint32_t valid = ast_cfg_[AST_TRIM_GROUP_VALID_WORD];
    auto expect_reads = [&](const Field *fields, size_t count) {
      for (size_t i = 0; i < count; ++i) {
        if ((valid >> fields[i].group) & 1) {
          EXPECT_ABS_READ32(Rega(fields[i].reg_idx),
                            regs.at(fields[i].reg_idx));
        }
      }
    };
    expect_reads(kEarlyFields.data(), kEarlyFields.size());
    expect_reads(kFields.data(), kFields.size());
  }

  static constexpr std::array<Field, AST_TRIM_EARLY_FIELD_COUNT> kEarlyFields{
      {AST_TRIM_EARLY_FIELDS}};
  static constexpr std::array<Field, AST_TRIM_FIELD_COUNT> kFields{
      {AST_TRIM_FIELDS}};

  std::array<uint32_t, kAstCfgWords> ast_cfg_{};
  std::array<uint32_t, kPatchWords> patch_{};
};

TEST_F(AstTrimApplyTest, AllGroupsInvalid) {
  // Every register of the map is written back unchanged, in phase order, so
  // the sec_mmio write count does not depend on OTP. No field is compared
  // and no patch entry is applied.
  testing::InSequence seq;
  ExpectAstCfgRead();
  ExpectTrimRmw(15, 0x15, 0x15);
  ExpectSettle();
  ExpectTrimRmw(16, 0x16, 0x16);
  ExpectTrimRmw(19, 0x19, 0x19);
  ExpectSettle();
  ExpectTrimRmw(15, 0x15, 0x15);
  ExpectTrimRmw(0, 0x00, 0x00);
  ExpectTrimRmw(1, 0x01, 0x01);
  ExpectSettle();
  EXPECT_CALL(otp_, read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_JITTER_EN_OFFSET))
      .WillOnce(Return(kMultiBitBool4False));
  for (uint32_t n : {2, 10, 11, 15, 25, 26, 27, 29}) {
    ExpectTrimRmw(n, n, n);
  }
  ExpectVerify({});
  ExpectPatchRead();
  EXPECT_ABS_WRITE32(TOP_EARLGREY_AST_BASE_ADDR + AST_REGAL_REG_OFFSET, 0);
  ExpectSettle();

  EXPECT_EQ(ast_trim_apply(), kErrorOk);
}

class AstTrimFieldsTest : public AstTrimApplyTest {
 protected:
  void SetUp() override {
    ast_cfg_[28] = 0x0007006b;
    ast_cfg_[29] = 0x15aa01ed;
    ast_cfg_[30] = 0x000003ff;
    ast_cfg_[31] = 0x12345678;
    ast_cfg_[32] = 0x00abcdef;
    ast_cfg_[33] = 0x00fedcba;
    // Groups 7, 12, 13 and 16 of the map, and the four patch entries.
    ast_cfg_[AST_TRIM_GROUP_VALID_WORD] = (1u << 7) | (1u << 12) | (1u << 13) |
                                          (1u << 16) |
                                          (0xfu << AST_TRIM_PATCH_FIRST_GROUP);
  }

  /** Expects the phases with the fields above and an enabled jitter. */
  void ExpectPhases() {
    ExpectAstCfgRead();
    ExpectTrimRmw(15, 0x55555555, 0x5555556d);
    ExpectSettle();
    // REGA16 (group 17) is unchanged.
    ExpectTrimRmw(16, 0x4a4a4a4a, 0x4a4a4a4a);
    ExpectTrimRmw(19, 0x49494949, 0x49494af9);
    ExpectSettle();
    // The REGA0 field of group 8 is unchanged.
    ExpectTrimRmw(15, 0x5555556d, 0x5555556d);
    ExpectTrimRmw(0, 0x5a5a5a5a, 0xfe5a5bda);
    ExpectTrimRmw(1, 0x5b5b5b5b, 0x5b5b5b5b);
    ExpectSettle();
    // Blank JITTER_EN is not kMultiBitBool4False: the jittery clock is enabled.
    EXPECT_CALL(otp_, read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_JITTER_EN_OFFSET))
        .WillOnce(Return(0));
    ExpectJitterEnable();
    // The REGA26 field of group 14 is unchanged.
    ExpectTrimRmw(2, 0x58585858, 0x58585858);
    ExpectTrimRmw(10, 0x50505050, 0x50505050);
    ExpectTrimRmw(11, 0x51515151, 0x51515151);
    ExpectTrimRmw(15, 0x5555556d, 0x5555556d);
    ExpectTrimRmw(25, 0x43434343, 0x48d159e3);
    ExpectTrimRmw(26, 0x40404040, 0x415e6f78);
    ExpectTrimRmw(27, 0x41414141, 0x41414141);
    ExpectTrimRmw(29, 0x47474747, 0x47fedcba);
  }

  std::map<uint32_t, uint32_t> applied_ = {
      {0, 0xfe5a5bda},  {15, 0x5555556d}, {19, 0x49494af9},
      {25, 0x48d159e3}, {26, 0x415e6f78}, {29, 0x47fedcba},
  };
};

TEST_F(AstTrimFieldsTest, FieldsJitterAndPatch) {
  // Patch entries: 0 -> REGA25[1:0] (a register of the map), 1 -> REGA23
  // (denied), 2 -> REGA5[15:8] (not in the map), 3 -> REGA38 (not a REGAn
  // here).
  patch_ = {0x26051719, 0x00080000, 0x04080402, 2, 0xf, 0xab, 1};

  testing::InSequence seq;
  ExpectPhases();
  ExpectVerify(applied_);
  ExpectPatchRead();
  // Entry 0 patches a register of the map: its new value is checked by
  // sec_mmio.
  EXPECT_ABS_READ32(Rega(25), 0x48d159e3);
  EXPECT_ABS_WRITE32(Rega(25), 0x48d159e2);
  EXPECT_SEC_READ32(Rega(25), 0x48d159e2);
  // Entry 2 patches another register without sec_mmio.
  EXPECT_ABS_READ32(Rega(5), 0x5f5f5f5f);
  EXPECT_ABS_WRITE32(Rega(5), 0x5f5fab5f);
  EXPECT_ABS_WRITE32(TOP_EARLGREY_AST_BASE_ADDR + AST_REGAL_REG_OFFSET, 0);
  ExpectSettle();

  EXPECT_EQ(ast_trim_apply(), kErrorOk);
}

TEST_F(AstTrimFieldsTest, Mismatch) {
  // One bit of a REGA25 field reads back different from OTP: the function
  // fails before the patch entries and before REGAL, so AST_INIT_DONE stays
  // clear.
  testing::InSequence seq;
  ExpectPhases();
  applied_[25] ^= 1u << 4;
  ExpectVerify(applied_);

  EXPECT_EQ(ast_trim_apply(), kErrorAstTrimMismatch);
}

TEST_F(AstTrimFieldsTest, EarlyFieldMismatch) {
  // The early fields were not written: the comparison fails.
  ast_cfg_[AST_TRIM_EARLY_OTP_WORD] = 0xffffffff;
  ast_cfg_[AST_TRIM_GROUP_VALID_WORD] |= 1u << AST_TRIM_EARLY_GROUP;
  applied_[AST_TRIM_EARLY_REG_IDX] = 0;

  testing::InSequence seq;
  ExpectPhases();
  ExpectVerify(applied_);

  EXPECT_EQ(ast_trim_apply(), kErrorAstTrimMismatch);
}
#endif  // AST_TRIM_FINAL_WRITE_REG_OFFSET

}  // namespace
}  // namespace ast_unittest
