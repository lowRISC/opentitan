// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/drivers/ast.h"

#include <array>
#include <map>
#include <vector>

#include "gtest/gtest.h"
#include "hw/top_earlgrey/ip/ast/data/ast_trim.h"
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/mock_abs_mmio.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/silicon_creator/lib/base/mock_csr.h"
#include "sw/device/silicon_creator/lib/base/mock_sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/mock_otp.h"
#include "sw/device/silicon_creator/lib/drivers/mock_rnd.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "ast_regs.h"
#include "clkmgr_regs.h"
#include "entropy_src_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"
#include "otp_ctrl_regs.h"
#include "sensor_ctrl_regs.h"

// Tops that split the AST into several bus windows name the register window
// TOP_EARLGREY_AST_CORE_BASE_ADDR, as in ast.c.
#ifndef TOP_EARLGREY_AST_CORE_BASE_ADDR
#define TOP_EARLGREY_AST_CORE_BASE_ADDR TOP_EARLGREY_AST_BASE_ADDR
#endif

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

  /** Expects the read of the SKU word in CREATOR_SW_CFG_RESERVED, as given. */
  void ExpectSkuWord(uint32_t word) {
    EXPECT_CALL(otp_, read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_RESERVED_OFFSET +
                             AST_TRIM_SKU_WORD * sizeof(uint32_t)))
        .WillOnce(Return(word));
  }

  /**
   * Expects the read of entropy_src CONF, with `rng_fips` in its RNG_FIPS
   * field and all other bits set.
   */
  void ExpectConfRead(uint32_t rng_fips) {
    constexpr uint32_t kMask = ENTROPY_SRC_CONF_RNG_FIPS_MASK
                               << ENTROPY_SRC_CONF_RNG_FIPS_OFFSET;
    EXPECT_ABS_READ32(
        TOP_EARLGREY_ENTROPY_SRC_BASE_ADDR + ENTROPY_SRC_CONF_REG_OFFSET,
        ~kMask | (rng_fips << ENTROPY_SRC_CONF_RNG_FIPS_OFFSET));
  }

  /**
   * Expects the read of the AST_INIT_EN OTP item, then the check of
   * entropy_src CONF.RNG_FIPS that follows it in `ast_check()`. If `val` is
   * kMultiBitBool4True, the SKU word is read, and its RNG_FIPS field is
   * `sku_rng_fips`. CONF.RNG_FIPS holds the value that rom_start.S selects.
   *
   * @param val Value of AST_INIT_EN.
   * @param sku_rng_fips Value of the RNG_FIPS field of the SKU word.
   */
  void ExpectOtpRead(multi_bit_bool_t val, uint32_t sku_rng_fips = 0) {
    EXPECT_CALL(otp_, read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_INIT_EN_OFFSET))
        .WillOnce(Return(val));
    bool fips = false;
    if (val == kMultiBitBool4True) {
      ExpectSkuWord(sku_rng_fips << AST_TRIM_RNG_FIPS_SHIFT);
      fips = sku_rng_fips == kMultiBitBool4True;
    }
    ExpectConfRead(fips ? kMultiBitBool4True : kMultiBitBool4False);
  }

  /** Expects the read of the group valid word of CREATOR_SW_CFG_AST_CFG. */
  void ExpectValidWord(uint32_t word) {
    EXPECT_CALL(otp_, read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET +
                             AST_TRIM_GROUP_VALID_WORD * sizeof(uint32_t)))
        .WillOnce(Return(word));
  }

  /**
   * Expects the register sequences to be skipped: the SKU word, which must not
   * enable them, is read; then, if its enable field is 0 (not programmed),
   * the group valid word; then the SKU word again.
   */
  void ExpectSeqSkipped(uint32_t sku_word, uint32_t valid_word = 0) {
    ExpectSkuWord(sku_word);
    if (((sku_word >> AST_SEQ_ENABLE_SHIFT) & 0xf) == 0) {
      ExpectValidWord(valid_word);
    }
    ExpectSkuWord(sku_word);
  }

  /**
   * Expects the apply sequence of `ast_trim_apply()` to be skipped, on tops
   * with the sequence windows; `word` must not enable the sequences. The
   * sequences themselves are tested by AstSeqTest.
   */
  void ExpectApplySeqSkipped(uint32_t word) {
#if defined(AST_SEQ_ENABLED) && AST_SEQ_APPLY_COUNT > 0
    ExpectSeqSkipped(word);
#else
    (void)word;
#endif
  }

  /**
   * Expects the reads of `ast_check()` before it polls AST_INIT_DONE, with
   * the sequences not enabled. On tops with a final write, its register is
   * read back: with the sequence windows, the SKU word is read first and the
   * register keeps its reset value. Otherwise the bits of the final write are
   * set in the reset value.
   */
  void ExpectFinalWriteCheck() {
#ifdef AST_TRIM_FINAL_WRITE_REG_OFFSET
#ifdef AST_SEQ_ENABLED
    ExpectSkuWord(0);
    EXPECT_ABS_READ32(
        TOP_EARLGREY_AST_CORE_BASE_ADDR + AST_TRIM_FINAL_WRITE_REG_OFFSET,
        AST_TRIM_FINAL_WRITE_RESVAL);
#else
    EXPECT_ABS_READ32(
        TOP_EARLGREY_AST_CORE_BASE_ADDR + AST_TRIM_FINAL_WRITE_REG_OFFSET,
        AST_TRIM_FINAL_WRITE_RESVAL | AST_TRIM_FINAL_WRITE_VALUE);
#endif
#endif
  }

  /**
   * Expects the check sequence of `ast_check()` to be skipped, with a SKU
   * word of 0 and no valid group. Tops without the sequence windows check the
   * enable field in the same way.
   */
  void ExpectCheckSeqSkipped() {
#if !defined(AST_SEQ_ENABLED) || AST_SEQ_CHECK_COUNT > 0
    ExpectSeqSkipped(0);
#endif
  }

  /**
   * Expects `ast_check()` to poll AST_INIT_DONE twice; the second read finds
   * it set.
   */
  void ExpectInitDonePoll() {
    EXPECT_CSR_WRITE(CSR_REG_MCYCLE, 0);
    EXPECT_CSR_READ(CSR_REG_MCYCLE, 100);
    ExpectStatusRead(false, false);
    EXPECT_CSR_READ(CSR_REG_MCYCLE, kAstCheckPollCpuCycles);
    ExpectStatusRead(true, true);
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
  testing::InSequence seq;
  ExpectOtpRead(kMultiBitBool4False);

  EXPECT_EQ(ast_check(GetParam()), kErrorOk);
}

TEST_P(AstLcStatesWithCheckTest, CheckRngFips) {
  // kMultiBitBool4True in the RNG_FIPS field of the SKU word selects
  // kMultiBitBool4True for CONF.RNG_FIPS; any other value, and an AST_INIT_EN
  // that is not kMultiBitBool4True, selects kMultiBitBool4False.
  for (uint32_t sku : {static_cast<uint32_t>(kMultiBitBool4True),
                       static_cast<uint32_t>(kMultiBitBool4False), 0u, 0x5u}) {
    testing::InSequence seq;
    ExpectOtpRead(kMultiBitBool4True, sku);
    ExpectFinalWriteCheck();
    ExpectInitDonePoll();
    ExpectCheckSeqSkipped();

    EXPECT_EQ(ast_check(GetParam()), kErrorOk);
  }
}

TEST_P(AstLcStatesWithCheckTest, CheckRngFipsMismatch) {
  // CONF.RNG_FIPS does not hold the value that rom_start.S selects: the check
  // fails before anything else is checked, also with AST initialization
  // disabled.
  struct Case {
    uint32_t en;
    uint32_t sku;
    uint32_t conf;
  };
  for (const Case &c : {
           Case{kMultiBitBool4True, kMultiBitBool4True, kMultiBitBool4False},
           Case{kMultiBitBool4True, kMultiBitBool4False, kMultiBitBool4True},
           Case{kMultiBitBool4True, 0, kMultiBitBool4True},
           Case{kMultiBitBool4True, kMultiBitBool4True, 0},
           Case{kMultiBitBool4False, 0, kMultiBitBool4True},
           Case{0, kMultiBitBool4True, kMultiBitBool4True},
       }) {
    testing::InSequence seq;
    EXPECT_CALL(otp_, read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_INIT_EN_OFFSET))
        .WillOnce(Return(c.en));
    if (c.en == kMultiBitBool4True) {
      ExpectSkuWord(c.sku << AST_TRIM_RNG_FIPS_SHIFT);
    }
    ExpectConfRead(c.conf);

    EXPECT_EQ(ast_check(GetParam()), kErrorAstTrimMismatch);
  }
}

TEST_P(AstLcStatesWithCheckTest, CheckTimeout) {
  testing::InSequence seq;
  ExpectOtpRead(kMultiBitBool4True);
  ExpectFinalWriteCheck();
  EXPECT_CSR_WRITE(CSR_REG_MCYCLE, 0);
  EXPECT_CSR_READ(CSR_REG_MCYCLE, 100);
  ExpectStatusRead(false, false);
  EXPECT_CSR_READ(CSR_REG_MCYCLE, kAstCheckPollCpuCycles);
  ExpectStatusRead(false, false);

  EXPECT_EQ(ast_check(GetParam()), kErrorAstInitNotDone);
}

TEST_P(AstLcStatesWithCheckTest, CheckSuccess) {
  testing::InSequence seq;
  ExpectOtpRead(kMultiBitBool4True);
  ExpectFinalWriteCheck();
  ExpectInitDonePoll();
  ExpectCheckSeqSkipped();

  EXPECT_EQ(ast_check(GetParam()), kErrorOk);
}

#ifndef AST_SEQ_ENABLED
TEST_P(AstLcStatesWithCheckTest, CheckSeqEnabledWithoutWindows) {
  // This top cannot run the register sequences, so an OTP image that enables
  // them is an error, and so is 0 (not programmed) in a chip that holds values
  // for their blocks.
  {
    testing::InSequence seq;
    ExpectOtpRead(kMultiBitBool4True);
    ExpectFinalWriteCheck();
    ExpectInitDonePoll();
    ExpectSkuWord(kMultiBitBool4True << AST_SEQ_ENABLE_SHIFT);

    EXPECT_EQ(ast_check(GetParam()), kErrorAstSeqOtp);
  }
  {
    testing::InSequence seq;
    ExpectOtpRead(kMultiBitBool4True);
    ExpectFinalWriteCheck();
    ExpectInitDonePoll();
    ExpectSkuWord(0);
    ExpectValidWord(AST_SEQ_EXPLICIT_GROUPS);

    EXPECT_EQ(ast_check(GetParam()), kErrorAstSeqOtp);
  }
  {
    testing::InSequence seq;
    ExpectOtpRead(kMultiBitBool4True);
    ExpectFinalWriteCheck();
    ExpectInitDonePoll();
    ExpectSeqSkipped(kMultiBitBool4False << AST_SEQ_ENABLE_SHIFT);

    EXPECT_EQ(ast_check(GetParam()), kErrorOk);
  }
}
#endif

#ifdef AST_TRIM_FINAL_WRITE_REG_OFFSET
TEST_P(AstLcStatesWithCheckTest, CheckFinalWriteNotCommitted) {
  // The final write was expected but its register still holds the reset value,
  // 0 or the one of this AST: the check fails before AST_INIT_DONE is polled.
  for (uint32_t reset : {0u, uint32_t{AST_TRIM_FINAL_WRITE_RESVAL}}) {
    testing::InSequence seq;
    ExpectOtpRead(kMultiBitBool4True);
#ifdef AST_SEQ_ENABLED
    ExpectSkuWord(kMultiBitBool4True << AST_SEQ_ENABLE_SHIFT);
#endif
    EXPECT_ABS_READ32(
        TOP_EARLGREY_AST_CORE_BASE_ADDR + AST_TRIM_FINAL_WRITE_REG_OFFSET,
        reset);

    EXPECT_EQ(ast_check(GetParam()), kErrorAstFinalWriteNotCommitted);
  }
}

#ifdef AST_SEQ_ENABLED
TEST_P(AstLcStatesWithCheckTest, CheckFinalWriteNotExpected) {
  // The sequences are not enabled but the register holds the value of the
  // final write: the check fails before AST_INIT_DONE is polled.
  testing::InSequence seq;
  ExpectOtpRead(kMultiBitBool4True);
  ExpectSkuWord(0);
  EXPECT_ABS_READ32(
      TOP_EARLGREY_AST_CORE_BASE_ADDR + AST_TRIM_FINAL_WRITE_REG_OFFSET,
      AST_TRIM_FINAL_WRITE_RESVAL | AST_TRIM_FINAL_WRITE_VALUE);

  EXPECT_EQ(ast_check(GetParam()), kErrorAstFinalWriteNotCommitted);
}
#endif
#endif

INSTANTIATE_TEST_SUITE_P(LcStatesWithCheck, AstLcStatesWithCheckTest,
                         ValuesIn(kLcStatesWithCheck));

class AstTrimApplyTest : public AstTest {
 protected:
  static constexpr size_t kAstCfgWords =
      OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_SIZE / sizeof(uint32_t);
  static constexpr size_t kPatchWords = 7;

  /** The registers that rom_start.S writes, in index order. */
  static constexpr std::array<uint32_t, 14> kTrimRegs{
      0, 1, 2, 9, 10, 11, 15, 16, 19, 25, 26, 27, 29, 41};

  /** Address of AST REGAn. */
  static uint32_t Rega(uint32_t n) {
    return TOP_EARLGREY_AST_CORE_BASE_ADDR + n * sizeof(uint32_t);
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

  /**
   * Expects the thermal sensor to be left off: the SKU word, which does not
   * enable it, is read twice.
   */
  void ExpectThermalOff(uint32_t sku_word) {
    ExpectSkuWord(sku_word);
    ExpectSkuWord(sku_word);
  }

  /** Expects one settling wait that ends at the first `mcycle` read. */
  void ExpectSettle() {
    EXPECT_CSR_WRITE(CSR_REG_MCYCLE, 0);
    EXPECT_CSR_READ(CSR_REG_MCYCLE, UINT32_MAX);
  }

  /**
   * Expects the final write of the configuration map at the end of
   * `ast_trim_apply()`, on tops that have its register. With the sequence
   * windows, the SKU word is read again and the write is only done if it
   * enables the sequences; `sku_word` must not enable them.
   */
  void ExpectFinalWrite(uint32_t sku_word) {
#if defined(AST_TRIM_FINAL_WRITE_REG_OFFSET) && defined(AST_SEQ_ENABLED)
    ExpectSkuWord(sku_word);
#elif defined(AST_TRIM_FINAL_WRITE_REG_OFFSET)
    (void)sku_word;
    uint32_t addr =
        TOP_EARLGREY_AST_CORE_BASE_ADDR + AST_TRIM_FINAL_WRITE_REG_OFFSET;
    EXPECT_ABS_READ32(addr, AST_TRIM_FINAL_WRITE_RESVAL);
    EXPECT_ABS_WRITE32_SHADOWED(addr, AST_TRIM_FINAL_WRITE_VALUE);
    EXPECT_SEC_READ32(addr,
                      AST_TRIM_FINAL_WRITE_RESVAL | AST_TRIM_FINAL_WRITE_VALUE);
#else
    (void)sku_word;
#endif
  }

  /**
   * Expects the comparison with OTP: OTP is read, then the register of every
   * valid-group field is read, in the order of the field table.
   *
   * @param regs Value returned for each REGAn read.
   */
  void ExpectVerify(const std::map<uint32_t, uint32_t> &regs) {
    ExpectAstCfgRead();
    uint32_t valid = ast_cfg_[AST_TRIM_GROUP_VALID_WORD];
    for (uint32_t e : kFields) {
      if ((valid >> (e >> AST_TRIM_FIELD_GROUP_SHIFT)) & 1) {
        uint32_t n = e & AST_TRIM_FIELD_REG_MASK;
        EXPECT_ABS_READ32(Rega(n), regs.at(n));
      }
    }
  }

  /**
   * Expects every register written by rom_start.S to be registered with
   * sec_mmio, in index order.
   *
   * @param regs Value returned for REGAn; n if not given.
   */
  void ExpectTrimRegs(const std::map<uint32_t, uint32_t> &regs) {
    for (uint32_t n : kTrimRegs) {
      auto it = regs.find(n);
      EXPECT_SEC_READ32(Rega(n), it == regs.end() ? n : it->second);
    }
  }

  static constexpr std::array<uint32_t, AST_TRIM_FIELD_COUNT> kFields{
      {AST_TRIM_FIELDS}};

  std::array<uint32_t, kAstCfgWords> ast_cfg_{};
  std::array<uint32_t, kPatchWords> patch_{};
};

TEST_F(AstTrimApplyTest, TrimRegs) {
  // The register mask of the map lists the registers of the field table.
  uint64_t from_fields = 0;
  for (uint32_t e : kFields) {
    from_fields |= uint64_t{1} << (e & AST_TRIM_FIELD_REG_MASK);
  }
  uint64_t expected = 0;
  for (uint32_t n : kTrimRegs) {
    expected |= uint64_t{1} << n;
  }
  EXPECT_EQ(from_fields, expected);
  EXPECT_EQ(uint64_t{AST_TRIM_REGS_HI} << 32 | AST_TRIM_REGS_LO, expected);
}

TEST_F(AstTrimApplyTest, AllGroupsInvalid) {
  // No field is compared and no patch entry is applied. Every register of the
  // map is still registered with sec_mmio.
  testing::InSequence seq;
  ExpectVerify({});
  ExpectTrimRegs({});
  ExpectPatchRead();
  ExpectThermalOff(0);
  EXPECT_ABS_WRITE32(TOP_EARLGREY_AST_CORE_BASE_ADDR + AST_REGAL_REG_OFFSET, 0);
  ExpectSettle();
  ExpectApplySeqSkipped(0);
  ExpectFinalWrite(0);

  EXPECT_EQ(ast_trim_apply(), kErrorOk);
}

TEST_F(AstTrimApplyTest, PatchEnabledByWidth) {
  // An entry is enabled by a non-zero width, not by the group valid word,
  // which is 0 here. Entry 0 writes REGA5[15:8]. Entries 1 to 3 have a width
  // of 0: they are skipped, although their value is not 0 and their reg_idx
  // names REGA0.
  patch_ = {0x00000005, 0x00000008, 0x00000008, 0xab, 0xf, 0xf, 0xf};

  testing::InSequence seq;
  ExpectVerify({});
  ExpectTrimRegs({});
  ExpectPatchRead();
  EXPECT_ABS_READ32(Rega(5), 0x5f5f5f5f);
  EXPECT_ABS_WRITE32(Rega(5), 0x5f5fab5f);
  EXPECT_ABS_READ32(Rega(5), 0x5f5fab5f);
  ExpectThermalOff(0);
  EXPECT_ABS_WRITE32(TOP_EARLGREY_AST_CORE_BASE_ADDR + AST_REGAL_REG_OFFSET, 0);
  ExpectSettle();
  ExpectApplySeqSkipped(0);
  ExpectFinalWrite(0);

  EXPECT_EQ(ast_trim_apply(), kErrorOk);
}

TEST_F(AstTrimApplyTest, PatchDeniedRegister) {
  // An enabled entry that targets a register on the deny list of the map is a
  // configuration error: the function fails before the register is read or
  // written, and before REGAL.
  EXPECT_EQ(uint32_t{AST_TRIM_PATCH_DENY_LO}, 1u << 23);
  EXPECT_EQ(uint32_t{AST_TRIM_PATCH_DENY_HI},
            (1u << (36 - 32)) | (1u << (37 - 32)) | (1u << (38 - 32)));
  for (uint32_t reg : {23u, 36u, 37u, 38u}) {
    patch_ = {reg, 0, 4, 0xf, 0, 0, 0};

    testing::InSequence seq;
    ExpectVerify({});
    ExpectTrimRegs({});
    ExpectPatchRead();

    EXPECT_EQ(ast_trim_apply(), kErrorAstTrimMismatch);
  }
}

TEST_F(AstTrimApplyTest, PatchInvalidEntry) {
  // An enabled entry that names REGAL or a register past it, or a field that
  // does not fit in 32 bits, is a configuration error: the function fails
  // before any register is read or written, and before REGAL.
  constexpr uint32_t kRegal = AST_REGAL_REG_OFFSET / sizeof(uint32_t);
  struct Entry {
    uint32_t reg_idx;
    uint32_t dst_lsb;
    uint32_t width;
  };
  for (const Entry &e : {Entry{kRegal, 0, 1}, Entry{kRegal + 1, 0, 1},
                         Entry{5, 0, 33}, Entry{5, 30, 4}, Entry{5, 33, 1}}) {
    patch_ = {e.reg_idx, e.dst_lsb, e.width, 1, 0, 0, 0};

    testing::InSequence seq;
    ExpectVerify({});
    ExpectTrimRegs({});
    ExpectPatchRead();

    EXPECT_EQ(ast_trim_apply(), kErrorAstTrimMismatch);
  }
}

TEST_F(AstTrimApplyTest, PatchReadbackComparesEntryBits) {
  // Entry 0 sets REGA30[28], a register that is not in the map. Only the bit
  // of the entry is compared: here bit 1 of the register changes between the
  // write and the read-back, as a hardware-written field could.
  patch_ = {0x0000001e, 0x0000001c, 0x00000001, 1, 0, 0, 0};

  testing::InSequence seq;
  ExpectVerify({});
  ExpectTrimRegs({});
  ExpectPatchRead();
  EXPECT_ABS_READ32(Rega(30), 0x00000005);
  EXPECT_ABS_WRITE32(Rega(30), 0x10000005);
  EXPECT_ABS_READ32(Rega(30), 0x10000007);
  ExpectThermalOff(0);
  EXPECT_ABS_WRITE32(TOP_EARLGREY_AST_CORE_BASE_ADDR + AST_REGAL_REG_OFFSET, 0);
  ExpectSettle();
  ExpectApplySeqSkipped(0);
  ExpectFinalWrite(0);

  EXPECT_EQ(ast_trim_apply(), kErrorOk);
}

TEST_F(AstTrimApplyTest, PatchReadbackMismatchNotInMap) {
  // Entry 0 sets REGA30[28], a register that is not in the map, but the bit
  // reads back 0: the function fails before REGAL, so AST_INIT_DONE stays
  // clear and `ast_check()` decides by life cycle state.
  patch_ = {0x0000001e, 0x0000001c, 0x00000001, 1, 0, 0, 0};

  testing::InSequence seq;
  ExpectVerify({});
  ExpectTrimRegs({});
  ExpectPatchRead();
  EXPECT_ABS_READ32(Rega(30), 0x00000005);
  EXPECT_ABS_WRITE32(Rega(30), 0x10000005);
  EXPECT_ABS_READ32(Rega(30), 0x00000005);

  EXPECT_EQ(ast_trim_apply(), kErrorAstTrimMismatch);
}

TEST_F(AstTrimApplyTest, ThermalEnable) {
  // A SKU word with a true RNG_FIPS and the thermal sensor enabled: the ROM
  // sets the enable bit with a read-modify-write and reads it back. Only the
  // enable bit is compared. The sequences are not enabled, so that the test
  // is the same on every top.
  uint32_t sku = (kMultiBitBool4True << AST_TRIM_RNG_FIPS_SHIFT) |
                 (kMultiBitBool4True << AST_TRIM_THERMAL_EN_SHIFT);
  uint32_t on = 1u << AST_TRIM_THERMAL_EN_BIT;

  testing::InSequence seq;
  ExpectVerify({});
  ExpectTrimRegs({});
  ExpectPatchRead();
  ExpectSkuWord(sku);
  EXPECT_ABS_READ32(Rega(AST_TRIM_THERMAL_EN_REG), 0x00000005);
  EXPECT_ABS_WRITE32(Rega(AST_TRIM_THERMAL_EN_REG), 0x00000005 | on);
  EXPECT_ABS_READ32(Rega(AST_TRIM_THERMAL_EN_REG), 0x00000007 | on);
  EXPECT_ABS_WRITE32(TOP_EARLGREY_AST_CORE_BASE_ADDR + AST_REGAL_REG_OFFSET, 0);
  ExpectSettle();
  ExpectApplySeqSkipped(sku);
  ExpectFinalWrite(sku);

  EXPECT_EQ(ast_trim_apply(), kErrorOk);
}

TEST_F(AstTrimApplyTest, ThermalEnableNotSet) {
  // The enable bit reads back 0: the function fails before REGAL.
  uint32_t on = 1u << AST_TRIM_THERMAL_EN_BIT;

  testing::InSequence seq;
  ExpectVerify({});
  ExpectTrimRegs({});
  ExpectPatchRead();
  ExpectSkuWord(kMultiBitBool4True << AST_TRIM_THERMAL_EN_SHIFT);
  EXPECT_ABS_READ32(Rega(AST_TRIM_THERMAL_EN_REG), 0);
  EXPECT_ABS_WRITE32(Rega(AST_TRIM_THERMAL_EN_REG), on);
  EXPECT_ABS_READ32(Rega(AST_TRIM_THERMAL_EN_REG), 0);

  EXPECT_EQ(ast_trim_apply(), kErrorAstTrimMismatch);
}

TEST_F(AstTrimApplyTest, ThermalOff) {
  // kMultiBitBool4False leaves the sensor off, like 0 in the other tests;
  // the other settings of the SKU word do not matter.
  uint32_t sku = (kMultiBitBool4True << AST_TRIM_RNG_FIPS_SHIFT) |
                 (kMultiBitBool4False << AST_TRIM_THERMAL_EN_SHIFT);

  testing::InSequence seq;
  ExpectVerify({});
  ExpectTrimRegs({});
  ExpectPatchRead();
  ExpectThermalOff(sku);
  EXPECT_ABS_WRITE32(TOP_EARLGREY_AST_CORE_BASE_ADDR + AST_REGAL_REG_OFFSET, 0);
  ExpectSettle();
  ExpectApplySeqSkipped(sku);
  ExpectFinalWrite(sku);

  EXPECT_EQ(ast_trim_apply(), kErrorOk);
}

#if defined(AST_SEQ_ENABLED) && AST_SEQ_APPLY_COUNT > 0
TEST_F(AstTrimApplyTest, ApplySeqError) {
  // On tops with the sequence windows, the apply sequence runs after REGAL
  // and its error is returned. The sequences are enabled but no group is
  // valid: the first op needs its group, so the sequence fails before any
  // bridge access.
  uint32_t sku = kMultiBitBool4True << AST_SEQ_ENABLE_SHIFT;

  testing::InSequence seq;
  ExpectVerify({});
  ExpectTrimRegs({});
  ExpectPatchRead();
  ExpectThermalOff(sku);
  EXPECT_ABS_WRITE32(TOP_EARLGREY_AST_CORE_BASE_ADDR + AST_REGAL_REG_OFFSET, 0);
  ExpectSettle();
  ExpectSkuWord(sku);
  EXPECT_CALL(otp_, read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET +
                           AST_TRIM_GROUP_VALID_WORD * sizeof(uint32_t)))
      .WillOnce(Return(0));

  EXPECT_EQ(ast_trim_apply(), kErrorAstSeqOtp);
}
#endif

TEST_F(AstTrimApplyTest, ThermalInvalid) {
  // Any value other than kMultiBitBool4True, kMultiBitBool4False and 0 is a
  // configuration error: the function fails before REGAL.
  testing::InSequence seq;
  ExpectVerify({});
  ExpectTrimRegs({});
  ExpectPatchRead();
  ExpectSkuWord(0x3u << AST_TRIM_THERMAL_EN_SHIFT);

  EXPECT_EQ(ast_trim_apply(), kErrorAstTrimMismatch);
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
    ast_cfg_[35] = 0x00003ab0;
    // REGA41[21:12] = 0x2aa and REGA41[9:0] = 0x155; the other bits of the
    // word are not part of the map.
    ast_cfg_[38] = 0xffeaad55;
    // Groups 7, 12, 13, 16, 18 and 24 of the map. The patch entries do not
    // use the group valid word.
    ast_cfg_[AST_TRIM_GROUP_VALID_WORD] = (1u << 7) | (1u << 12) | (1u << 13) |
                                          (1u << 16) | (1u << 18) | (1u << 24);
  }

  /** Register values with the fields above applied. */
  std::map<uint32_t, uint32_t> applied_ = {
      {0, 0xfe5a5bda},  {9, 0x6a6a375a},  {15, 0x5555556d}, {19, 0x49494af9},
      {25, 0x48d159e3}, {26, 0x415e6f78}, {29, 0x47fedcba}, {41, 0x002aa155},
  };
};

TEST_F(AstTrimFieldsTest, FieldsAndPatch) {
  // Patch entries: 0 -> REGA25[1:0] (a register of the map), 2 -> REGA5[15:8]
  // (not in the map). Entries 1 and 3 name denied registers, REGA23 and
  // REGA38, but have a width of 0, so they are disabled and not checked.
  patch_ = {0x26051719, 0x00080000, 0x00080002, 2, 0xf, 0xab, 1};

  testing::InSequence seq;
  ExpectVerify(applied_);
  ExpectTrimRegs(applied_);
  ExpectPatchRead();
  // Entry 0 patches a register of the map: its new value is checked by
  // sec_mmio.
  EXPECT_ABS_READ32(Rega(25), 0x48d159e3);
  EXPECT_ABS_WRITE32(Rega(25), 0x48d159e2);
  EXPECT_SEC_READ32(Rega(25), 0x48d159e2);
  // Entry 2 patches another register: it is read back without sec_mmio.
  EXPECT_ABS_READ32(Rega(5), 0x5f5f5f5f);
  EXPECT_ABS_WRITE32(Rega(5), 0x5f5fab5f);
  EXPECT_ABS_READ32(Rega(5), 0x5f5fab5f);
  ExpectThermalOff(0);
  EXPECT_ABS_WRITE32(TOP_EARLGREY_AST_CORE_BASE_ADDR + AST_REGAL_REG_OFFSET, 0);
  ExpectSettle();
  ExpectApplySeqSkipped(0);
  ExpectFinalWrite(0);

  EXPECT_EQ(ast_trim_apply(), kErrorOk);
}

TEST_F(AstTrimFieldsTest, PatchReadbackMismatch) {
  // Entry 0 sets REGA25[3:2], but bit 3 is not implemented and reads back 0:
  // the function fails before REGAL, so AST_INIT_DONE stays clear and
  // `ast_check()` decides by life cycle state. The later entries are not
  // applied.
  patch_ = {0x26051719, 0x00080002, 0x04080402, 3, 0xf, 0xab, 1};

  testing::InSequence seq;
  ExpectVerify(applied_);
  ExpectTrimRegs(applied_);
  ExpectPatchRead();
  EXPECT_ABS_READ32(Rega(25), 0x48d159e3);
  EXPECT_ABS_WRITE32(Rega(25), 0x48d159ef);
  EXPECT_SEC_READ32(Rega(25), 0x48d159e7);

  EXPECT_EQ(ast_trim_apply(), kErrorAstTrimMismatch);
}

TEST_F(AstTrimFieldsTest, Mismatch) {
  // One bit of a REGA25 field reads back different from OTP: the function
  // fails before sec_mmio, the patch entries and REGAL, so AST_INIT_DONE
  // stays clear.
  testing::InSequence seq;
  applied_[25] ^= 1u << 4;
  ExpectVerify(applied_);

  EXPECT_EQ(ast_trim_apply(), kErrorAstTrimMismatch);
}

TEST_F(AstTrimFieldsTest, FirstPhaseMismatch) {
  // The REGA9 fields of the first phase were not written: the comparison
  // fails.
  testing::InSequence seq;
  applied_[9] = 0x6a6a6a6a;
  ExpectVerify(applied_);

  EXPECT_EQ(ast_trim_apply(), kErrorAstTrimMismatch);
}

class AstSeqTest : public AstTest {
 protected:
  static constexpr uint32_t kAstCfg =
      OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET;
  static constexpr uint32_t kBase0 = 0x40001000;
  static constexpr uint32_t kBase1 = 0x40002000;
  static constexpr uint8_t kWin1 = 1 << AST_SEQ_WINDOW_SHIFT;

  static constexpr uint8_t Group(uint8_t group) {
    return group << AST_SEQ_GROUP_SHIFT;
  }

  /**
   * Builds an op from byte addresses, a byte address increment, a poll
   * timeout and a read mask (0 compares all bits), as in the map.
   */
  static constexpr ast_seq_op_t Op(uint8_t op, uint8_t flags, uint8_t count,
                                   uint8_t otp_width, uint16_t otp_bit,
                                   uint16_t addr, uint16_t addr_stride,
                                   uint8_t poll, uint16_t mask,
                                   uint32_t value) {
    return ast_seq_op_t{
        static_cast<uint8_t>(op | (mask != 0 ? AST_SEQ_OP_MASKED : 0)),
        flags,
        count,
        otp_width,
        otp_bit,
        static_cast<uint8_t>(addr / 4),
        static_cast<uint8_t>(count > 1 ? addr_stride / 4 : poll),
        mask != 0 ? static_cast<uint32_t>(mask) << 16 | value : value,
    };
  }

  /**
   * Expects the reads of the SKU word with the sequences enabled and of the
   * group valid word with the groups in `valid`.
   */
  void ExpectValidMask(uint32_t valid) {
    ExpectSkuWord(kMultiBitBool4True << AST_SEQ_ENABLE_SHIFT);
    ExpectValidWord(valid);
  }

  /** Expects the read of one CREATOR_SW_CFG_AST_CFG word. */
  void ExpectOtpWord(uint32_t word, uint32_t value) {
    EXPECT_CALL(otp_, read32(kAstCfg + word * sizeof(uint32_t)))
        .WillOnce(Return(value));
  }

  /**
   * Expects the writes of ADDR and WDATA and their read-back, which returns
   * `addr_rb` and `wdata_rb`.
   */
  void ExpectXferSetup(uint32_t base, uint32_t addr, uint32_t wdata,
                       uint32_t addr_rb, uint32_t wdata_rb) {
    EXPECT_ABS_WRITE32(base + AST_SEQ_BRIDGE_INTR_STATE_OFFSET,
                       1u << AST_SEQ_BRIDGE_DONE_BIT);
    EXPECT_ABS_WRITE32(base + AST_SEQ_BRIDGE_ADDR_OFFSET, addr);
    EXPECT_ABS_WRITE32(base + AST_SEQ_BRIDGE_WDATA_OFFSET, wdata);
    EXPECT_ABS_READ32(base + AST_SEQ_BRIDGE_ADDR_OFFSET, addr_rb);
    EXPECT_ABS_READ32(base + AST_SEQ_BRIDGE_WDATA_OFFSET, wdata_rb);
  }

  /** Expects the start of a bridge transaction. */
  void ExpectXferStart(uint32_t base, uint32_t ctrl, uint32_t addr,
                       uint32_t wdata) {
    ExpectXferSetup(base, addr, wdata, addr, wdata);
    EXPECT_ABS_WRITE32(base + AST_SEQ_BRIDGE_CTRL_OFFSET, ctrl);
    EXPECT_CSR_READ(CSR_REG_MCYCLE, 0);
  }

  /** Expects a bridge transaction that completes without error. */
  void ExpectXfer(uint32_t base, uint32_t ctrl, uint32_t addr, uint32_t wdata,
                  uint32_t rdata) {
    ExpectXferStart(base, ctrl, addr, wdata);
    EXPECT_ABS_READ32(base + AST_SEQ_BRIDGE_INTR_STATE_OFFSET,
                      1u << AST_SEQ_BRIDGE_DONE_BIT);
    EXPECT_ABS_READ32(base + AST_SEQ_BRIDGE_STATUS_OFFSET, 0);
    EXPECT_ABS_READ32(base + AST_SEQ_BRIDGE_RDATA_OFFSET, rdata);
  }

  /** Expects a bridge write op on one register. */
  void ExpectBridgeWrite(uint32_t base, uint32_t addr, uint32_t wdata) {
    EXPECT_CSR_READ(CSR_REG_MCYCLE, 0);
    ExpectXfer(base, AST_SEQ_BRIDGE_CTRL_WRITE, addr, wdata, 0);
  }

  /**
   * Expects a bridge read op on one register that returns `rdata` at the
   * first read.
   */
  void ExpectBridgeRead(uint32_t base, uint32_t addr, uint32_t expected,
                        uint32_t rdata) {
    EXPECT_CSR_READ(CSR_REG_MCYCLE, 0);
    ExpectXfer(base, AST_SEQ_BRIDGE_CTRL_READ, addr, expected, rdata);
  }

  rom_error_t Run(const std::vector<ast_seq_op_t> &ops) {
    return ast_seq_run(ops.data(), ops.size(), bases_.data());
  }

  std::array<uint32_t, 2> bases_{kBase0, kBase1};
  rom_test::MockRnd rnd_;
};

// The generated sequences must be valid initializers on every top, including
// tops that do not have their bus windows.
constexpr ast_seq_op_t kGeneratedApplyOps[] = {AST_SEQ_APPLY_OPS};
constexpr ast_seq_op_t kGeneratedCheckOps[] = {AST_SEQ_CHECK_OPS};
static_assert(ARRAYSIZE(kGeneratedApplyOps) == AST_SEQ_APPLY_COUNT, "");
static_assert(ARRAYSIZE(kGeneratedCheckOps) == AST_SEQ_CHECK_COUNT, "");
static_assert(sizeof(ast_seq_op_t) == 12, "ast_seq_op_t must not be padded");

TEST_F(AstSeqTest, EmptySequence) {
  ExpectValidMask(0);
  EXPECT_EQ(ast_seq_run(nullptr, 0, bases_.data()), kErrorOk);
}

TEST_F(AstSeqTest, SequenceNotEnabled) {
  // kMultiBitBool4False and 0 (not programmed) skip the whole sequence: no
  // op is run, whatever the other settings of the SKU word. The SKU word is
  // read twice before the sequence is skipped; for 0, the group valid word is
  // read in between, and no group of AST_SEQ_EXPLICIT_GROUPS is valid here.
  const std::vector<ast_seq_op_t> ops = {
      Op(AST_SEQ_OP_BRIDGE_WRITE | kWin1, AST_SEQ_GROUP_NONE, 1, 0, 0, 0x44, 0,
         0, 0, 0x5),
  };
  for (uint32_t enable : {static_cast<uint32_t>(kMultiBitBool4False), 0u}) {
    testing::InSequence seq;
    ExpectSeqSkipped(enable << AST_SEQ_ENABLE_SHIFT |
                         kMultiBitBool4True << AST_TRIM_RNG_FIPS_SHIFT,
                     ~uint32_t{AST_SEQ_EXPLICIT_GROUPS});
    EXPECT_EQ(Run(ops), kErrorOk);
  }
}

TEST_F(AstSeqTest, SequenceNotProgrammedWithExplicitGroup) {
  // The per-chip trim values of the apply sequence (group 0) show that the
  // chip holds values for the blocks. Then 0 (not programmed) in the enable
  // field is an error, and no op is run; only kMultiBitBool4False skips the
  // sequence, without reading the group valid word.
  EXPECT_EQ(uint32_t{AST_SEQ_EXPLICIT_GROUPS}, 1u);
  const std::vector<ast_seq_op_t> ops = {
      Op(AST_SEQ_OP_BRIDGE_WRITE | kWin1, AST_SEQ_GROUP_NONE, 1, 0, 0, 0x44, 0,
         0, 0, 0x5),
  };
  for (uint32_t valid : {uint32_t{AST_SEQ_EXPLICIT_GROUPS}, UINT32_MAX}) {
    testing::InSequence seq;
    ExpectSkuWord(0);
    ExpectValidWord(valid);
    EXPECT_EQ(Run(ops), kErrorAstSeqOtp);
  }

  testing::InSequence seq;
  ExpectSeqSkipped(kMultiBitBool4False << AST_SEQ_ENABLE_SHIFT);
  EXPECT_EQ(Run(ops), kErrorOk);
}

TEST_F(AstSeqTest, SequenceSkipRereadMismatch) {
  // If the second read of the SKU word does not match the first one, for
  // example because the first read was glitched to 0, the hardened check
  // stops instead of skipping the sequence.
  const std::vector<ast_seq_op_t> ops = {
      Op(AST_SEQ_OP_BRIDGE_WRITE | kWin1, AST_SEQ_GROUP_NONE, 1, 0, 0, 0x44, 0,
         0, 0, 0x5),
  };
  EXPECT_DEATH(
      {
        testing::InSequence seq;
        ExpectSkuWord(0);
        ExpectValidWord(0);
        ExpectSkuWord(kMultiBitBool4True << AST_SEQ_ENABLE_SHIFT);
        OT_DISCARD(Run(ops));
      },
      "");
}

TEST_F(AstSeqTest, SequenceEnableInvalid) {
  // Any other value of the enable field, for example kMultiBitBool4True with
  // one bit flipped, is an error and no op is run.
  const std::vector<ast_seq_op_t> ops = {
      Op(AST_SEQ_OP_BRIDGE_WRITE | kWin1, AST_SEQ_GROUP_NONE, 1, 0, 0, 0x44, 0,
         0, 0, 0x5),
  };
  for (uint32_t enable : {0x7u, 0x4u, 0xfu}) {
    ExpectSkuWord(enable << AST_SEQ_ENABLE_SHIFT);
    EXPECT_EQ(Run(ops), kErrorAstSeqOtp);
  }
}

TEST_F(AstSeqTest, BridgeWriteFixedValue) {
  testing::InSequence seq;
  ExpectValidMask(0);
  ExpectBridgeWrite(kBase1, 0x44, 0x5);

  EXPECT_EQ(Run({Op(AST_SEQ_OP_BRIDGE_WRITE | kWin1, AST_SEQ_GROUP_NONE, 1, 0,
                    0, 0x44, 0, 0, 0, 0x5)}),
            kErrorOk);
}

TEST_F(AstSeqTest, BridgeWriteRandom) {
  // A new random value for each register, written through the bridge.
  testing::InSequence seq;
  ExpectValidMask(0);
  EXPECT_CALL(rnd_, Uint32()).WillOnce(Return(0x12345678));
  ExpectBridgeWrite(kBase1, 0x18, 0x12345678);
  EXPECT_CALL(rnd_, Uint32()).WillOnce(Return(0));
  ExpectBridgeWrite(kBase1, 0x1c, 0);
  EXPECT_CALL(rnd_, Uint32()).WillOnce(Return(0x9abcdef0));
  ExpectBridgeWrite(kBase1, 0x20, 0x9abcdef0);

  EXPECT_EQ(Run({Op(AST_SEQ_OP_BRIDGE_WRITE_RANDOM | kWin1, AST_SEQ_GROUP_NONE,
                    3, 0, 0, 0x18, 4, 0, 0, 0)}),
            kErrorOk);
}

TEST_F(AstSeqTest, BridgeWriteOtpValues) {
  // Three 16-bit values from word 2 onward, at registers 0x60, 0x64, 0x68.
  testing::InSequence seq;
  ExpectValidMask(1u << 3);
  ExpectOtpWord(2, 0xbbbbaaaa);
  ExpectBridgeWrite(kBase0, 0x60, 0xaaaa);
  ExpectOtpWord(2, 0xbbbbaaaa);
  ExpectBridgeWrite(kBase0, 0x64, 0xbbbb);
  ExpectOtpWord(3, 0x0000cccc);
  ExpectBridgeWrite(kBase0, 0x68, 0xcccc);

  EXPECT_EQ(Run({Op(AST_SEQ_OP_BRIDGE_WRITE,
                    AST_SEQ_GROUP_REQUIRE | AST_SEQ_NONZERO | Group(3), 3, 16,
                    64, 0x60, 4, 0, 0, 0)}),
            kErrorOk);
}

TEST_F(AstSeqTest, RequiredGroupNotValid) {
  ExpectValidMask(0);

  EXPECT_EQ(Run({Op(AST_SEQ_OP_BRIDGE_WRITE, AST_SEQ_GROUP_REQUIRE | Group(3),
                    3, 16, 64, 0x60, 4, 0, 0, 0)}),
            kErrorAstSeqOtp);
}

TEST_F(AstSeqTest, ZeroValueRejected) {
  // The second value is blank: the first one is written, then the sequence
  // stops.
  testing::InSequence seq;
  ExpectValidMask(1u << 3);
  ExpectOtpWord(2, 0x0000aaaa);
  ExpectBridgeWrite(kBase0, 0x60, 0xaaaa);
  ExpectOtpWord(2, 0x0000aaaa);

  EXPECT_EQ(Run({Op(AST_SEQ_OP_BRIDGE_WRITE,
                    AST_SEQ_GROUP_REQUIRE | AST_SEQ_NONZERO | Group(3), 3, 16,
                    64, 0x60, 4, 0, 0, 0)}),
            kErrorAstSeqOtp);
}

TEST_F(AstSeqTest, SelectDefaultAndOtp) {
  const std::vector<ast_seq_op_t> ops = {
      Op(AST_SEQ_OP_BRIDGE_WRITE | kWin1,
         AST_SEQ_GROUP_SELECT | AST_SEQ_NONZERO | Group(23), 1, 8, 37 * 32 + 16,
         0x144, 0, 0, 0, 1),
  };
  {
    // Group not valid: the default value.
    testing::InSequence seq;
    ExpectValidMask(0);
    ExpectBridgeWrite(kBase1, 0x144, 1);
    EXPECT_EQ(Run(ops), kErrorOk);
  }
  {
    // Group valid: byte 2 of word 37.
    testing::InSequence seq;
    ExpectValidMask(1u << 23);
    ExpectOtpWord(37, 0x04030201);
    ExpectBridgeWrite(kBase1, 0x144, 0x03);
    EXPECT_EQ(Run(ops), kErrorOk);
  }
  {
    // Group valid with a blank byte.
    testing::InSequence seq;
    ExpectValidMask(1u << 23);
    ExpectOtpWord(37, 0x04000201);
    EXPECT_EQ(Run(ops), kErrorAstSeqOtp);
  }
}

TEST_F(AstSeqTest, IfGroup) {
  const std::vector<ast_seq_op_t> ops = {
      Op(AST_SEQ_OP_BRIDGE_WRITE | kWin1, AST_SEQ_GROUP_IF | Group(23), 1, 0, 0,
         0x04, 0, 0, 0, 0x2),
      Op(AST_SEQ_OP_BRIDGE_WRITE | kWin1, AST_SEQ_GROUP_NONE, 1, 0, 0, 0x08, 0,
         0, 0, 0x1),
  };
  {
    testing::InSequence seq;
    ExpectValidMask(0);
    ExpectBridgeWrite(kBase1, 0x08, 0x1);
    EXPECT_EQ(Run(ops), kErrorOk);
  }
  {
    testing::InSequence seq;
    ExpectValidMask(1u << 23);
    ExpectBridgeWrite(kBase1, 0x04, 0x2);
    ExpectBridgeWrite(kBase1, 0x08, 0x1);
    EXPECT_EQ(Run(ops), kErrorOk);
  }
}

TEST_F(AstSeqTest, Repeat) {
  // Two repetitions, 0x100 bytes and 16 OTP bits apart, of a fixed write, an
  // OTP write and a write that only runs with group 23.
  const std::vector<ast_seq_op_t> ops = {
      Op(AST_SEQ_OP_REPEAT, AST_SEQ_GROUP_NONE, 2, 0, 16, 0x100, 0, 0, 0, 3),
      Op(AST_SEQ_OP_BRIDGE_WRITE | kWin1, AST_SEQ_GROUP_NONE, 1, 0, 0, 0x08, 0,
         0, 0, 0x1),
      Op(AST_SEQ_OP_BRIDGE_WRITE | kWin1,
         AST_SEQ_GROUP_SELECT | AST_SEQ_NONZERO | Group(23), 1, 8, 37 * 32,
         0x44, 0, 0, 0, 1),
      Op(AST_SEQ_OP_BRIDGE_WRITE | kWin1, AST_SEQ_GROUP_IF | Group(23), 1, 0, 0,
         0x04, 0, 0, 0, 0x2),
      Op(AST_SEQ_OP_BRIDGE_WRITE | kWin1, AST_SEQ_GROUP_NONE, 1, 0, 0, 0x24, 0,
         0, 0, 0x6),
  };
  testing::InSequence seq;
  ExpectValidMask(1u << 23);
  ExpectBridgeWrite(kBase1, 0x08, 0x1);
  ExpectOtpWord(37, 0x04030201);
  ExpectBridgeWrite(kBase1, 0x44, 0x01);
  ExpectBridgeWrite(kBase1, 0x04, 0x2);
  ExpectBridgeWrite(kBase1, 0x108, 0x1);
  ExpectOtpWord(37, 0x04030201);
  ExpectBridgeWrite(kBase1, 0x144, 0x03);
  ExpectBridgeWrite(kBase1, 0x104, 0x2);
  // The op after the repeated ops runs once.
  ExpectBridgeWrite(kBase1, 0x24, 0x6);

  EXPECT_EQ(Run(ops), kErrorOk);
}

TEST_F(AstSeqTest, BridgeError) {
  testing::InSequence seq;
  ExpectValidMask(0);
  EXPECT_CSR_READ(CSR_REG_MCYCLE, 0);
  ExpectXferStart(kBase0, AST_SEQ_BRIDGE_CTRL_WRITE, 0x10, 0x1);
  EXPECT_ABS_READ32(kBase0 + AST_SEQ_BRIDGE_INTR_STATE_OFFSET,
                    1u << AST_SEQ_BRIDGE_DONE_BIT);
  EXPECT_ABS_READ32(kBase0 + AST_SEQ_BRIDGE_STATUS_OFFSET,
                    AST_SEQ_BRIDGE_STATUS_ERR_MASK);

  EXPECT_EQ(Run({Op(AST_SEQ_OP_BRIDGE_WRITE, AST_SEQ_GROUP_NONE, 1, 0, 0, 0x10,
                    0, 0, 0, 0x1)}),
            kErrorAstSeqBridge);
}

TEST_F(AstSeqTest, BridgeAddrReadBackMismatch) {
  // CTRL is not written.
  testing::InSequence seq;
  ExpectValidMask(0);
  EXPECT_CSR_READ(CSR_REG_MCYCLE, 0);
  ExpectXferSetup(kBase0, 0x10, 0x1, 0x14, 0x1);

  EXPECT_EQ(Run({Op(AST_SEQ_OP_BRIDGE_WRITE, AST_SEQ_GROUP_NONE, 1, 0, 0, 0x10,
                    0, 0, 0, 0x1)}),
            kErrorAstSeqBridge);
}

TEST_F(AstSeqTest, BridgeWdataReadBackMismatch) {
  // CTRL is not written.
  testing::InSequence seq;
  ExpectValidMask(0);
  EXPECT_CSR_READ(CSR_REG_MCYCLE, 0);
  ExpectXferSetup(kBase0, 0x10, 0x1, 0x10, 0x3);

  EXPECT_EQ(Run({Op(AST_SEQ_OP_BRIDGE_WRITE, AST_SEQ_GROUP_NONE, 1, 0, 0, 0x10,
                    0, 0, 0, 0x1)}),
            kErrorAstSeqBridge);
}

TEST_F(AstSeqTest, BridgeTimeout) {
  testing::InSequence seq;
  ExpectValidMask(0);
  EXPECT_CSR_READ(CSR_REG_MCYCLE, 0);
  ExpectXferStart(kBase0, AST_SEQ_BRIDGE_CTRL_READ, 0x10, 0);
  EXPECT_ABS_READ32(kBase0 + AST_SEQ_BRIDGE_INTR_STATE_OFFSET, 0);
  EXPECT_CSR_READ(CSR_REG_MCYCLE, AST_SEQ_BRIDGE_TIMEOUT_CYCLES);

  EXPECT_EQ(Run({Op(AST_SEQ_OP_BRIDGE_READ, AST_SEQ_GROUP_NONE, 1, 0, 0, 0x10,
                    0, 0, 0, 0)}),
            kErrorAstSeqBridge);
}

TEST_F(AstSeqTest, BridgeReadOnce) {
  const std::vector<ast_seq_op_t> ops = {
      Op(AST_SEQ_OP_BRIDGE_READ, AST_SEQ_GROUP_NONE, 1, 0, 0, 0x04, 0, 0, 0x7,
         0x0),
  };
  {
    // Bits outside the mask are ignored.
    testing::InSequence seq;
    ExpectValidMask(0);
    ExpectBridgeRead(kBase0, 0x04, 0x0, 0xfffffff8);
    EXPECT_EQ(Run(ops), kErrorOk);
  }
  {
    // Without a poll timeout, a mismatch is not read again.
    testing::InSequence seq;
    ExpectValidMask(0);
    ExpectBridgeRead(kBase0, 0x04, 0x0, 0x2);
    EXPECT_CSR_READ(CSR_REG_MCYCLE, 0);
    EXPECT_EQ(Run(ops), kErrorAstSeqCheck);
  }
}

TEST_F(AstSeqTest, BridgeReadAllBits) {
  // A mask of 0 compares all 32 bits.
  const std::vector<ast_seq_op_t> ops = {
      Op(AST_SEQ_OP_BRIDGE_READ | kWin1, AST_SEQ_GROUP_NONE, 1, 0, 0, 0x00, 0,
         0, 0, 0x00020000),
  };
  testing::InSequence seq;
  ExpectValidMask(0);
  ExpectBridgeRead(kBase1, 0x00, 0x00020000, 0x80020000);
  EXPECT_CSR_READ(CSR_REG_MCYCLE, 0);
  EXPECT_EQ(Run(ops), kErrorAstSeqCheck);
}

TEST_F(AstSeqTest, BridgeReadSeveralRegisters) {
  // With several registers, `arg` is the address increment and not a poll
  // timeout: a mismatch is not read again.
  const std::vector<ast_seq_op_t> ops = {
      Op(AST_SEQ_OP_BRIDGE_READ, AST_SEQ_GROUP_NONE, 2, 0, 0, 0x10, 0x98, 0, 0,
         0),
  };
  testing::InSequence seq;
  ExpectValidMask(0);
  ExpectBridgeRead(kBase0, 0x10, 0, 0);
  ExpectBridgeRead(kBase0, 0xa8, 0, 1);
  EXPECT_CSR_READ(CSR_REG_MCYCLE, 0);
  EXPECT_EQ(Run(ops), kErrorAstSeqCheck);
}

TEST_F(AstSeqTest, BridgePoll) {
  const std::vector<ast_seq_op_t> ops = {
      Op(AST_SEQ_OP_BRIDGE_READ, AST_SEQ_GROUP_NONE, 1, 0, 0, 0x08, 0, 10, 0x7,
         0x7),
  };
  constexpr uint32_t kTimeout = 10 * AST_SEQ_POLL_UNIT_CYCLES;
  {
    // Done at the second read.
    testing::InSequence seq;
    ExpectValidMask(0);
    ExpectBridgeRead(kBase0, 0x08, 0x7, 0x3);
    EXPECT_CSR_READ(CSR_REG_MCYCLE, kTimeout - 1);
    ExpectXfer(kBase0, AST_SEQ_BRIDGE_CTRL_READ, 0x08, 0x7, 0x7);
    EXPECT_EQ(Run(ops), kErrorOk);
  }
  {
    // Never done.
    testing::InSequence seq;
    ExpectValidMask(0);
    ExpectBridgeRead(kBase0, 0x08, 0x7, 0x3);
    EXPECT_CSR_READ(CSR_REG_MCYCLE, kTimeout);
    EXPECT_EQ(Run(ops), kErrorAstSeqCheck);
  }
}

TEST_F(AstSeqTest, CsrRead) {
  const std::vector<ast_seq_op_t> ops = {
      Op(AST_SEQ_OP_CSR_READ | kWin1, AST_SEQ_GROUP_NONE, 1, 0, 0, 0x30, 0, 0,
         0x13, 0x0),
  };
  {
    ExpectValidMask(0);
    EXPECT_ABS_READ32(kBase1 + 0x30, 0xc);
    EXPECT_EQ(Run(ops), kErrorOk);
  }
  {
    ExpectValidMask(0);
    EXPECT_ABS_READ32(kBase1 + 0x30, 0x10);
    EXPECT_EQ(Run(ops), kErrorAstSeqCheck);
  }
}

TEST_F(AstSeqTest, CsrWrite) {
  // Written once and not read back, and only if the group is valid.
  const std::vector<ast_seq_op_t> ops = {
      Op(AST_SEQ_OP_CSR_WRITE | kWin1, AST_SEQ_GROUP_IF | Group(23), 1, 0, 0,
         0x48, 0, 0, 0, 0x1),
  };
  {
    testing::InSequence seq;
    ExpectValidMask(0);
    EXPECT_EQ(Run(ops), kErrorOk);
  }
  {
    testing::InSequence seq;
    ExpectValidMask(1u << 23);
    EXPECT_ABS_WRITE32(kBase1 + 0x48, 0x1);
    EXPECT_EQ(Run(ops), kErrorOk);
  }
}

TEST_F(AstSeqTest, CsrWriteShadowed) {
  const std::vector<ast_seq_op_t> ops = {
      Op(AST_SEQ_OP_CSR_WRITE_SHADOWED | kWin1, AST_SEQ_GROUP_NONE, 2, 0, 0,
         0x34, 4, 0, 0, 0x1),
  };
  {
    testing::InSequence seq;
    ExpectValidMask(0);
    // The read-back registers the committed value with sec_mmio.
    for (uint32_t addr : {0x34, 0x38}) {
      EXPECT_ABS_READ32(kBase1 + addr, 0);
      EXPECT_ABS_WRITE32_SHADOWED(kBase1 + addr, 0x1);
      EXPECT_SEC_READ32(kBase1 + addr, 0x1);
    }
    EXPECT_EQ(Run(ops), kErrorOk);
  }
  {
    // The value was not committed.
    testing::InSequence seq;
    ExpectValidMask(0);
    EXPECT_ABS_READ32(kBase1 + 0x34, 0);
    EXPECT_ABS_WRITE32_SHADOWED(kBase1 + 0x34, 0x1);
    EXPECT_SEC_READ32(kBase1 + 0x34, 0);
    EXPECT_EQ(Run(ops), kErrorAstSeqCheck);
  }
}

TEST_F(AstSeqTest, GeneratedCheckClearsRecovAlert) {
  // The generated check sequence clears only RECOV_ALERT bit 0 of
  // sensor_ctrl, once, if group 23 is valid. It does so after every access
  // through a bridge, so after the last alarm check, and right before the last
  // op, which hands the blocks over to hardware control.
  constexpr size_t kCount = ARRAYSIZE(kGeneratedCheckOps);
  static_assert(kCount >= 2, "");
  for (size_t i = 0; i < kCount; ++i) {
    EXPECT_EQ(
        (kGeneratedCheckOps[i].op & AST_SEQ_OP_MASK) == AST_SEQ_OP_CSR_WRITE,
        i == kCount - 2);
  }
  const ast_seq_op_t &clear = kGeneratedCheckOps[kCount - 2];
  EXPECT_EQ(clear.op >> AST_SEQ_WINDOW_SHIFT, AST_SEQ_WINDOW_COUNT - 1);
  EXPECT_EQ(clear.flags, AST_SEQ_GROUP_IF | 23 << AST_SEQ_GROUP_SHIFT);
  EXPECT_EQ(clear.count, 1);
  EXPECT_EQ(clear.addr * 4, SENSOR_CTRL_RECOV_ALERT_REG_OFFSET);
  EXPECT_EQ(clear.value, 1u << SENSOR_CTRL_RECOV_ALERT_VAL_0_BIT);
  EXPECT_EQ(kGeneratedCheckOps[kCount - 1].op & AST_SEQ_OP_MASK,
            AST_SEQ_OP_CSR_WRITE_SHADOWED);
}

TEST_F(AstSeqTest, GeneratedApplySequence) {
  // The generated apply sequence only has bridge writes of OTP values that
  // their group requires, possibly in a repeat block. Run it with a distinct
  // non-zero value in each OTP bit-field.
  std::vector<ast_seq_op_t> ops(std::begin(kGeneratedApplyOps),
                                std::end(kGeneratedApplyOps));
  uint32_t valid = 0;
  for (const ast_seq_op_t &op : ops) {
    if ((op.op & AST_SEQ_OP_MASK) != AST_SEQ_OP_REPEAT) {
      valid |= 1u << (op.flags >> AST_SEQ_GROUP_SHIFT);
    }
  }
  testing::InSequence seq;
  ExpectValidMask(valid);
  size_t i = 0;
  while (i < ops.size()) {
    uint32_t body = 1, reps = 1, addr_step = 0, bit_step = 0;
    if ((ops[i].op & AST_SEQ_OP_MASK) == AST_SEQ_OP_REPEAT) {
      body = ops[i].value;
      reps = ops[i].count;
      addr_step = ops[i].addr;  // In words.
      bit_step = ops[i].otp_bit;
      ++i;
    }
    for (uint32_t r = 0; r < reps; ++r) {
      for (uint32_t b = 0; b < body; ++b) {
        const ast_seq_op_t &op = ops[i + b];
        ASSERT_EQ(op.op & AST_SEQ_OP_MASK, AST_SEQ_OP_BRIDGE_WRITE);
        ASSERT_NE(op.otp_width, 0);
        for (uint32_t k = 0; k < op.count; ++k) {
          uint32_t bit = op.otp_bit + r * bit_step + k * op.otp_width;
          uint32_t value = (bit + 1) & (UINT32_MAX >> (32 - op.otp_width));
          ExpectOtpWord(bit / 32, value << (bit % 32));
          ExpectBridgeWrite(bases_[op.op >> AST_SEQ_WINDOW_SHIFT],
                            (op.addr + r * addr_step + k * op.arg) * 4, value);
        }
      }
    }
    i += body;
  }

  EXPECT_EQ(Run(ops), kErrorOk);
}

}  // namespace
}  // namespace ast_unittest
