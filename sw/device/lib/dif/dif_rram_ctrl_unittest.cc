// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/dif/dif_rram_ctrl.h"

#include "gtest/gtest.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/base/mock_mmio.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/dif/dif_base.h"
#include "sw/device/lib/dif/dif_test_base.h"

#include "hw/top/rram_ctrl_regs.h"  // Generated.

namespace dif_rram_ctrl_unittest {
namespace {
using mock_mmio::MmioTest;
using mock_mmio::MockDevice;
using testing::Test;

class RramCtrlTest : public Test, public MmioTest {
 protected:
  void SetUp() {
    ASSERT_DIF_OK(dif_rram_ctrl_init_state(&dif_rram_ctrl_, dev().region()));
  }

  dif_rram_ctrl_state_t dif_rram_ctrl_;
};

TEST_F(RramCtrlTest, SimpleQueries) {
  uint32_t scratch;
  EXPECT_READ32(RRAM_CTRL_SCRATCH_REG_OFFSET, 0x89abcdefu);
  EXPECT_DIF_OK(dif_rram_ctrl_get_scratch(&dif_rram_ctrl_, &scratch));
  EXPECT_EQ(scratch, 0x89abcdefu);
}

TEST_F(RramCtrlTest, EmulInfoRegion) {
  EXPECT_READ32(RRAM_CTRL_EMUL_INFO_REGWEN_1_REG_OFFSET, 1);
  EXPECT_WRITE32(RRAM_CTRL_EMUL_INFO_REGION_1_REG_OFFSET,
                 4032 | (57 << 12) | (kMultiBitBool4True << 24));
  EXPECT_WRITE32(RRAM_CTRL_EMUL_INFO_REGWEN_1_REG_OFFSET, 0);
  EXPECT_DIF_OK(dif_rram_ctrl_configure_emul_info_region(
      &dif_rram_ctrl_, /*region=*/1, /*base=*/4032, /*size=*/58));

  EXPECT_READ32(RRAM_CTRL_EMUL_INFO_REGWEN_1_REG_OFFSET, 0);
  EXPECT_EQ(dif_rram_ctrl_configure_emul_info_region(&dif_rram_ctrl_, 1, 0, 1),
            kDifLocked);

  EXPECT_DIF_BADARG(dif_rram_ctrl_configure_emul_info_region(nullptr, 0, 0, 1));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_configure_emul_info_region(&dif_rram_ctrl_, 2, 0, 1));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_configure_emul_info_region(&dif_rram_ctrl_, 0, 0, 0));
  // The region must not reach into the OTP pages.
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_configure_emul_info_region(&dif_rram_ctrl_, 0, 4032, 59));
}

TEST_F(RramCtrlTest, EmulInfoSubregion) {
  EXPECT_READ32(RRAM_CTRL_EMUL_INFO_SUBREGION_REGWEN_12_REG_OFFSET, 1);
  EXPECT_WRITE32(RRAM_CTRL_EMUL_INFO_SUBREGION_12_REG_OFFSET, 3);
  EXPECT_WRITE32(RRAM_CTRL_EMUL_INFO_SUBREGION_REGWEN_12_REG_OFFSET, 0);
  EXPECT_DIF_OK(
      dif_rram_ctrl_configure_emul_info_subregion(&dif_rram_ctrl_, 12, 3));

  EXPECT_READ32(RRAM_CTRL_EMUL_INFO_SUBREGION_REGWEN_12_REG_OFFSET, 0);
  EXPECT_EQ(dif_rram_ctrl_configure_emul_info_subregion(&dif_rram_ctrl_, 12, 3),
            kDifLocked);

  EXPECT_DIF_BADARG(dif_rram_ctrl_configure_emul_info_subregion(nullptr, 0, 0));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_configure_emul_info_subregion(&dif_rram_ctrl_, 24, 0));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_configure_emul_info_subregion(&dif_rram_ctrl_, 0, 256));
}

TEST_F(RramCtrlTest, EmulInfoSubregionProperties) {
  const dif_rram_ctrl_region_properties_t properties = {
      .rd_en = kMultiBitBool4True,
      .wr_en = kMultiBitBool4False,
      .scramble_en = kMultiBitBool4True,
      .ecc_en = kMultiBitBool4False,
  };
  EXPECT_READ32(RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_REGWEN_23_REG_OFFSET, 1);
  EXPECT_WRITE32(RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_23_REG_OFFSET, 0x96960);
  EXPECT_DIF_OK(dif_rram_ctrl_set_emul_info_subregion_properties(
      &dif_rram_ctrl_, 23, properties));

  dif_rram_ctrl_region_properties_t read_back;
  EXPECT_READ32(RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_23_REG_OFFSET, 0x96960);
  EXPECT_DIF_OK(dif_rram_ctrl_get_emul_info_subregion_properties(
      &dif_rram_ctrl_, 23, &read_back));
  EXPECT_EQ(read_back.rd_en, properties.rd_en);
  EXPECT_EQ(read_back.wr_en, properties.wr_en);
  EXPECT_EQ(read_back.scramble_en, properties.scramble_en);
  EXPECT_EQ(read_back.ecc_en, properties.ecc_en);

  EXPECT_READ32(RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_REGWEN_23_REG_OFFSET, 1);
  EXPECT_WRITE32(RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_REGWEN_23_REG_OFFSET, 0);
  EXPECT_DIF_OK(
      dif_rram_ctrl_lock_emul_info_subregion_properties(&dif_rram_ctrl_, 23));

  EXPECT_READ32(RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_REGWEN_23_REG_OFFSET, 0);
  EXPECT_EQ(dif_rram_ctrl_set_emul_info_subregion_properties(&dif_rram_ctrl_,
                                                             23, properties),
            kDifLocked);

  EXPECT_DIF_BADARG(dif_rram_ctrl_set_emul_info_subregion_properties(
      &dif_rram_ctrl_, 24, properties));
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_emul_info_subregion_properties(
      &dif_rram_ctrl_, 23, nullptr));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_lock_emul_info_subregion_properties(nullptr, 23));
  bool locked;
  EXPECT_DIF_BADARG(dif_rram_ctrl_emul_info_subregion_properties_is_locked(
      &dif_rram_ctrl_, 24, &locked));
}

// TODO(#30908): add more tests

}  // namespace
}  // namespace dif_rram_ctrl_unittest
