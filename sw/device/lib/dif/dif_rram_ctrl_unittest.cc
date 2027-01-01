// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/dif/dif_rram_ctrl.h"

#include <utility>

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

TEST_F(RramCtrlTest, SetDataRegionPropertiesRange) {
  constexpr uint32_t kPages =
      RRAM_CTRL_PARAM_NUM_DATA_PAGES - RRAM_CTRL_PARAM_NUM_OTP_PAGES;
  dif_rram_ctrl_data_region_properties_t config = {
      .base = 0,
      .size = 0,
      .properties =
          {
              .rd_en = kMultiBitBool4True,
              .wr_en = kMultiBitBool4False,
              .scramble_en = kMultiBitBool4True,
              .ecc_en = kMultiBitBool4False,
          },
  };

  // Regions that do not fit, including those where `base + size` overflows.
  constexpr std::pair<uint32_t, uint32_t> kInvalid[] = {
      {0, 0},          {0, kPages + 1}, {kPages - 1, 2}, {kPages, 1},
      {UINT32_MAX, 1}, {1, UINT32_MAX}, {2, UINT32_MAX},
  };
  for (const auto &[base, size] : kInvalid) {
    SCOPED_TRACE(testing::Message() << "base " << base << ", size " << size);
    config.base = base;
    config.size = size;
    EXPECT_DIF_BADARG(dif_rram_ctrl_set_data_region_properties(
        &dif_rram_ctrl_, /*region=*/0, config));
  }

  // The largest region, and the first and the last page on their own.
  constexpr std::pair<uint32_t, uint32_t> kValid[] = {
      {0, kPages},
      {0, 1},
      {kPages - 1, 1},
  };
  for (const auto &[base, size] : kValid) {
    SCOPED_TRACE(testing::Message() << "base " << base << ", size " << size);
    config.base = base;
    config.size = size;
    EXPECT_READ32(RRAM_CTRL_REGION_CFG_REGWEN_0_REG_OFFSET,
                  {{RRAM_CTRL_REGION_CFG_REGWEN_0_REGION_0_BIT, 1}});
    EXPECT_READ32(RRAM_CTRL_MP_REGION_CFG_0_REG_OFFSET, 0);
    EXPECT_WRITE32(
        RRAM_CTRL_MP_REGION_CFG_0_REG_OFFSET,
        {
            {RRAM_CTRL_MP_REGION_CFG_0_RD_EN_0_OFFSET, kMultiBitBool4True},
            {RRAM_CTRL_MP_REGION_CFG_0_WR_EN_0_OFFSET, kMultiBitBool4False},
            {RRAM_CTRL_MP_REGION_CFG_0_SCRAMBLE_EN_0_OFFSET,
             kMultiBitBool4True},
            {RRAM_CTRL_MP_REGION_CFG_0_ECC_EN_0_OFFSET, kMultiBitBool4False},
        });
    EXPECT_WRITE32(RRAM_CTRL_MP_REGION_0_REG_OFFSET,
                   {
                       {RRAM_CTRL_MP_REGION_0_BASE_0_OFFSET, base},
                       {RRAM_CTRL_MP_REGION_0_SIZE_0_OFFSET, size - 1},
                   });
    EXPECT_DIF_OK(dif_rram_ctrl_set_data_region_properties(
        &dif_rram_ctrl_, /*region=*/0, config));
  }
}

// TODO(#30908): add more tests

}  // namespace
}  // namespace dif_rram_ctrl_unittest
