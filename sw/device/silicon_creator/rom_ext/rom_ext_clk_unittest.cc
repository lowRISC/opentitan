// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom_ext/rom_ext_clk.h"

#include <stdint.h>

#include "gtest/gtest.h"
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/mock_abs_mmio.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/silicon_creator/lib/base/mock_sec_mmio.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/clkmgr_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

// The host build has no device library, so the frequencies are defined here.
const uint64_t kClockFreqCpuHz = 150 * 1000 * 1000;
const uint64_t kClockFreqAonHz = 200 * 1000;

namespace rom_ext_clk_unittest {
namespace {

constexpr uint32_t kClkmgr = TOP_EARLGREY_CLKMGR_BASE_ADDR;
constexpr uint32_t kRramMacro = TOP_EARLGREY_RRAM_MACRO_PRIM_BASE_ADDR;

class RomExtClkTest : public rom_test::RomTest {
 protected:
  void ExpectClkInit(uint32_t main_clk_div, uint32_t lo, uint32_t hi,
                     uint32_t rram_clk_cfg) {
    EXPECT_SEC_WRITE32(kClkmgr + CLKMGR_MAIN_CLK_DIV_REG_OFFSET, main_clk_div);
    EXPECT_SEC_WRITE32_SHADOWED(
        kClkmgr + CLKMGR_MAIN_MEAS_CTRL_SHADOWED_REG_OFFSET,
        {{CLKMGR_MAIN_MEAS_CTRL_SHADOWED_HI_OFFSET, hi},
         {CLKMGR_MAIN_MEAS_CTRL_SHADOWED_LO_OFFSET, lo}});
    EXPECT_SEC_WRITE32(kRramMacro + 0x4, rram_clk_cfg);
    EXPECT_SEC_WRITE32(kClkmgr + CLKMGR_MAIN_CLK_DIV_REGWEN_REG_OFFSET, 0);
    EXPECT_SEC_WRITE32(kRramMacro + 0x28, 0);
  }

 private:
  // The order of the writes matters.
  testing::InSequence seq_;
  rom_test::MockAbsMmio mmio_;
  rom_test::MockSecMmio sec_mmio_;
};

TEST_F(RomExtClkTest, Fast) {
  // The nominal count is 750.
  ExpectClkInit(kMultiBitBool4False, 562, 803, 1);
  rom_ext_clk_init(kRomExtMainClkModeFast);
}

TEST_F(RomExtClkTest, Slow) {
  // The nominal count is 375.
  ExpectClkInit(kMultiBitBool4True, 281, 402, 0);
  rom_ext_clk_init(kRomExtMainClkModeSlow);
}

TEST_F(RomExtClkTest, BadMode) {
  EXPECT_DEATH(rom_ext_clk_init(static_cast<rom_ext_main_clk_mode_t>(0)), "");
}

}  // namespace
}  // namespace rom_ext_clk_unittest
