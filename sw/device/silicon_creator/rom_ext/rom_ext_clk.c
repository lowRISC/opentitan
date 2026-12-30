// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom_ext/rom_ext_clk.h"

#include <stdint.h>

#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"

#include "hw/top/clkmgr_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

enum {
  kClkmgrBase = TOP_EARLGREY_CLKMGR_BASE_ADDR,
  kRramMacroBase = TOP_EARLGREY_RRAM_MACRO_PRIM_BASE_ADDR,

  // CLK_CFG and CLK_CFG_REGWEN only exist in the closed-source rram_macro, so
  // there is no generated header for them here. The open-source rram_macro has
  // generic registers at these offsets. They have the same lock but no effect
  // on the clock.
  kRramMacroClkCfgRegOffset = 0x4,
  kRramMacroClkCfgRegwenRegOffset = 0x28,

  // The RRAM controller clock is the main clock divided by this value plus 1.
  // It has the same frequency in both modes.
  kRramClkCfgFast = 1,
  kRramClkCfgSlow = 0,

  // Tolerance of the main clock measurement in percent of the nominal count.
  // The main clock and the always-on clock are accurate to 3% each. Clock
  // jitter slows down the main clock by up to 20%. Software can turn jitter on
  // and off at any time, so the lower threshold always accounts for it.
  // The ranges of the two modes do not overlap.
  kMeasToleranceHiPercent = 7,
  kMeasToleranceLoPercent = 25,
};

/**
 * Sets the thresholds of the main clock measurement.
 *
 * This leaves the enable of the measurement unchanged.
 *
 * @param freq_hz Nominal frequency of the main clock.
 */
static void main_clk_measure_configure(uint32_t freq_hz) {
  uint32_t count = freq_hz / (uint32_t)kClockFreqAonHz;
  uint32_t hi = count + count * kMeasToleranceHiPercent / 100 + 1;
  uint32_t lo = count - count * kMeasToleranceLoPercent / 100 - 1;

  uint32_t thresholds =
      bitfield_field32_write(0, CLKMGR_MAIN_MEAS_CTRL_SHADOWED_HI_FIELD, hi);
  thresholds = bitfield_field32_write(
      thresholds, CLKMGR_MAIN_MEAS_CTRL_SHADOWED_LO_FIELD, lo);

  sec_mmio_write32_shadowed(
      kClkmgrBase + CLKMGR_MAIN_MEAS_CTRL_SHADOWED_REG_OFFSET, thresholds);
}

void rom_ext_clk_init(rom_ext_main_clk_mode_t mode) {
  uint32_t main_clk_div;
  uint32_t rram_clk_cfg;
  uint32_t freq_hz = (uint32_t)kClockFreqCpuHz;

  switch (launder32(mode)) {
    case kRomExtMainClkModeFast:
      HARDENED_CHECK_EQ(mode, kRomExtMainClkModeFast);
      main_clk_div = kMultiBitBool4False;
      rram_clk_cfg = kRramClkCfgFast;
      break;
    case kRomExtMainClkModeSlow:
      HARDENED_CHECK_EQ(mode, kRomExtMainClkModeSlow);
      main_clk_div = kMultiBitBool4True;
      rram_clk_cfg = kRramClkCfgSlow;
      freq_hz /= 2;
      break;
    default:
      HARDENED_TRAP();
      OT_UNREACHABLE();
  }

  // This follows the supported sequence in the clkmgr documentation. The
  // measurement is disabled and unlocked after a reset, so there is no need to
  // disable it first. It stays unlocked for owner firmware.
  //
  // The RRAM macro divider must change after the main clock divider. In the
  // other order, the RRAM controller clock would be twice as fast as allowed
  // until the main clock slows down. In fast mode, both writes keep the reset
  // values.
  sec_mmio_write32(kClkmgrBase + CLKMGR_MAIN_CLK_DIV_REG_OFFSET, main_clk_div);
  main_clk_measure_configure(freq_hz);
  sec_mmio_write32(kRramMacroBase + kRramMacroClkCfgRegOffset, rram_clk_cfg);
  sec_mmio_write32(kClkmgrBase + CLKMGR_MAIN_CLK_DIV_REGWEN_REG_OFFSET, 0);
  sec_mmio_write32(kRramMacroBase + kRramMacroClkCfgRegwenRegOffset, 0);
}
