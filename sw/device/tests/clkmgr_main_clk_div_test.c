// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "hw/top/dt/api.h"
#include "hw/top/dt/clkmgr.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/dif/dif_clkmgr.h"
#include "sw/device/lib/dif/dif_rram_ctrl.h"
#include "sw/device/lib/dif/dif_rstmgr.h"
#include "sw/device/lib/runtime/hart.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/clkmgr_testutils.h"
#include "sw/device/lib/testing/rram_ctrl_testutils.h"
#include "sw/device/lib/testing/rstmgr_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"

#include "hw/top/clkmgr_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

OTTF_DEFINE_TEST_CONFIG();

/**
 * This test divides the main clock by 2 while it runs from RRAM, and returns to
 * the undivided clock with a reset.
 *
 * The clock of the TSMC RRAM Controller (TRC) must be half of the undivided
 * main clock in both modes. The test therefore changes the divider of
 * rram_macro together with that of clkmgr.
 *
 * In each mode the test programs and reads RRAM, and checks that the clock
 * measurement has no error with matching thresholds. It also checks that
 * neither divider can change once it is locked, and that the reset releases the
 * locks.
 */

enum {
  // CLK_CFG and CLK_CFG_REGWEN only exist in the closed-source rram_macro, so
  // there is no generated header for them here. The open-source rram_macro has
  // generic registers at these offsets. They have the same lock but no effect
  // on the clock.
  kRramMacroClkCfgRegOffset = 0x4,
  kRramMacroClkCfgRegwenRegOffset = 0x28,

  kRramPage = 3000,
  kRramRegion = 0,
  kRramWords = 8,

  kMeasurementMicros = 100,
};

static dif_clkmgr_t clkmgr;
static dif_rram_ctrl_state_t rram_ctrl;
static mmio_region_t clkmgr_base;
static mmio_region_t rram_macro_base;
static dif_clkmgr_measure_clock_t main_meas_clock;
static uint32_t rram_address;

static uint32_t read_main_clk_div(void) {
  return mmio_region_read32(clkmgr_base, CLKMGR_MAIN_CLK_DIV_REG_OFFSET);
}

static uint32_t read_trc_clk_div(void) {
  return mmio_region_read32(rram_macro_base, kRramMacroClkCfgRegOffset);
}

// The main clock is already divided when the processor issues its next access.
static void divide_main_clk(void) {
  mmio_region_write32(clkmgr_base, CLKMGR_MAIN_CLK_DIV_REG_OFFSET,
                      kMultiBitBool4True);
}

// This must follow after `divide_main_clk()`. In the other order the TRC clock
// would be twice as fast as intended until the main clock slows down.
static void adjust_trc_clk(void) {
  mmio_region_write32(rram_macro_base, kRramMacroClkCfgRegOffset, 0);
}

static void lock_clk_dividers(void) {
  mmio_region_write32(clkmgr_base, CLKMGR_MAIN_CLK_DIV_REGWEN_REG_OFFSET, 0);
  mmio_region_write32(clkmgr_base, CLKMGR_MAIN_CLK_DIV_REG_OFFSET,
                      kMultiBitBool4False);
  CHECK(read_main_clk_div() == kMultiBitBool4True);

  mmio_region_write32(rram_macro_base, kRramMacroClkCfgRegwenRegOffset, 0);
  mmio_region_write32(rram_macro_base, kRramMacroClkCfgRegOffset, 1);
  CHECK(read_trc_clk_div() == 0);
}

static void enable_measurement(bool slow) {
  uint32_t count = (uint32_t)udiv64_slow(dt_clock_frequency(kDtClockMain),
                                         dt_clock_frequency(kDtClockAon), NULL);
  if (slow) {
    count /= 2;
  }
  // The clocks have an accuracy of 3% each.
  uint32_t variability = count * 5 / 100 + 2;
  CHECK_STATUS_OK(clkmgr_testutils_enable_clock_count(
      &clkmgr, main_meas_clock, count - variability, count + variability));
}

static void disable_measurement(void) {
  CHECK_DIF_OK(dif_clkmgr_disable_measure_counts(&clkmgr, main_meas_clock));
  // The measurement must be off for a few cycles of the always-on clock before
  // it is enabled again.
  busy_spin_micros(kMeasurementMicros);
}

static void check_measurement(void) {
  busy_spin_micros(kMeasurementMicros);
  dif_clkmgr_recov_err_codes_t codes;
  CHECK_DIF_OK(dif_clkmgr_recov_err_code_get_codes(&clkmgr, &codes));
  CHECK(codes == 0, "recov_err_code 0x%x", codes);
  dif_clkmgr_fatal_err_codes_t fatal_codes;
  CHECK_DIF_OK(dif_clkmgr_fatal_err_code_get_codes(&clkmgr, &fatal_codes));
  CHECK(fatal_codes == 0, "fatal_err_code 0x%x", fatal_codes);
}

static void check_rram(uint32_t seed) {
  uint32_t wr_data[kRramWords];
  uint32_t rd_data[kRramWords];
  for (uint32_t i = 0; i < kRramWords; ++i) {
    wr_data[i] = seed * 0x01234567u + i;
  }
  CHECK_STATUS_OK(rram_ctrl_testutils_write(&rram_ctrl, rram_address, wr_data,
                                            kDifRramCtrlPartitionTypeData,
                                            kRramWords));
  CHECK_STATUS_OK(rram_ctrl_testutils_read(&rram_ctrl, rram_address, rd_data,
                                           kDifRramCtrlPartitionTypeData,
                                           kRramWords, /*delay=*/0));
  CHECK_ARRAYS_EQ(rd_data, wr_data, kRramWords);
}

static void check_fast_mode(uint32_t seed) {
  CHECK(read_main_clk_div() == kMultiBitBool4False);
  CHECK(mmio_region_read32(clkmgr_base,
                           CLKMGR_MAIN_CLK_DIV_REGWEN_REG_OFFSET) == 1);
  CHECK(read_trc_clk_div() == 1);
  CHECK(mmio_region_read32(rram_macro_base, kRramMacroClkCfgRegwenRegOffset) ==
        1);
  check_rram(seed);
  enable_measurement(/*slow=*/false);
  check_measurement();
}

bool test_main(void) {
  dt_clkmgr_t clkmgr_dt = (dt_clkmgr_t)0;
  CHECK_DIF_OK(dif_clkmgr_init_from_dt(clkmgr_dt, &clkmgr));
  clkmgr_base = mmio_region_from_addr(TOP_EARLGREY_CLKMGR_BASE_ADDR);
  rram_macro_base =
      mmio_region_from_addr(TOP_EARLGREY_RRAM_MACRO_PRIM_BASE_ADDR);
  CHECK_DIF_OK(dif_rram_ctrl_init_state(
      &rram_ctrl,
      mmio_region_from_addr(TOP_EARLGREY_RRAM_CTRL_CORE_BASE_ADDR)));
  CHECK_STATUS_OK(rram_ctrl_testutils_wait_for_init(&rram_ctrl));
  CHECK_STATUS_OK(rram_ctrl_testutils_data_region_setup(
      &rram_ctrl, kRramPage, kRramRegion, /*region_size=*/1, &rram_address));

  size_t num_clocks = dt_clkmgr_measurable_clock_count(clkmgr_dt);
  size_t clk = 0;
  while (clk < num_clocks &&
         dt_clkmgr_measurable_clock(clkmgr_dt, clk).clock != kDtClockMain) {
    ++clk;
  }
  CHECK(clk < num_clocks);
  main_meas_clock = (dif_clkmgr_measure_clock_t)clk;

  // The thresholds do not account for jitter.
  CHECK_DIF_OK(dif_clkmgr_jitter_set_enabled(&clkmgr, kDifToggleDisabled));

  dif_rstmgr_t rstmgr;
  CHECK_DIF_OK(dif_rstmgr_init_from_dt((dt_rstmgr_t)0, &rstmgr));
  dif_rstmgr_reset_info_bitfield_t rst_info = rstmgr_testutils_reason_get();
  rstmgr_testutils_reason_clear();

  if (rst_info & kDifRstmgrResetInfoPor) {
    LOG_INFO("Check fast mode");
    check_fast_mode(/*seed=*/1);

    // This is the supported sequence in the clkmgr documentation. No RRAM
    // program operation is in progress.
    LOG_INFO("Switch to slow mode");
    disable_measurement();
    divide_main_clk();
    enable_measurement(/*slow=*/true);
    adjust_trc_clk();
    lock_clk_dividers();
    CHECK_DIF_OK(dif_clkmgr_measure_ctrl_disable(&clkmgr));

    check_rram(/*seed=*/2);
    check_measurement();

    LOG_INFO("Return to fast mode with a reset");
    CHECK_DIF_OK(dif_rstmgr_software_device_reset(&rstmgr));
    wait_for_interrupt();
    return false;
  }

  CHECK(rst_info == kDifRstmgrResetInfoSw, "Unexpected reset info 0x%x",
        rst_info);
  LOG_INFO("Check fast mode after the reset");
  check_fast_mode(/*seed=*/3);
  return true;
}
