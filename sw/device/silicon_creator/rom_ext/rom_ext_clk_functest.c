// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdbool.h>
#include <stdint.h>

#include "hw/top/dt/api.h"
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/dif/dif_aon_timer.h"
#include "sw/device/lib/dif/dif_clkmgr.h"
#include "sw/device/lib/dif/dif_pwrmgr.h"
#include "sw/device/lib/dif/dif_rram_ctrl.h"
#include "sw/device/lib/dif/dif_rstmgr.h"
#include "sw/device/lib/dif/dif_rv_plic.h"
#include "sw/device/lib/dif/dif_sensor_ctrl.h"
#include "sw/device/lib/runtime/hart.h"
#include "sw/device/lib/runtime/ibex.h"
#include "sw/device/lib/runtime/irq.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/aon_timer_testutils.h"
#include "sw/device/lib/testing/pwrmgr_testutils.h"
#include "sw/device/lib/testing/rram_ctrl_testutils.h"
#include "sw/device/lib/testing/rstmgr_testutils.h"
#include "sw/device/lib/testing/rv_plic_testutils.h"
#include "sw/device/lib/testing/sensor_ctrl_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/rom_ext/rom_ext_clk.h"

#include "hw/top/clkmgr_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

OTTF_DEFINE_TEST_CONFIG();

/**
 * This test runs the clock setup of ROM_EXT from RRAM, in slow mode after the
 * power-on reset and in fast mode after a software reset.
 *
 * In each mode it checks that
 * - the dividers, their locks and the measurement thresholds have the expected
 *   values, and the measurement is neither enabled nor locked,
 * - writes to the locked registers have no effect,
 * - RRAM can be programmed and read,
 * - the clock measurement, once enabled, has no error with the thresholds of
 *   ROM_EXT, with and without clock jitter, and
 *   after a normal sleep in which the main clock stops.
 */

enum {
  // See rom_ext_clk.c.
  kRramMacroClkCfgRegOffset = 0x4,
  kRramMacroClkCfgRegwenRegOffset = 0x28,

  kRramPage = 3000,
  kRramRegion = 0,
  kRramWords = 8,

  // 100 us are 20 measurements.
  kMeasurementMicros = 100,
  kSleepMicros = 200,
};

static dif_clkmgr_t clkmgr;
static dif_pwrmgr_t pwrmgr;
static dif_aon_timer_t aon_timer;
static dif_rv_plic_t rv_plic;
static dif_rram_ctrl_state_t rram_ctrl;
static dif_pwrmgr_request_sources_t wakeup_sources;
static uint32_t rram_address;

static volatile bool isr_entered;

bool ottf_handle_irq(uint32_t *exc_info, dt_instance_id_t devid,
                     dif_rv_plic_irq_id_t irq_id) {
  if (devid == dt_pwrmgr_instance_id(kDtPwrmgr) &&
      irq_id == dt_pwrmgr_irq_to_plic_id(kDtPwrmgr, kDtPwrmgrIrqWakeup)) {
    CHECK_DIF_OK(dif_pwrmgr_irq_acknowledge(&pwrmgr, kDtPwrmgrIrqWakeup));
    isr_entered = true;
    return true;
  }
  return false;
}

static void check_reg(uint32_t base, uint32_t offset, uint32_t exp) {
  uint32_t got =
      mmio_region_read32(mmio_region_from_addr(base), (ptrdiff_t)offset);
  CHECK(got == exp, "Register 0x%x: got 0x%x, expected 0x%x", base + offset,
        got, exp);
}

static void try_write(uint32_t base, uint32_t offset, uint32_t value) {
  mmio_region_write32(mmio_region_from_addr(base), (ptrdiff_t)offset, value);
}

static void check_config(bool slow, bool measure) {
  const uint32_t kClkmgrBase = TOP_EARLGREY_CLKMGR_BASE_ADDR;
  const uint32_t kRramMacroBase = TOP_EARLGREY_RRAM_MACRO_PRIM_BASE_ADDR;
  check_reg(kClkmgrBase, CLKMGR_MAIN_CLK_DIV_REG_OFFSET,
            slow ? kMultiBitBool4True : kMultiBitBool4False);
  check_reg(kRramMacroBase, kRramMacroClkCfgRegOffset, slow ? 0 : 1);
  check_reg(kClkmgrBase, CLKMGR_MAIN_MEAS_CTRL_EN_REG_OFFSET,
            measure ? kMultiBitBool4True : kMultiBitBool4False);
  check_reg(kClkmgrBase, CLKMGR_MAIN_CLK_DIV_REGWEN_REG_OFFSET, 0);
  check_reg(kRramMacroBase, kRramMacroClkCfgRegwenRegOffset, 0);
  check_reg(kClkmgrBase, CLKMGR_MEASURE_CTRL_REGWEN_REG_OFFSET, 1);

  // The nominal counts are 500 and 250 in simulation.
  uint32_t count = (uint32_t)(kClockFreqCpuHz / kClockFreqAonHz);
  if (slow) {
    count /= 2;
  }
  uint32_t thresholds =
      mmio_region_read32(mmio_region_from_addr(kClkmgrBase),
                         CLKMGR_MAIN_MEAS_CTRL_SHADOWED_REG_OFFSET);
  uint32_t hi = bitfield_field32_read(thresholds,
                                      CLKMGR_MAIN_MEAS_CTRL_SHADOWED_HI_FIELD);
  uint32_t lo = bitfield_field32_read(thresholds,
                                      CLKMGR_MAIN_MEAS_CTRL_SHADOWED_LO_FIELD);
  CHECK(hi > count && hi < count + count / 5, "hi: %u, count: %u", hi, count);
  CHECK(lo < count - count / 5 && lo > count / 2, "lo: %u, count: %u", lo,
        count);
}

static void check_locks(bool slow) {
  try_write(TOP_EARLGREY_CLKMGR_BASE_ADDR, CLKMGR_MAIN_CLK_DIV_REG_OFFSET,
            slow ? kMultiBitBool4False : kMultiBitBool4True);
  try_write(TOP_EARLGREY_RRAM_MACRO_PRIM_BASE_ADDR, kRramMacroClkCfgRegOffset,
            slow ? 1 : 0);
  check_config(slow, /*measure=*/false);
}

static void check_no_clk_errors(void) {
  dif_clkmgr_recov_err_codes_t recov_codes;
  CHECK_DIF_OK(dif_clkmgr_recov_err_code_get_codes(&clkmgr, &recov_codes));
  CHECK(recov_codes == 0, "recov_err_code 0x%x", recov_codes);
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

static void normal_sleep(void) {
  isr_entered = false;
  uint32_t sleep_cycles = 0;
  CHECK_STATUS_OK(aon_timer_testutils_get_aon_cycles_32_from_us(kSleepMicros,
                                                                &sleep_cycles));
  CHECK_STATUS_OK(aon_timer_testutils_wakeup_config(&aon_timer, sleep_cycles));
  // All clocks but the always-on clock stop.
  CHECK_STATUS_OK(pwrmgr_testutils_enable_low_power(
      &pwrmgr, wakeup_sources,
      kDifPwrmgrDomainOptionUsbClockInActivePower |
          kDifPwrmgrDomainOptionMainPowerInLowPower));
  wait_for_interrupt();
  CHECK(isr_entered);
  CHECK_STATUS_OK(aon_timer_testutils_shutdown(&aon_timer));
  CHECK_DIF_OK(dif_pwrmgr_wakeup_reason_clear(&pwrmgr));
}

static void run_mode(bool slow) {
  sec_mmio_init();
  rom_ext_clk_init(slow ? kRomExtMainClkModeSlow : kRomExtMainClkModeFast);
  sec_mmio_check_values(/*rnd_offset=*/0);

  check_config(slow, /*measure=*/false);
  check_locks(slow);
  check_rram(/*seed=*/slow ? 1 : 2);

  // Enable the measurement like owner firmware, with the thresholds of ROM_EXT.
  try_write(TOP_EARLGREY_CLKMGR_BASE_ADDR, CLKMGR_MAIN_MEAS_CTRL_EN_REG_OFFSET,
            kMultiBitBool4True);
  CHECK_DIF_OK(dif_clkmgr_jitter_set_enabled(&clkmgr, kDifToggleDisabled));
  busy_spin_micros(kMeasurementMicros);
  check_no_clk_errors();
  CHECK_DIF_OK(dif_clkmgr_jitter_set_enabled(&clkmgr, kDifToggleEnabled));
  busy_spin_micros(kMeasurementMicros);
  check_no_clk_errors();

  LOG_INFO("Enter normal sleep");
  normal_sleep();
  busy_spin_micros(kMeasurementMicros);
  check_no_clk_errors();
  check_config(slow, /*measure=*/true);
}

bool test_main(void) {
  irq_global_ctrl(true);
  irq_external_ctrl(true);

  dif_sensor_ctrl_t sensor_ctrl;
  dif_rstmgr_t rstmgr;
  CHECK_DIF_OK(dif_clkmgr_init_from_dt(kDtClkmgr, &clkmgr));
  CHECK_DIF_OK(dif_pwrmgr_init_from_dt(kDtPwrmgr, &pwrmgr));
  CHECK_DIF_OK(dif_aon_timer_init_from_dt(kDtAonTimer, &aon_timer));
  CHECK_DIF_OK(dif_rv_plic_init_from_dt(kDtRvPlic, &rv_plic));
  CHECK_DIF_OK(dif_sensor_ctrl_init_from_dt(kDtSensorCtrl, &sensor_ctrl));
  CHECK_DIF_OK(dif_rstmgr_init_from_dt(kDtRstmgr, &rstmgr));
  CHECK_DIF_OK(dif_rram_ctrl_init_state(
      &rram_ctrl,
      mmio_region_from_addr(TOP_EARLGREY_RRAM_CTRL_CORE_BASE_ADDR)));
  CHECK_STATUS_OK(rram_ctrl_testutils_wait_for_init(&rram_ctrl));
  CHECK_STATUS_OK(rram_ctrl_testutils_data_region_setup(
      &rram_ctrl, kRramPage, kRramRegion, /*region_size=*/1, &rram_address));

  CHECK_DIF_OK(dif_pwrmgr_find_request_source(
      &pwrmgr, kDifPwrmgrReqTypeWakeup, dt_aon_timer_instance_id(kDtAonTimer),
      kDtAonTimerWakeupWkupReq, &wakeup_sources));
  dif_rv_plic_irq_id_t irq_id =
      dt_pwrmgr_irq_to_plic_id(kDtPwrmgr, kDtPwrmgrIrqWakeup);
  rv_plic_testutils_irq_range_enable(&rv_plic, kTopEarlgreyPlicTargetIbex0,
                                     irq_id, irq_id);
  CHECK_DIF_OK(dif_pwrmgr_irq_set_enabled(&pwrmgr, kDtPwrmgrIrqWakeup,
                                          kDifToggleEnabled));

  IBEX_SPIN_FOR(sensor_ctrl_ast_init_done(&sensor_ctrl), 1000);

  dif_rstmgr_reset_info_bitfield_t rst_info = rstmgr_testutils_reason_get();
  rstmgr_testutils_reason_clear();

  if (rst_info & kDifRstmgrResetInfoPor) {
    LOG_INFO("Check slow mode");
    run_mode(/*slow=*/true);
    LOG_INFO("Return to fast mode with a reset");
    CHECK_DIF_OK(dif_rstmgr_software_device_reset(&rstmgr));
    wait_for_interrupt();
    return false;
  }

  CHECK(rst_info == kDifRstmgrResetInfoSw, "Unexpected reset info 0x%x",
        rst_info);
  LOG_INFO("Check fast mode");
  run_mode(/*slow=*/false);
  return true;
}
