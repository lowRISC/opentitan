// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "hw/top/dt/aon_timer.h"
#include "hw/top/dt/clkmgr.h"
#include "hw/top/dt/pwrmgr.h"
#include "hw/top/dt/rstmgr.h"
#include "hw/top/dt/sensor_ctrl.h"
#include "hw/top/dt/uart.h"
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/base/status.h"
#include "sw/device/lib/dif/dif_aon_timer.h"
#include "sw/device/lib/dif/dif_base.h"
#include "sw/device/lib/dif/dif_clkmgr.h"
#include "sw/device/lib/dif/dif_pwrmgr.h"
#include "sw/device/lib/dif/dif_rstmgr.h"
#include "sw/device/lib/dif/dif_sensor_ctrl.h"
#include "sw/device/lib/runtime/hart.h"
#include "sw/device/lib/runtime/ibex.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/aon_timer_testutils.h"
#include "sw/device/lib/testing/pwrmgr_testutils.h"
#include "sw/device/lib/testing/ret_sram_testutils.h"
#include "sw/device/lib/testing/rstmgr_testutils.h"
#include "sw/device/lib/testing/sensor_ctrl_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"

#include "hw/top/clkmgr_regs.h"  // Generated.
#include "hw/top/rstmgr_regs.h"  // Generated.

/**
 * CLKMGR & RSTMGR Deep-Sleep Power-Domain Split Test
 *
 * Verifies the split clock and reset manager contract across deep sleep:
 *
 * Primary-partition CSRs (reset by deep sleep):
 * - CLKMGR: JITTER_ENABLE, JITTER_REGWEN, EXTCLK_CTRL, EXTCLK_CTRL_REGWEN,
 *   *_MEAS_CTRL_EN, *_MEAS_CTRL_SHADOWED thresholds, MEASURE_CTRL_REGWEN,
 *   CLK_ENABLES (all non-UART gateable clocks), and CLK_HINTS.
 * - RSTMGR: SW_RST_CTRL_N and SW_RST_REGWEN for all software-resettable blocks.
 *
 * Secondary-partition CSRs (retained in AON across deep sleep):
 * - RSTMGR: RESET_INFO (LOW_POWER_EXIT), ALERT_INFO_CTRL (EN and INDEX),
 *   ALERT_REGWEN, CPU_INFO_CTRL (EN and INDEX), and CPU_REGWEN.
 *
 * External ROM / `test_rom` assumptions across deep sleep (see
 * `sw/device/silicon_creator/rom/rom_start.S`,
 * `sw/device/lib/testing/test_rom/test_rom_start.S`, and
 * `sw/device/silicon_creator/lib/drivers/rstmgr.c`):
 * - `CREATOR_SW_CFG_AST_INIT_EN == kMultiBitBool4True` is required so AST init
 *   completes (`sensor_ctrl_ast_init_done()` and `calib_rdy`). When
 *   `CREATOR_SW_CFG_JITTER_EN != kMultiBitBool4False`, both ROM and `test_rom`
 *   write `kMultiBitBool4True` to `CLKMGR.JITTER_ENABLE` on every boot
 *   (including `LOW_POWER_EXIT`) and leave `JITTER_REGWEN` unlocked; otherwise
 *   hardware resets `JITTER_ENABLE` to `kMultiBitBool4False`.
 * - When enabled per-byte in `OWNER_SW_CFG_ROM_RSTMGR_INFO_EN`, ROM writes
 *   `RSTMGR.ALERT_INFO_CTRL` and `RSTMGR.CPU_INFO_CTRL` (`EN=1, INDEX=0`) with
 *   raw stores on every boot (`test_rom` does not touch them); because this
 *   test locks `ALERT_REGWEN` and `CPU_REGWEN` before deep sleep, hardware
 *   ignores those writes.
 * - `rstmgr_info_en_check()` skips comparing `ALERT_INFO_CTRL.EN` and
 *   `CPU_INFO_CTRL.EN` against OTP on low-power exits. Because this test sets
 *   `EN=1, INDEX=1` and locks both `REGWEN`s regardless of OTP, a stricter
 *   check would fail boot (on `EN` when disabled in OTP, or on `INDEX`/lock
 *   state even when enabled).
 * - ROM and `test_rom` copy `RSTMGR.RESET_INFO` to retention SRAM before OTTF
 *   runs, and `.clear_reset_reason = true` clears the hardware register on
 *   startup so `POR` does not stick across wakeup when
 *   `OWNER_SW_CFG_ROM_PRESERVE_RESET_REASON_EN` is enabled.
 *   `CREATOR_SW_CFG_RET_RAM_RESET_MASK` must not include `LOW_POWER_EXIT` so
 *   retention SRAM scratch values survive wakeup.
 */

OTTF_DEFINE_TEST_CONFIG(.clear_reset_reason = true);

static const dt_clkmgr_t kClkmgrDt = (dt_clkmgr_t)0;
static_assert(kDtClkmgrCount >= 1, "this test expects a clkmgr");
static const dt_rstmgr_t kRstmgrDt = (dt_rstmgr_t)0;
static_assert(kDtRstmgrCount >= 1, "this test expects a rstmgr");
static const dt_pwrmgr_t kPwrmgrDt = (dt_pwrmgr_t)0;
static_assert(kDtPwrmgrCount == 1, "this test expects a pwrmgr");
static const dt_aon_timer_t kAonTimerDt = (dt_aon_timer_t)0;
static_assert(kDtAonTimerCount == 1, "this test expects an aon_timer");
static const dt_sensor_ctrl_t kSensorCtrlDt = (dt_sensor_ctrl_t)0;
static_assert(kDtSensorCtrlCount >= 1, "this test expects a sensor_ctrl");

#if RSTMGR_SW_RST_CTRL_N_MULTIREG_COUNT > 1
static_assert(RSTMGR_SW_RST_CTRL_N_1_REG_OFFSET -
                      RSTMGR_SW_RST_CTRL_N_0_REG_OFFSET ==
                  4,
              "Expected 4-byte stride between SW_RST_CTRL_N registers");
#endif

enum {
  // Retention SRAM scratch layout:
  // [0]: initial JITTER_ENABLE state observed on POR.
  // [1 + 2*i]: POR default lo threshold for measurable clock i.
  // [2 + 2*i]: POR default hi threshold for measurable clock i.
  kScratchJitterStateIdx = 0,
  kScratchMeasThresholdsBaseIdx = 1,
};

static bool has_uart_gateable_clock(const dif_clkmgr_t *clkmgr,
                                    dif_clkmgr_gateable_clock_t *uart_clk) {
  return dif_clkmgr_find_gateable_clock(clkmgr, dt_uart_instance_id(kDtUart0),
                                        uart_clk) == kDifOk;
}

static ptrdiff_t sw_rst_ctrl_n_offset(size_t index) {
  CHECK(index < RSTMGR_SW_RST_CTRL_N_MULTIREG_COUNT);
#if RSTMGR_SW_RST_CTRL_N_MULTIREG_COUNT > 1
  return RSTMGR_SW_RST_CTRL_N_0_REG_OFFSET + 4 * (ptrdiff_t)index;
#else
  return RSTMGR_SW_RST_CTRL_N_REG_OFFSET;
#endif
}

static uint32_t expected_alert_info_ctrl(void) {
  uint32_t val = bitfield_bit32_write(0, RSTMGR_ALERT_INFO_CTRL_EN_BIT, true);
  return bitfield_field32_write(val, RSTMGR_ALERT_INFO_CTRL_INDEX_FIELD, 1);
}

static uint32_t expected_cpu_info_ctrl(void) {
  uint32_t val = bitfield_bit32_write(0, RSTMGR_CPU_INFO_CTRL_EN_BIT, true);
  return bitfield_field32_write(val, RSTMGR_CPU_INFO_CTRL_INDEX_FIELD, 1);
}

#if OPENTITAN_CLKMGR_HAS_SW_EXTCLK_REGWEN
static uint32_t extclk_ctrl_reset_val(void) {
  uint32_t val = bitfield_field32_write(0, CLKMGR_EXTCLK_CTRL_SEL_FIELD,
                                        kMultiBitBool4False);
  return bitfield_field32_write(val, CLKMGR_EXTCLK_CTRL_HI_SPEED_SEL_FIELD,
                                kMultiBitBool4False);
}

static uint32_t extclk_ctrl_mutated_val(void) {
  // dif_clkmgr_external_clock_set_disabled() keeps SEL=False (so external clock
  // bypass is never requested) while mutating HI_SPEED_SEL from False to True.
  uint32_t val = bitfield_field32_write(0, CLKMGR_EXTCLK_CTRL_SEL_FIELD,
                                        kMultiBitBool4False);
  return bitfield_field32_write(val, CLKMGR_EXTCLK_CTRL_HI_SPEED_SEL_FIELD,
                                kMultiBitBool4True);
}
#endif

static void configure_before_deep_sleep(const dif_clkmgr_t *clkmgr,
                                        const dif_rstmgr_t *rstmgr) {
  // 1. CLKMGR: JITTER_ENABLE & JITTER_REGWEN.
  bool locked = true;
  dif_toggle_t jitter_state = kDifToggleDisabled;
  CHECK_DIF_OK(dif_clkmgr_jitter_enable_is_locked(clkmgr, &locked));
  CHECK(!locked, "Expected JITTER_REGWEN unlocked after POR");
  CHECK_DIF_OK(dif_clkmgr_jitter_get_enabled(clkmgr, &jitter_state));

  uint32_t saved_jitter = (uint32_t)jitter_state;
  CHECK_STATUS_OK(ret_sram_testutils_scratch_write(kScratchJitterStateIdx, 1,
                                                   &saved_jitter));

  dif_toggle_t opposite_jitter =
      dif_bool_to_toggle(!dif_toggle_to_bool(jitter_state));
  CHECK_DIF_OK(dif_clkmgr_jitter_set_enabled(clkmgr, opposite_jitter));
  dif_toggle_t got_jitter = jitter_state;
  CHECK_DIF_OK(dif_clkmgr_jitter_get_enabled(clkmgr, &got_jitter));
  CHECK(got_jitter == opposite_jitter,
        "Expected JITTER_ENABLE to toggle before deep sleep");

  CHECK_DIF_OK(dif_clkmgr_lock_jitter_enable(clkmgr));
  CHECK_DIF_OK(dif_clkmgr_jitter_enable_is_locked(clkmgr, &locked));
  CHECK(locked, "Expected JITTER_REGWEN locked before deep sleep");
  CHECK(dif_clkmgr_jitter_set_enabled(clkmgr, jitter_state) == kDifLocked);

  // Bypass the DIF to confirm hardware blocks writes to JITTER_ENABLE while
  // JITTER_REGWEN is locked.
  multi_bit_bool_t jitter_mubi = jitter_state == kDifToggleEnabled
                                     ? kMultiBitBool4True
                                     : kMultiBitBool4False;
  mmio_region_write32(clkmgr->base_addr, CLKMGR_JITTER_ENABLE_REG_OFFSET,
                      jitter_mubi);
  CHECK_DIF_OK(dif_clkmgr_jitter_get_enabled(clkmgr, &got_jitter));
  CHECK(got_jitter == opposite_jitter,
        "Locked JITTER_REGWEN failed to block direct MMIO write");

  // 2. CLKMGR: EXTCLK_CTRL & EXTCLK_CTRL_REGWEN.
#if OPENTITAN_CLKMGR_HAS_SW_EXTCLK_REGWEN
  uint32_t extclk_reset = extclk_ctrl_reset_val();
  uint32_t extclk_mutated = extclk_ctrl_mutated_val();
  CHECK_DIF_OK(dif_clkmgr_external_clock_control_is_locked(clkmgr, &locked));
  CHECK(!locked, "Expected EXTCLK_CTRL_REGWEN unlocked after POR");
  CHECK(mmio_region_read32(clkmgr->base_addr, CLKMGR_EXTCLK_CTRL_REG_OFFSET) ==
            extclk_reset,
        "Expected EXTCLK_CTRL reset value 0x%x after POR", extclk_reset);

  // Mutate EXTCLK_CTRL safely (SEL remains False, HI_SPEED_SEL becomes True)
  // before locking EXTCLK_CTRL_REGWEN.
  CHECK_DIF_OK(dif_clkmgr_external_clock_set_disabled(clkmgr));
  CHECK(mmio_region_read32(clkmgr->base_addr, CLKMGR_EXTCLK_CTRL_REG_OFFSET) ==
            extclk_mutated,
        "Expected EXTCLK_CTRL mutated value 0x%x before deep sleep",
        extclk_mutated);

  CHECK_DIF_OK(dif_clkmgr_lock_external_clock_control(clkmgr));
  CHECK_DIF_OK(dif_clkmgr_external_clock_control_is_locked(clkmgr, &locked));
  CHECK(locked, "Expected EXTCLK_CTRL_REGWEN locked before deep sleep");
  CHECK(dif_clkmgr_external_clock_set_disabled(clkmgr) == kDifLocked);

  // Bypass the DIF to confirm hardware blocks writes to EXTCLK_CTRL while
  // EXTCLK_CTRL_REGWEN is locked.
  mmio_region_write32(clkmgr->base_addr, CLKMGR_EXTCLK_CTRL_REG_OFFSET,
                      extclk_reset);
  CHECK(mmio_region_read32(clkmgr->base_addr, CLKMGR_EXTCLK_CTRL_REG_OFFSET) ==
            extclk_mutated,
        "Locked EXTCLK_CTRL_REGWEN failed to block direct MMIO write");
#endif

  // 3. CLKMGR: *_MEAS_CTRL_EN, *_MEAS_CTRL_SHADOWED thresholds, and
  // MEASURE_CTRL_REGWEN. Use wide alert-free thresholds (lo=0, hi=mask) that
  // differ from POR defaults so we can verify threshold reset without causing
  // spurious clock measurement alerts.
  dif_toggle_t meas_regwen = kDifToggleDisabled;
  CHECK_DIF_OK(dif_clkmgr_measure_ctrl_get_enable(clkmgr, &meas_regwen));
  CHECK(meas_regwen == kDifToggleEnabled,
        "Expected MEASURE_CTRL_REGWEN unlocked after POR");

  size_t meas_clk_count = dt_clkmgr_measurable_clock_count(kClkmgrDt);
  CHECK(kScratchMeasThresholdsBaseIdx + 2 * meas_clk_count <=
        kRetSramTestutilsScratchSizeAsInts);
  for (size_t i = 0; i < meas_clk_count; ++i) {
    dif_clkmgr_measure_clock_t clk = (dif_clkmgr_measure_clock_t)i;
    dif_toggle_t en = kDifToggleEnabled;
    CHECK_DIF_OK(dif_clkmgr_measure_counts_get_enable(clkmgr, clk, &en));
    CHECK(en == kDifToggleDisabled,
          "Expected clock %u measurement disabled after POR", (uint32_t)i);

    uint32_t por_thresholds[2] = {0, 0};
    CHECK_DIF_OK(dif_clkmgr_measure_counts_get_thresholds(
        clkmgr, clk, &por_thresholds[0], &por_thresholds[1]));
    CHECK_STATUS_OK(ret_sram_testutils_scratch_write(
        kScratchMeasThresholdsBaseIdx + 2 * i, 2, por_thresholds));

    dt_clkmgr_measurable_clk_t info = dt_clkmgr_measurable_clock(kClkmgrDt, i);
    uint32_t test_lo = 0;
    uint32_t test_hi = info.meas_ctrl_shadowed_hi_field.mask;
    CHECK(test_lo != por_thresholds[0] && test_hi != por_thresholds[1],
          "Test thresholds must differ from POR defaults for clock %u",
          (uint32_t)i);

    CHECK_DIF_OK(
        dif_clkmgr_enable_measure_counts(clkmgr, clk, test_lo, test_hi));
    CHECK_DIF_OK(dif_clkmgr_measure_counts_get_enable(clkmgr, clk, &en));
    CHECK(en == kDifToggleEnabled);

    uint32_t got_lo = 0;
    uint32_t got_hi = 0;
    CHECK_DIF_OK(dif_clkmgr_measure_counts_get_thresholds(clkmgr, clk, &got_lo,
                                                          &got_hi));
    CHECK(got_lo == test_lo && got_hi == test_hi,
          "Clock %u thresholds mismatch before deep sleep: got (%u, %u)",
          (uint32_t)i, got_lo, got_hi);
  }

  CHECK_DIF_OK(dif_clkmgr_measure_ctrl_disable(clkmgr));
  CHECK_DIF_OK(dif_clkmgr_measure_ctrl_get_enable(clkmgr, &meas_regwen));
  CHECK(meas_regwen == kDifToggleDisabled,
        "Expected MEASURE_CTRL_REGWEN locked before deep sleep");
  if (meas_clk_count > 0) {
    CHECK(dif_clkmgr_disable_measure_counts(clkmgr, 0) == kDifLocked);

    // Bypass the DIF to confirm hardware blocks writes to *_MEAS_CTRL_EN while
    // MEASURE_CTRL_REGWEN is locked.
    dt_clkmgr_measurable_clk_t info0 = dt_clkmgr_measurable_clock(kClkmgrDt, 0);
    uint32_t disable_val = bitfield_field32_write(
        0, info0.meas_ctrl_en_en_field, kMultiBitBool4False);
    mmio_region_write32(clkmgr->base_addr, (ptrdiff_t)info0.meas_ctrl_en_off,
                        disable_val);
    dif_toggle_t en = kDifToggleDisabled;
    CHECK_DIF_OK(dif_clkmgr_measure_counts_get_enable(clkmgr, 0, &en));
    CHECK(en == kDifToggleEnabled,
          "Locked MEASURE_CTRL_REGWEN failed to block direct MMIO write");
  }

  // 4. CLKMGR: CLK_ENABLES (disable all gateable clocks except UART0's clock
  // so console logging remains functional until WFI).
  dif_clkmgr_gateable_clock_t uart_clk = 0;
  bool skip_uart_clk = has_uart_gateable_clock(clkmgr, &uart_clk);
  size_t gateable_count = dt_clkmgr_gateable_clock_count(kClkmgrDt);
  for (size_t i = 0; i < gateable_count; ++i) {
    dif_clkmgr_gateable_clock_t clk = (dif_clkmgr_gateable_clock_t)i;
    dif_toggle_t en = kDifToggleDisabled;
    CHECK_DIF_OK(dif_clkmgr_gateable_clock_get_enabled(clkmgr, clk, &en));
    CHECK(en == kDifToggleEnabled,
          "Expected gateable clock %u enabled after POR", (uint32_t)i);
    if (skip_uart_clk && clk == uart_clk) {
      continue;
    }
    CHECK_DIF_OK(
        dif_clkmgr_gateable_clock_set_enabled(clkmgr, clk, kDifToggleDisabled));
    CHECK_DIF_OK(dif_clkmgr_gateable_clock_get_enabled(clkmgr, clk, &en));
    CHECK(en == kDifToggleDisabled,
          "Expected gateable clock %u disabled before deep sleep", (uint32_t)i);
  }

  // 5. CLKMGR: CLK_HINTS (disable all transactional clock hints).
  size_t hintable_count = dt_clkmgr_hintable_clock_count(kClkmgrDt);
  for (size_t i = 0; i < hintable_count; ++i) {
    dif_clkmgr_hintable_clock_t clk = (dif_clkmgr_hintable_clock_t)i;
    dif_toggle_t hint = kDifToggleDisabled;
    CHECK_DIF_OK(dif_clkmgr_hintable_clock_get_hint(clkmgr, clk, &hint));
    CHECK(hint == kDifToggleEnabled,
          "Expected hintable clock %u enabled after POR", (uint32_t)i);
    CHECK_DIF_OK(
        dif_clkmgr_hintable_clock_set_hint(clkmgr, clk, kDifToggleDisabled));
    CHECK_DIF_OK(dif_clkmgr_hintable_clock_get_hint(clkmgr, clk, &hint));
    CHECK(hint == kDifToggleDisabled,
          "Expected hintable clock %u disabled before deep sleep", (uint32_t)i);
  }

  // 6. RSTMGR: SW_RST_CTRL_N & SW_RST_REGWEN (hold all software-resettable
  // peripherals in reset and lock their REGWENs).
  size_t sw_rst_count = dt_rstmgr_sw_reset_count(kRstmgrDt);
  for (size_t i = 0; i < sw_rst_count; ++i) {
    dif_rstmgr_peripheral_t periph = (dif_rstmgr_peripheral_t)i;
    bool held = true;
    CHECK_DIF_OK(dif_rstmgr_reset_is_locked(rstmgr, periph, &locked));
    CHECK(!locked, "Expected SW_RST_REGWEN[%u] unlocked after POR",
          (uint32_t)i);
    CHECK_DIF_OK(dif_rstmgr_software_reset_is_held(rstmgr, periph, &held));
    CHECK(!held, "Expected SW_RST_CTRL_N[%u] released after POR", (uint32_t)i);

    CHECK_DIF_OK(
        dif_rstmgr_software_reset(rstmgr, periph, kDifRstmgrSoftwareResetHold));
    CHECK_DIF_OK(dif_rstmgr_software_reset_is_held(rstmgr, periph, &held));
    CHECK(held, "Expected SW_RST_CTRL_N[%u] held before deep sleep",
          (uint32_t)i);

    CHECK_DIF_OK(dif_rstmgr_reset_lock(rstmgr, periph));
    CHECK_DIF_OK(dif_rstmgr_reset_is_locked(rstmgr, periph, &locked));
    CHECK(locked, "Expected SW_RST_REGWEN[%u] locked before deep sleep",
          (uint32_t)i);
    CHECK(dif_rstmgr_software_reset(
              rstmgr, periph, kDifRstmgrSoftwareResetRelease) == kDifLocked);

    // Bypass the DIF to verify hardware blocks releasing SW_RST_CTRL_N while
    // SW_RST_REGWEN is locked.
    mmio_region_write32(rstmgr->base_addr, sw_rst_ctrl_n_offset(i), 1);
    CHECK_DIF_OK(dif_rstmgr_software_reset_is_held(rstmgr, periph, &held));
    CHECK(held, "Locked SW_RST_REGWEN[%u] failed to block direct MMIO write",
          (uint32_t)i);
  }

  // 7. RSTMGR AON secondary-partition CSRs: configure both EN=1 and non-zero
  // INDEX=1 before locking ALERT_REGWEN and CPU_REGWEN. A non-zero INDEX
  // distinguishes hardware retention across deep sleep from ROM re-enabling
  // EN=1 with INDEX=0 when OWNER_SW_CFG_ROM_RSTMGR_INFO_EN is set in OTP.
  CHECK(bitfield_bit32_read(
      mmio_region_read32(rstmgr->base_addr, RSTMGR_ALERT_REGWEN_REG_OFFSET),
      RSTMGR_ALERT_REGWEN_EN_BIT));
  CHECK(bitfield_bit32_read(
      mmio_region_read32(rstmgr->base_addr, RSTMGR_CPU_REGWEN_REG_OFFSET),
      RSTMGR_CPU_REGWEN_EN_BIT));

  uint32_t alert_ctrl = expected_alert_info_ctrl();
  uint32_t cpu_ctrl = expected_cpu_info_ctrl();
  mmio_region_write32(rstmgr->base_addr, RSTMGR_ALERT_INFO_CTRL_REG_OFFSET,
                      alert_ctrl);
  mmio_region_write32(rstmgr->base_addr, RSTMGR_CPU_INFO_CTRL_REG_OFFSET,
                      cpu_ctrl);
  CHECK(mmio_region_read32(rstmgr->base_addr,
                           RSTMGR_ALERT_INFO_CTRL_REG_OFFSET) == alert_ctrl);
  CHECK(mmio_region_read32(rstmgr->base_addr,
                           RSTMGR_CPU_INFO_CTRL_REG_OFFSET) == cpu_ctrl);
  dif_toggle_t info_en = kDifToggleDisabled;
  CHECK_DIF_OK(dif_rstmgr_alert_info_get_enabled(rstmgr, &info_en));
  CHECK(info_en == kDifToggleEnabled);
  CHECK_DIF_OK(dif_rstmgr_cpu_info_get_enabled(rstmgr, &info_en));
  CHECK(info_en == kDifToggleEnabled);

  mmio_region_write32(rstmgr->base_addr, RSTMGR_ALERT_REGWEN_REG_OFFSET, 0);
  mmio_region_write32(rstmgr->base_addr, RSTMGR_CPU_REGWEN_REG_OFFSET, 0);
  CHECK(!bitfield_bit32_read(
      mmio_region_read32(rstmgr->base_addr, RSTMGR_ALERT_REGWEN_REG_OFFSET),
      RSTMGR_ALERT_REGWEN_EN_BIT));
  CHECK(!bitfield_bit32_read(
      mmio_region_read32(rstmgr->base_addr, RSTMGR_CPU_REGWEN_REG_OFFSET),
      RSTMGR_CPU_REGWEN_EN_BIT));
  CHECK(dif_rstmgr_alert_info_set_enabled(rstmgr, kDifToggleDisabled) ==
        kDifLocked);
  CHECK(dif_rstmgr_cpu_info_set_enabled(rstmgr, kDifToggleDisabled) ==
        kDifLocked);

  // Bypass the DIF to verify hardware enforces ALERT_REGWEN and CPU_REGWEN
  // locks before deep sleep.
  mmio_region_write32(rstmgr->base_addr, RSTMGR_ALERT_INFO_CTRL_REG_OFFSET, 0);
  mmio_region_write32(rstmgr->base_addr, RSTMGR_CPU_INFO_CTRL_REG_OFFSET, 0);
  CHECK(mmio_region_read32(rstmgr->base_addr,
                           RSTMGR_ALERT_INFO_CTRL_REG_OFFSET) == alert_ctrl,
        "Locked ALERT_REGWEN failed to block direct MMIO write before sleep");
  CHECK(mmio_region_read32(rstmgr->base_addr,
                           RSTMGR_CPU_INFO_CTRL_REG_OFFSET) == cpu_ctrl,
        "Locked CPU_REGWEN failed to block direct MMIO write before sleep");
}

static void verify_after_deep_sleep(const dif_clkmgr_t *clkmgr,
                                    const dif_rstmgr_t *rstmgr) {
  // 1. CLKMGR: JITTER_REGWEN reset to unlocked & JITTER_ENABLE restored to
  // initial boot state.
  bool locked = true;
  uint32_t saved_jitter = 0;
  CHECK_STATUS_OK(ret_sram_testutils_scratch_read(kScratchJitterStateIdx, 1,
                                                  &saved_jitter));
  dif_toggle_t expected_jitter = (dif_toggle_t)saved_jitter;

  CHECK_DIF_OK(dif_clkmgr_jitter_enable_is_locked(clkmgr, &locked));
  CHECK(!locked, "Expected JITTER_REGWEN unlocked after deep sleep");

  dif_toggle_t opposite_jitter =
      dif_bool_to_toggle(!dif_toggle_to_bool(expected_jitter));
  dif_toggle_t got_jitter = opposite_jitter;
  CHECK_DIF_OK(dif_clkmgr_jitter_get_enabled(clkmgr, &got_jitter));
  CHECK(got_jitter == expected_jitter,
        "Expected JITTER_ENABLE=%d after deep sleep, got %d", expected_jitter,
        got_jitter);

  // Confirm JITTER_ENABLE is writable again after wakeup.
  CHECK_DIF_OK(dif_clkmgr_jitter_set_enabled(clkmgr, opposite_jitter));
  CHECK_DIF_OK(dif_clkmgr_jitter_get_enabled(clkmgr, &got_jitter));
  CHECK(got_jitter == opposite_jitter);
  CHECK_DIF_OK(dif_clkmgr_jitter_set_enabled(clkmgr, expected_jitter));

  // 2. CLKMGR: EXTCLK_CTRL & EXTCLK_CTRL_REGWEN reset to POR defaults.
#if OPENTITAN_CLKMGR_HAS_SW_EXTCLK_REGWEN
  uint32_t extclk_reset = extclk_ctrl_reset_val();
  uint32_t extclk_mutated = extclk_ctrl_mutated_val();
  CHECK_DIF_OK(dif_clkmgr_external_clock_control_is_locked(clkmgr, &locked));
  CHECK(!locked, "Expected EXTCLK_CTRL_REGWEN unlocked after deep sleep");
  CHECK(mmio_region_read32(clkmgr->base_addr, CLKMGR_EXTCLK_CTRL_REG_OFFSET) ==
            extclk_reset,
        "Expected EXTCLK_CTRL reset to 0x%x after deep sleep", extclk_reset);

  // Confirm EXTCLK_CTRL is writable again after wakeup, then restore reset val.
  CHECK_DIF_OK(dif_clkmgr_external_clock_set_disabled(clkmgr));
  CHECK(mmio_region_read32(clkmgr->base_addr, CLKMGR_EXTCLK_CTRL_REG_OFFSET) ==
            extclk_mutated,
        "Expected EXTCLK_CTRL writable after deep sleep");
  mmio_region_write32(clkmgr->base_addr, CLKMGR_EXTCLK_CTRL_REG_OFFSET,
                      extclk_reset);
  CHECK(mmio_region_read32(clkmgr->base_addr, CLKMGR_EXTCLK_CTRL_REG_OFFSET) ==
        extclk_reset);
#endif

  // 3. CLKMGR: MEASURE_CTRL_REGWEN unlocked, all *_MEAS_CTRL_EN disabled,
  // and all *_MEAS_CTRL_SHADOWED thresholds reset to POR defaults.
  dif_toggle_t meas_regwen = kDifToggleDisabled;
  CHECK_DIF_OK(dif_clkmgr_measure_ctrl_get_enable(clkmgr, &meas_regwen));
  CHECK(meas_regwen == kDifToggleEnabled,
        "Expected MEASURE_CTRL_REGWEN unlocked after deep sleep");

  size_t meas_clk_count = dt_clkmgr_measurable_clock_count(kClkmgrDt);
  for (size_t i = 0; i < meas_clk_count; ++i) {
    dif_clkmgr_measure_clock_t clk = (dif_clkmgr_measure_clock_t)i;
    dif_toggle_t en = kDifToggleEnabled;
    CHECK_DIF_OK(dif_clkmgr_measure_counts_get_enable(clkmgr, clk, &en));
    CHECK(en == kDifToggleDisabled,
          "Expected clock %u measurement disabled after deep sleep",
          (uint32_t)i);

    uint32_t por_thresholds[2] = {0, 0};
    CHECK_STATUS_OK(ret_sram_testutils_scratch_read(
        kScratchMeasThresholdsBaseIdx + 2 * i, 2, por_thresholds));
    uint32_t got_lo = 0;
    uint32_t got_hi = 0;
    CHECK_DIF_OK(dif_clkmgr_measure_counts_get_thresholds(clkmgr, clk, &got_lo,
                                                          &got_hi));
    CHECK(got_lo == por_thresholds[0] && got_hi == por_thresholds[1],
          "Clock %u thresholds did not reset after deep sleep: want (%u, %u), "
          "got (%u, %u)",
          (uint32_t)i, por_thresholds[0], por_thresholds[1], got_lo, got_hi);
  }

  // Confirm measurement CSRs are writable again after wakeup.
  if (meas_clk_count > 0) {
    dt_clkmgr_measurable_clk_t info0 = dt_clkmgr_measurable_clock(kClkmgrDt, 0);
    uint32_t test_lo = 0;
    uint32_t test_hi = info0.meas_ctrl_shadowed_hi_field.mask;
    CHECK_DIF_OK(dif_clkmgr_enable_measure_counts(clkmgr, 0, test_lo, test_hi));
    dif_toggle_t en = kDifToggleDisabled;
    CHECK_DIF_OK(dif_clkmgr_measure_counts_get_enable(clkmgr, 0, &en));
    CHECK(en == kDifToggleEnabled,
          "Expected clock 0 measurement re-enableable after deep sleep");
    CHECK_DIF_OK(dif_clkmgr_disable_measure_counts(clkmgr, 0));
    CHECK_DIF_OK(dif_clkmgr_measure_counts_get_enable(clkmgr, 0, &en));
    CHECK(en == kDifToggleDisabled);
  }

  // Note: clearing of non-zero RECOV_ERR_CODE across deep sleep is separately
  // verified by ast_clk_outs_test.c; here we confirm no errors were latched.
  dif_clkmgr_recov_err_codes_t recov_err = UINT32_MAX;
  dif_clkmgr_fatal_err_codes_t fatal_err = UINT32_MAX;
  CHECK_DIF_OK(dif_clkmgr_recov_err_code_get_codes(clkmgr, &recov_err));
  CHECK(recov_err == 0, "Expected RECOV_ERR_CODE == 0, got 0x%x", recov_err);
  CHECK_DIF_OK(dif_clkmgr_fatal_err_code_get_codes(clkmgr, &fatal_err));
  CHECK(fatal_err == 0, "Expected FATAL_ERR_CODE == 0, got 0x%x", fatal_err);

  // 4. CLKMGR: CLK_ENABLES reset to all enabled.
  size_t gateable_count = dt_clkmgr_gateable_clock_count(kClkmgrDt);
  for (size_t i = 0; i < gateable_count; ++i) {
    dif_clkmgr_gateable_clock_t clk = (dif_clkmgr_gateable_clock_t)i;
    dif_toggle_t en = kDifToggleDisabled;
    CHECK_DIF_OK(dif_clkmgr_gateable_clock_get_enabled(clkmgr, clk, &en));
    CHECK(en == kDifToggleEnabled,
          "Expected gateable clock %u enabled after deep sleep", (uint32_t)i);
  }

  // 5. CLKMGR: CLK_HINTS & CLK_HINTS_STATUS reset to all enabled.
  size_t hintable_count = dt_clkmgr_hintable_clock_count(kClkmgrDt);
  for (size_t i = 0; i < hintable_count; ++i) {
    dif_clkmgr_hintable_clock_t clk = (dif_clkmgr_hintable_clock_t)i;
    dif_toggle_t hint = kDifToggleDisabled;
    dif_toggle_t status = kDifToggleDisabled;
    CHECK_DIF_OK(dif_clkmgr_hintable_clock_get_hint(clkmgr, clk, &hint));
    CHECK(hint == kDifToggleEnabled,
          "Expected hintable clock %u hint enabled after deep sleep",
          (uint32_t)i);
    CHECK_DIF_OK(dif_clkmgr_hintable_clock_get_enabled(clkmgr, clk, &status));
    CHECK(status == kDifToggleEnabled,
          "Expected hintable clock %u status enabled after deep sleep",
          (uint32_t)i);
  }

  // 6. RSTMGR: SW_RST_REGWEN reset to unlocked & SW_RST_CTRL_N reset to
  // released for every software-resettable peripheral.
  size_t sw_rst_count = dt_rstmgr_sw_reset_count(kRstmgrDt);
  for (size_t i = 0; i < sw_rst_count; ++i) {
    dif_rstmgr_peripheral_t periph = (dif_rstmgr_peripheral_t)i;
    bool held = true;
    CHECK_DIF_OK(dif_rstmgr_reset_is_locked(rstmgr, periph, &locked));
    CHECK(!locked, "Expected SW_RST_REGWEN[%u] unlocked after deep sleep",
          (uint32_t)i);
    CHECK_DIF_OK(dif_rstmgr_software_reset_is_held(rstmgr, periph, &held));
    CHECK(!held, "Expected SW_RST_CTRL_N[%u] released after deep sleep",
          (uint32_t)i);

    // Confirm SW reset control is writable again after wakeup. Wait 10 us while
    // held so slow AON-clocked peripherals (200 kHz / 5 us period) sample it.
    CHECK_DIF_OK(
        dif_rstmgr_software_reset(rstmgr, periph, kDifRstmgrSoftwareResetHold));
    CHECK_DIF_OK(dif_rstmgr_software_reset_is_held(rstmgr, periph, &held));
    CHECK(held);
    busy_spin_micros(10);
    CHECK_DIF_OK(dif_rstmgr_software_reset(rstmgr, periph,
                                           kDifRstmgrSoftwareResetRelease));
    CHECK_DIF_OK(dif_rstmgr_software_reset_is_held(rstmgr, periph, &held));
    CHECK(!held);
  }

  // 7. RSTMGR AON secondary-partition CSRs: ALERT_INFO_CTRL (EN + INDEX),
  // ALERT_REGWEN, CPU_INFO_CTRL (EN + INDEX), and CPU_REGWEN are retained
  // across deep sleep, and their cross-partition write-enable locks remain
  // enforced by hardware.
  uint32_t alert_ctrl = expected_alert_info_ctrl();
  uint32_t cpu_ctrl = expected_cpu_info_ctrl();
  CHECK(mmio_region_read32(rstmgr->base_addr,
                           RSTMGR_ALERT_INFO_CTRL_REG_OFFSET) == alert_ctrl,
        "Expected ALERT_INFO_CTRL (EN+INDEX) retained across deep sleep");
  CHECK(mmio_region_read32(rstmgr->base_addr,
                           RSTMGR_CPU_INFO_CTRL_REG_OFFSET) == cpu_ctrl,
        "Expected CPU_INFO_CTRL (EN+INDEX) retained across deep sleep");

  dif_toggle_t info_en = kDifToggleDisabled;
  CHECK_DIF_OK(dif_rstmgr_alert_info_get_enabled(rstmgr, &info_en));
  CHECK(info_en == kDifToggleEnabled);
  CHECK_DIF_OK(dif_rstmgr_cpu_info_get_enabled(rstmgr, &info_en));
  CHECK(info_en == kDifToggleEnabled);

  CHECK(!bitfield_bit32_read(mmio_region_read32(rstmgr->base_addr,
                                                RSTMGR_ALERT_REGWEN_REG_OFFSET),
                             RSTMGR_ALERT_REGWEN_EN_BIT),
        "Expected ALERT_REGWEN lock retained across deep sleep");
  CHECK(!bitfield_bit32_read(
            mmio_region_read32(rstmgr->base_addr, RSTMGR_CPU_REGWEN_REG_OFFSET),
            RSTMGR_CPU_REGWEN_EN_BIT),
        "Expected CPU_REGWEN lock retained across deep sleep");
  CHECK(dif_rstmgr_alert_info_set_enabled(rstmgr, kDifToggleDisabled) ==
        kDifLocked);
  CHECK(dif_rstmgr_cpu_info_set_enabled(rstmgr, kDifToggleDisabled) ==
        kDifLocked);

  // Bypass the DIF to verify hardware cross-partition REGWEN enforcement
  // remains active after the primary power domain resets.
  mmio_region_write32(rstmgr->base_addr, RSTMGR_ALERT_INFO_CTRL_REG_OFFSET, 0);
  mmio_region_write32(rstmgr->base_addr, RSTMGR_CPU_INFO_CTRL_REG_OFFSET, 0);
  CHECK(mmio_region_read32(rstmgr->base_addr,
                           RSTMGR_ALERT_INFO_CTRL_REG_OFFSET) == alert_ctrl,
        "Retained ALERT_REGWEN failed to block direct MMIO write after sleep");
  CHECK(mmio_region_read32(rstmgr->base_addr,
                           RSTMGR_CPU_INFO_CTRL_REG_OFFSET) == cpu_ctrl,
        "Retained CPU_REGWEN failed to block direct MMIO write after sleep");

  dif_rstmgr_fatal_err_codes_t rstmgr_err = UINT32_MAX;
  CHECK_DIF_OK(dif_rstmgr_fatal_err_code_get_codes(rstmgr, &rstmgr_err));
  CHECK(rstmgr_err == 0, "Expected RSTMGR ERR_CODE == 0, got 0x%x", rstmgr_err);
}

bool test_main(void) {
  dif_clkmgr_t clkmgr;
  dif_rstmgr_t rstmgr;
  dif_pwrmgr_t pwrmgr;
  dif_aon_timer_t aon_timer;
  dif_sensor_ctrl_t sensor_ctrl;

  CHECK_DIF_OK(dif_clkmgr_init_from_dt(kClkmgrDt, &clkmgr));
  CHECK_DIF_OK(dif_rstmgr_init_from_dt(kRstmgrDt, &rstmgr));
  CHECK_DIF_OK(dif_pwrmgr_init_from_dt(kPwrmgrDt, &pwrmgr));
  CHECK_DIF_OK(dif_aon_timer_init_from_dt(kAonTimerDt, &aon_timer));
  CHECK_DIF_OK(dif_sensor_ctrl_init_from_dt(kSensorCtrlDt, &sensor_ctrl));

  ret_sram_testutils_init();

  dif_pwrmgr_request_sources_t wakeup_sources;
  CHECK_DIF_OK(dif_pwrmgr_find_request_source(
      &pwrmgr, kDifPwrmgrReqTypeWakeup, dt_aon_timer_instance_id(kAonTimerDt),
      kDtAonTimerWakeupWkupReq, &wakeup_sources));

  // Wait for AST initialization and calib_rdy CDC propagation before locking
  // MEASURE_CTRL_REGWEN.
  IBEX_SPIN_FOR(sensor_ctrl_ast_init_done(&sensor_ctrl), 1000);
  busy_spin_micros(1);

  dif_rstmgr_reset_info_bitfield_t reset_reasons =
      rstmgr_testutils_reason_get();

  if (UNWRAP(pwrmgr_testutils_is_wakeup_reason(&pwrmgr, 0))) {
    LOG_INFO(
        "POR boot (reset_reasons=0x%x): mutating and locking clkmgr/rstmgr "
        "primary-partition CSRs",
        reset_reasons);
    CHECK((reset_reasons & kDifRstmgrResetInfoPor) != 0,
          "Expected POR reset reason, got 0x%x", reset_reasons);

    configure_before_deep_sleep(&clkmgr, &rstmgr);

    // Log before arming the AON wakeup timer so UART polling does not consume
    // the wakeup window before WFI.
    LOG_INFO("Entering deep sleep");
    uint64_t wakeup_threshold = kDeviceType == kDeviceSimVerilator ? 1000 : 100;
    CHECK_STATUS_OK(
        aon_timer_testutils_wakeup_config(&aon_timer, wakeup_threshold));
    CHECK_STATUS_OK(pwrmgr_testutils_enable_low_power(
        &pwrmgr, wakeup_sources, kDifPwrmgrDomainOptionUsbClockInActivePower));

    wait_for_interrupt();
    CHECK(false, "Should have entered deep sleep");
  } else if (UNWRAP(
                 pwrmgr_testutils_is_wakeup_reason(&pwrmgr, wakeup_sources))) {
    LOG_INFO(
        "Deep-sleep wakeup (reset_reasons=0x%x): verifying primary CSR "
        "resets and AON retention",
        reset_reasons);
    CHECK((reset_reasons & kDifRstmgrResetInfoLowPowerExit) != 0 &&
              (reset_reasons & kDifRstmgrResetInfoPor) == 0,
          "Expected LOW_POWER_EXIT reset reason, got 0x%x", reset_reasons);

    verify_after_deep_sleep(&clkmgr, &rstmgr);

    LOG_INFO("All clkmgr/rstmgr deep-sleep checks passed");
    return true;
  } else {
    dif_pwrmgr_wakeup_reason_t wakeup_reason;
    CHECK_DIF_OK(dif_pwrmgr_wakeup_reason_get(&pwrmgr, &wakeup_reason));
    LOG_ERROR("Unexpected wakeup: types=0x%x, request_sources=0x%x",
              wakeup_reason.types, wakeup_reason.request_sources);
    return false;
  }

  return false;
}
