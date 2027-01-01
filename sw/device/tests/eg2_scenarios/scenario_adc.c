// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "hw/top/top_earlgrey.h"
#include "sw/device/lib/dif/dif_adc_ctrl.h"
#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/adc_ctrl_regs.h"

static bool filter_status(uint32_t expected) {
  for (unsigned i = 0; i < 50000; ++i) {
    if (eg2_dev_read32(kDtInstanceIdAdcCtrl,
                       ADC_CTRL_FILTER_STATUS_REG_OFFSET) == expected)
      return true;
  }
  return false;
}

scenario_result_t scenario_adc(const scenario_command_t *c) {
  scenario_result_t r = {.digest = kScenarioHashStart};
  const dt_instance_id_t adc = kDtInstanceIdAdcCtrl;
  const unsigned filter = c->arg[0], sample = c->arg[1], radius = c->arg[2];
  const unsigned stimulus = c->arg[4] == 1   ? sample - radius
                            : c->arg[4] == 2 ? sample + radius
                                             : sample;
  const uint32_t match = 1u << filter;
  const uint32_t scan_status = match | (1u << ADC_CTRL_FILTER_STATUS_TRANS_BIT);
  const uint32_t offsets[] = {
      ADC_CTRL_ADC_EN_CTL_REG_OFFSET,
      ADC_CTRL_ADC_PD_CTL_REG_OFFSET,
      ADC_CTRL_ADC_LP_SAMPLE_CTL_REG_OFFSET,
      ADC_CTRL_ADC_SAMPLE_CTL_REG_OFFSET,
      ADC_CTRL_ADC_CHN0_FILTER_CTL_0_REG_OFFSET + 4 * filter,
      ADC_CTRL_ADC_CHN1_FILTER_CTL_0_REG_OFFSET + 4 * filter,
      ADC_CTRL_ADC_WAKEUP_CTL_REG_OFFSET,
      ADC_CTRL_ADC_INTR_CTL_REG_OFFSET,
      ADC_CTRL_INTR_ENABLE_REG_OFFSET};
  enum { kCount = sizeof(offsets) / sizeof(offsets[0]) };
  uint32_t saved[kCount];
  for (unsigned i = 0; i < kCount; ++i)
    saved[i] = eg2_dev_read32(adc, offsets[i]);
  dif_adc_ctrl_t handle = {
      .base_addr = mmio_region_from_addr(TOP_EARLGREY_ADC_CTRL_BASE_ADDR)};
  scenario_check(&r, scenario_bench_sync(c, 9, 0, 0), true, kScenarioTimeout);
  scenario_equal(&r, dif_adc_ctrl_set_enabled(&handle, kDifToggleDisabled),
                 kDifOk);
  scenario_equal(&r, dif_adc_ctrl_reset(&handle), kDifOk);
  dif_adc_ctrl_config_t scan = {
      .mode = kDifAdcCtrlLowPowerScanMode,
      .power_up_time_aon_cycles = 7,
      .wake_up_time_aon_cycles = 8,
      .num_low_power_samples = 2,
      .num_normal_power_samples = (uint16_t)c->arg[3]};
  scenario_equal(&r, dif_adc_ctrl_configure(&handle, scan), kDifOk);
  dif_adc_ctrl_filter_config_t window = {
      .filter = filter,
      .in_range = true,
      .min_voltage = (uint16_t)(sample - radius),
      .max_voltage = (uint16_t)(sample + radius),
      .generate_irq_on_match = true,
      .generate_wakeup_on_match = false};
  for (unsigned ch = 0; ch < 2; ++ch)
    scenario_equal(
        &r,
        dif_adc_ctrl_configure_filter(&handle, ch, window, kDifToggleEnabled),
        kDifOk);
  eg2_dev_write32(adc, ADC_CTRL_INTR_ENABLE_REG_OFFSET, 1);
  eg2_dev_write32(adc, ADC_CTRL_ADC_INTR_STATUS_REG_OFFSET, match);
  eg2_dev_write32(adc, ADC_CTRL_FILTER_STATUS_REG_OFFSET, scan_status);
  eg2_dev_write32(adc, ADC_CTRL_INTR_STATE_REG_OFFSET, 1);
  scenario_equal(&r, dif_adc_ctrl_set_enabled(&handle, kDifToggleEnabled),
                 kDifOk);
  // Keep the stimulus outside the window through the first scans.
  for (unsigned i = 0; i < 500; ++i) {
    (void)eg2_dev_read32(adc, ADC_CTRL_FILTER_STATUS_REG_OFFSET);
  }
  scenario_equal(&r, eg2_dev_read32(adc, ADC_CTRL_FILTER_STATUS_REG_OFFSET), 0);
  scenario_check(&r, scenario_bench_sync(c, 9, 1, sample), true,
                 kScenarioTimeout);
  scenario_check(&r, filter_status(scan_status), true, kScenarioTimeout);
  scenario_equal(&r, eg2_dev_read32(adc, ADC_CTRL_ADC_INTR_STATUS_REG_OFFSET),
                 match);
  scenario_equal(&r, eg2_dev_read32(adc, ADC_CTRL_INTR_STATE_REG_OFFSET), 1);
  for (unsigned ch = 0; ch < 2; ++ch) {
    uint16_t got = 0;
    scenario_equal(&r, dif_adc_ctrl_get_triggered_value(&handle, ch, &got),
                   kDifOk);
    scenario_equal(&r, got, stimulus);
  }
  eg2_dev_write32(adc, ADC_CTRL_ADC_EN_CTL_REG_OFFSET, 0);
  eg2_dev_write32(adc, ADC_CTRL_ADC_INTR_STATUS_REG_OFFSET, match);
  eg2_dev_write32(adc, ADC_CTRL_FILTER_STATUS_REG_OFFSET, scan_status);
  eg2_dev_write32(adc, ADC_CTRL_INTR_STATE_REG_OFFSET, 1);
  scenario_check(&r, filter_status(0), true, kScenarioCleanupFailure);
  scenario_check(&r, scenario_bench_sync(c, 9, 2, 0), true,
                 kScenarioCleanupFailure);
  eg2_dev_write32(adc, ADC_CTRL_ADC_EN_CTL_REG_OFFSET, 0);
  for (unsigned i = kCount; i-- > 0;) {
    eg2_dev_write32(adc, offsets[i], saved[i]);
    scenario_check(&r, eg2_dev_read32(adc, offsets[i]), saved[i],
                   kScenarioCleanupFailure);
  }
  return r;
}
