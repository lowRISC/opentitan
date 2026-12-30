// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/dif/dif_rv_plic.h"
#include "sw/device/lib/dif/dif_sensor_ctrl.h"
#include "sw/device/lib/runtime/ibex.h"
#include "sw/device/lib/runtime/irq.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/rv_plic_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"

#include "hw/top/sensor_ctrl_regs.h"  // Generated.
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"
#include "sw/device/lib/testing/autogen/isr_testutils.h"

OTTF_DEFINE_TEST_CONFIG();

/* In this test, the IO POK status is randomly change by an
 * an external source (user or dv).
 * Only 1 IO change is made at a time.
 * When an IO change is made, an interrupt is triggered and
 * checked by the device. After the interrupt, the status is
 * is checked to ensure only 1 IO change was observed.
 *
 * The external source then changes the temperature warnings one at a time, in
 * the order given by `kTempSteps`. Each change must trigger the AST status
 * interrupt, and the status must show the new level of both warnings.
 */

static dif_sensor_ctrl_t sensor_ctrl;
static dif_rv_plic_t plic;
static plic_isr_ctx_t plic_ctx = {.rv_plic = &plic,
                                  .hart_id = kTopEarlgreyPlicTargetIbex0};

static sensor_ctrl_isr_ctx_t sensor_ctrl_isr_ctx = {
    .sensor_ctrl = &sensor_ctrl,
    .plic_sensor_ctrl_start_irq_id =
        kTopEarlgreyPlicIrqIdSensorCtrlIoStatusChange,
    .expected_irq = kDifSensorCtrlIrqIoStatusChange,
    .is_only_irq = false};

typedef struct temp_step {
  bool heat;
  bool cool;
} temp_step_t;

// This order must match the one in chip_sw_sensor_ctrl_status_intr_vseq.
// Both warnings cannot be active at the same time in reality. They are here to
// check that the two are independent.
static const temp_step_t kTempSteps[] = {
    {.heat = true, .cool = false},
    {.heat = true, .cool = true},
    {.heat = false, .cool = true},
    {.heat = false, .cool = false},
};

static volatile uint32_t irq_count;

/**
 * External interrupt handler.
 */
void ottf_external_isr(ottf_trapframe_t *exc_info) {
  dif_sensor_ctrl_irq_t irq_id;
  top_earlgrey_plic_peripheral_t peripheral;

  isr_testutils_sensor_ctrl_isr(plic_ctx, sensor_ctrl_isr_ctx, &peripheral,
                                &irq_id);

  // Check that both the peripheral and the irq id is correct
  CHECK(peripheral == kTopEarlgreyPlicPeripheralSensorCtrl,
        "IRQ peripheral: %d is incorrect", peripheral);
  CHECK(irq_id == sensor_ctrl_isr_ctx.expected_irq, "IRQ ID: %d is incorrect",
        irq_id);
  ++irq_count;
}

static void check_temp_warnings(void) {
  sensor_ctrl_isr_ctx.expected_irq = kDifSensorCtrlIrqAstStatusChange;
  for (size_t i = 0; i < ARRAYSIZE(kTempSteps); ++i) {
    const temp_step_t *step = &kTempSteps[i];
    irq_count = 0;

    LOG_INFO("Waiting for temperature warning change");
    wait_for_interrupt();
    CHECK(irq_count == 1, "Expected 1 interrupt, got %d", irq_count);

    bool heat, cool;
    CHECK_DIF_OK(
        dif_sensor_ctrl_get_temp_warn_status(&sensor_ctrl, &heat, &cool));
    CHECK(heat == step->heat && cool == step->cool,
          "Unexpected warnings in step %d: heat %d, cool %d", i, heat, cool);
    LOG_INFO("Temperature warning change complete");
  }
}

bool test_main(void) {
  uint32_t iterations = 10;
  uint32_t io_mask = (1 << SENSOR_CTRL_PARAM_NUM_IO_RAILS) - 1;
  dif_sensor_ctrl_io_power_status_t last_io_status, curr_io_status;

  // Enable global and external IRQ at Ibex.
  irq_global_ctrl(true);
  irq_external_ctrl(true);

  // Initialize the PLIC.
  CHECK_DIF_OK(dif_rv_plic_init(
      mmio_region_from_addr(TOP_EARLGREY_RV_PLIC_BASE_ADDR), &plic));

  // Initialize sensor_ctrl
  CHECK_DIF_OK(dif_sensor_ctrl_init(
      mmio_region_from_addr(TOP_EARLGREY_SENSOR_CTRL_BASE_ADDR), &sensor_ctrl));

  // Enable interrupts
  rv_plic_testutils_irq_range_enable(
      &plic, kTopEarlgreyPlicTargetIbex0,
      kTopEarlgreyPlicIrqIdSensorCtrlIoStatusChange,
      kTopEarlgreyPlicIrqIdSensorCtrlAstStatusChange);

  // Acknowledge the interrupt state that sets by default
  CHECK_DIF_OK(dif_sensor_ctrl_irq_acknowledge_all(&sensor_ctrl));

  // Enable the sensor_ctrl interrupts of this test
  CHECK_DIF_OK(dif_sensor_ctrl_irq_set_enabled(
      &sensor_ctrl, kDifSensorCtrlIrqIoStatusChange, kDifToggleEnabled));
  CHECK_DIF_OK(dif_sensor_ctrl_irq_set_enabled(
      &sensor_ctrl, kDifSensorCtrlIrqAstStatusChange, kDifToggleEnabled));

  last_io_status = io_mask;
  for (uint32_t i = 0; i < iterations; ++i) {
    LOG_INFO("Waiting for IO change");
    wait_for_interrupt();
    CHECK_DIF_OK(
        dif_sensor_ctrl_get_io_power_status(&sensor_ctrl, &curr_io_status));
    CHECK(bitfield_popcount32(last_io_status ^ curr_io_status) == 1);
    last_io_status = curr_io_status;
    LOG_INFO("IO change complete");
  }

  check_temp_warnings();

  return true;
}
