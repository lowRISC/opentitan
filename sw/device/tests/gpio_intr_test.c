// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/status.h"
#include "sw/device/lib/dif/dif_gpio.h"
#include "sw/device/lib/dif/dif_pinmux.h"
#include "sw/device/lib/dif/dif_rv_plic.h"
#include "sw/device/lib/dif/dif_uart.h"
#include "sw/device/lib/runtime/hart.h"
#include "sw/device/lib/runtime/irq.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/json/command.h"
#include "sw/device/lib/testing/json/gpio.h"
#include "sw/device/lib/testing/json/pinmux_config.h"
#include "sw/device/lib/testing/rv_plic_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_isrs.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/lib/testing/test_framework/ujson_ottf.h"
#include "sw/device/lib/ujson/ujson.h"

#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

OTTF_DEFINE_TEST_CONFIG(.enable_uart_flow_control = true);

static dif_gpio_t gpios[kDtGpioCount];
static dif_pinmux_t pinmux;
static dif_uart_t uart0;
static dif_rv_plic_t plic;
// The pins of each GPIO instance in the order the host walks them. Must match
// the CW340 pads (valid_cw340) of each instance in MIO_PADS of
// sw/host/tests/chip/gpio/src/fpga_pads.rs.
static const uint32_t kExpectedIntrGpio0[] = {14, 15, 27, 29};
static const uint32_t kExpectedIntrGpio1[] = {12, 13, 14, 15, 16, 17,
                                              22, 25, 26, 27, 28};
static const struct {
  const uint32_t *pins;
  size_t len;
} kExpectedIntr[kDtGpioCount] = {
    [kDtGpio0] = {kExpectedIntrGpio0, ARRAYSIZE(kExpectedIntrGpio0)},
    [kDtGpio1] = {kExpectedIntrGpio1, ARRAYSIZE(kExpectedIntrGpio1)},
};
static size_t intr_index[kDtGpioCount];

status_t command_processor(ujson_t *uj) {
  while (true) {
    test_command_t command;
    TRY(ujson_deserialize_test_command_t(uj, &command));
    switch (command) {
      case kTestCommandGpioSet:
        RESP_ERR(uj, gpio_set(uj));
        break;
      case kTestCommandGpioGet:
        RESP_ERR(uj, gpio_get(uj));
        break;
      case kTestCommandPinmuxConfig:
        RESP_ERR(uj, pinmux_config(uj, &pinmux));
        break;
      default:
        LOG_ERROR("Unrecognized command: %d", command);
        RESP_ERR(uj, INVALID_ARGUMENT());
    }
  }
  // We should never reach here.
  return INTERNAL();
}

/**
 * Provides external irq handling for this test.
 *
 * This function overrides the default OTTF external ISR.
 */

void ottf_external_isr(ottf_trapframe_t *exc_info) {
  // Find which interrupt fired at PLIC by claiming it.
  dif_rv_plic_irq_id_t plic_irq_id;
  CHECK_DIF_OK(
      dif_rv_plic_irq_claim(&plic, kTopEarlgreyPlicTargetIbex0, &plic_irq_id));
  // Check if it is the right peripheral.
  dt_instance_id_t inst_id = dt_plic_id_to_instance_id(plic_irq_id);

  // Hyper debug tests get uart interrupt by design.
  // Filter uart interrupt.
  if (inst_id == dt_uart_instance_id(kDtUart0)) {
    // Complete the IRQ at PLIC.
    CHECK_DIF_OK(dif_rv_plic_irq_complete(&plic, kTopEarlgreyPlicTargetIbex0,
                                          plic_irq_id));
    return;
  }

  // For each test, the interrupts of an instance trigger in order.
  // Once all interrupts of the instance are triggered, its `intr_index` will be
  // set to 0 for the next test.
  if (dt_device_type(inst_id) == kDtDeviceTypeGpio) {
    // Correlate the interrupt fired from GPIO.
    dt_gpio_t gpio_dt = dt_gpio_from_instance_id(inst_id);
    dif_gpio_t *gpio = &gpios[gpio_dt];
    uint32_t gpio_pin_irq_fired =
        dt_gpio_irq_from_plic_id(gpio_dt, plic_irq_id);
    uint32_t expected = kExpectedIntr[gpio_dt].pins[intr_index[gpio_dt]];
    CHECK(gpio_pin_irq_fired == expected,
          "Unexpected interrupt gpio%d rcv:%d  exp:%d", gpio_dt,
          gpio_pin_irq_fired, expected);
    intr_index[gpio_dt] += 1;
    if (intr_index[gpio_dt] == kExpectedIntr[gpio_dt].len) {
      intr_index[gpio_dt] = 0;
      LOG_INFO("gpio%d index back to 0", gpio_dt);
    }

    // To test low frequency level interrupt,
    // handler need to disable interrupt before it clear.
    // Interrupt is enabled by the host right before the test.
    // Disable and clear the interrupt at GPIO.
    CHECK_DIF_OK(
        dif_gpio_irq_set_enabled(gpio, gpio_pin_irq_fired, kDifToggleDisabled));
    CHECK_DIF_OK(dif_gpio_irq_acknowledge(gpio, gpio_pin_irq_fired));
    CHECK_DIF_OK(dif_rv_plic_irq_complete(&plic, kTopEarlgreyPlicTargetIbex0,
                                          plic_irq_id));
  }
}

bool test_main(void) {
  CHECK_DIF_OK(dif_pinmux_init(
      mmio_region_from_addr(TOP_EARLGREY_PINMUX_BASE_ADDR), &pinmux));
  CHECK_DIF_OK(dif_rv_plic_init(
      mmio_region_from_addr(TOP_EARLGREY_RV_PLIC_BASE_ADDR), &plic));
  CHECK_DIF_OK(dif_uart_init(
      mmio_region_from_addr(TOP_EARLGREY_UART0_BASE_ADDR), &uart0));

  // Route the interrupts of all GPIO instances to the hart. The host selects
  // the instance under test with each command.
  for (dt_gpio_t gpio_dt = 0; gpio_dt < kDtGpioCount; ++gpio_dt) {
    CHECK_DIF_OK(dif_gpio_init_from_dt(gpio_dt, &gpios[gpio_dt]));
    dt_plic_irq_id_t first_irq =
        dt_gpio_irq_to_plic_id(gpio_dt, kDtGpioIrqGpio0);
    rv_plic_testutils_irq_range_enable(&plic, kTopEarlgreyPlicTargetIbex0,
                                       first_irq,
                                       first_irq + kDifGpioNumPins - 1);
  }

  // Anker for the host
  LOG_INFO("gpio_intr_test ");

  ujson_t uj = ujson_ottf_console();

  status_t s = command_processor(&uj);
  LOG_INFO("status = %r", s);
  return status_ok(s);
}
