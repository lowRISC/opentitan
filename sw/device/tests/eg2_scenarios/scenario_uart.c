// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/uart_regs.h"

// Waits for a UART STATUS bit to be set (or clear); false on a timeout.
static bool wait_uart(dt_instance_id_t uart, uint32_t bit, bool set) {
  for (uint32_t i = 0; i < 20000; ++i) {
    bool value = (eg2_dev_read32(uart, UART_STATUS_REG_OFFSET) >> bit) & 1u;
    if (value == set)
      return true;
  }
  return false;
}

scenario_result_t scenario_uart(const scenario_command_t *c) {
  // arg0 is the instance; UART0 only when the session is not on it
  // (scenario_protocol.c).
  static const dt_instance_id_t devices[] = {
      kDtInstanceIdUart0, kDtInstanceIdUart1, kDtInstanceIdUart2,
      kDtInstanceIdUart3};
  dt_instance_id_t dev = devices[c->arg[0]];
  scenario_result_t r = {.digest = kScenarioHashStart};
  uint32_t saved_ctrl = eg2_dev_read32(dev, UART_CTRL_REG_OFFSET);
  uint32_t saved_fifo = eg2_dev_read32(dev, UART_FIFO_CTRL_REG_OFFSET);
  uint32_t saved_irq = eg2_dev_read32(dev, UART_INTR_ENABLE_REG_OFFSET);
  const uint32_t idle =
      (1u << UART_STATUS_TXIDLE_BIT) | (1u << UART_STATUS_RXEMPTY_BIT);
  if (!scenario_check(&r, eg2_dev_read32(dev, UART_STATUS_REG_OFFSET) & idle,
                      idle, kScenarioCleanupFailure))
    return r;

  eg2_dev_write32(dev, UART_INTR_ENABLE_REG_OFFSET, 0);
  eg2_dev_write32(dev, UART_INTR_STATE_REG_OFFSET, UINT32_MAX);
  uint32_t ctrl = (kUartNCOValue << UART_CTRL_NCO_OFFSET) |
                  (1u << UART_CTRL_TX_BIT) | (1u << UART_CTRL_RX_BIT) |
                  (1u << UART_CTRL_SLPBK_BIT) |
                  (c->arg[2] << UART_CTRL_PARITY_EN_BIT);
  eg2_dev_write32(dev, UART_CTRL_REG_OFFSET, ctrl);
  for (uint32_t i = 0; i < 8; ++i) {
    uint32_t data = (c->arg[1] + 37 * i) & 0xff;
    eg2_dev_write32(dev, UART_WDATA_REG_OFFSET, data);
    if (!scenario_check(&r, wait_uart(dev, UART_STATUS_RXEMPTY_BIT, false),
                        true, kScenarioTimeout))
      break;
    scenario_equal(&r, eg2_dev_read32(dev, UART_RDATA_REG_OFFSET), data);
  }
  scenario_check(&r, wait_uart(dev, UART_STATUS_TXIDLE_BIT, true), true,
                 kScenarioTimeout);
  scenario_equal(&r, eg2_dev_read32(dev, UART_STATUS_REG_OFFSET) & idle, idle);
  eg2_dev_write32(dev, UART_CTRL_REG_OFFSET, saved_ctrl);
  eg2_dev_write32(dev, UART_FIFO_CTRL_REG_OFFSET,
                  saved_fifo | (1u << UART_FIFO_CTRL_RXRST_BIT) |
                      (1u << UART_FIFO_CTRL_TXRST_BIT));
  eg2_dev_write32(dev, UART_INTR_STATE_REG_OFFSET, UINT32_MAX);
  eg2_dev_write32(dev, UART_INTR_ENABLE_REG_OFFSET, saved_irq);
  scenario_check(&r, eg2_dev_read32(dev, UART_CTRL_REG_OFFSET), saved_ctrl,
                 kScenarioCleanupFailure);
  scenario_check(&r, eg2_dev_read32(dev, UART_FIFO_CTRL_REG_OFFSET), saved_fifo,
                 kScenarioCleanupFailure);
  scenario_check(&r, eg2_dev_read32(dev, UART_INTR_ENABLE_REG_OFFSET),
                 saved_irq, kScenarioCleanupFailure);
  return r;
}
