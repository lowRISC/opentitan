// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "hw/top/top_earlgrey.h"
#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/lib/testing/eg2/eg2_status.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/alert_handler_regs.h"
#include "hw/top/rv_plic_regs.h"
#include "hw/top/uart_regs.h"

static uint32_t scenario_plic_meip(void) {
  uint32_t mip;
  __asm__ volatile("csrr %0, mip" : "=r"(mip));
  return (mip >> 11) & 1;
}

// Waits until mip.MEIP equals `expected` (1 check).
static bool pending(scenario_result_t *r, uint32_t expected) {
  uint32_t actual = 0;
  // Let masking changes cross the interface before checking a deassertion.
  for (unsigned i = 0; i < 32; ++i)
    (void)scenario_plic_meip();
  for (unsigned i = 0; i < 2000; ++i) {
    actual = scenario_plic_meip();
    if (actual == expected)
      break;
  }
  return scenario_check(r, actual, expected, kScenarioTimeout);
}

// Waits until a register's masked bits equal `expected` (1 check).
static bool reg_wait(scenario_result_t *r, dt_instance_id_t dev,
                     uint32_t offset, uint32_t mask, uint32_t expected) {
  uint32_t actual = 0;
  for (unsigned i = 0; i < 2000; ++i) {
    actual = eg2_dev_read32(dev, offset) & mask;
    if (actual == expected)
      break;
  }
  return scenario_check(r, actual, expected, kScenarioTimeout);
}

scenario_result_t scenario_interrupt(const scenario_command_t *c) {
  scenario_result_t r = {.digest = kScenarioHashStart};
  dt_instance_id_t uart = c->arg[0] == 1   ? kDtInstanceIdUart1
                          : c->arg[0] == 2 ? kDtInstanceIdUart2
                                           : kDtInstanceIdUart3;
  uint32_t irq = c->arg[0] == 1   ? kTopEarlgreyPlicIrqIdUart1RxOverflow
                 : c->arg[0] == 2 ? kTopEarlgreyPlicIrqIdUart2RxOverflow
                                  : kTopEarlgreyPlicIrqIdUart3RxOverflow;
  uint32_t bit = UINT32_C(1) << (irq % 32);
  uint32_t ip = RV_PLIC_IP_0_REG_OFFSET + 4 * (irq / 32);
  uint32_t ie = RV_PLIC_IE0_0_REG_OFFSET + 4 * (irq / 32);
  uint32_t prio = RV_PLIC_PRIO_0_REG_OFFSET + 4 * irq;
  uint32_t event = UINT32_C(1) << UART_INTR_STATE_RX_OVERFLOW_BIT;
  uint32_t mstatus;
  __asm__ volatile("csrr %0, mstatus" : "=r"(mstatus));
  // TX_EMPTY is a live status interrupt and normally reads one on an idle UART.
  // Only the selected event must be clear; leave other source state untouched.
  if ((mstatus & 8) ||
      (eg2_dev_read32(uart, UART_INTR_STATE_REG_OFFSET) & event) != 0 ||
      (eg2_dev_read32(kDtInstanceIdRvPlic, ip) & bit) != 0) {
    r.status = kScenarioBadArgument;
    return r;  // Never consume another scenario's pending interrupt.
  }
  uint32_t saved_enable[RV_PLIC_IE0_MULTIREG_COUNT];
  uint32_t saved_priority = eg2_dev_read32(kDtInstanceIdRvPlic, prio);
  uint32_t saved_threshold =
      eg2_dev_read32(kDtInstanceIdRvPlic, RV_PLIC_THRESHOLD0_REG_OFFSET);
  uint32_t saved_uart = eg2_dev_read32(uart, UART_INTR_ENABLE_REG_OFFSET);
  for (unsigned i = 0; i < RV_PLIC_IE0_MULTIREG_COUNT; ++i) {
    saved_enable[i] =
        eg2_dev_read32(kDtInstanceIdRvPlic, RV_PLIC_IE0_0_REG_OFFSET + 4 * i);
    eg2_dev_write32(kDtInstanceIdRvPlic, RV_PLIC_IE0_0_REG_OFFSET + 4 * i, 0);
  }
  eg2_dev_write32(kDtInstanceIdRvPlic, prio, c->arg[1]);
  eg2_dev_write32(uart, UART_INTR_ENABLE_REG_OFFSET, event);
  for (unsigned round = 0; round < 2; ++round) {
    eg2_dev_write32(kDtInstanceIdRvPlic, ie, 0);
    eg2_dev_write32(kDtInstanceIdRvPlic, RV_PLIC_THRESHOLD0_REG_OFFSET, 0);
    eg2_dev_write32(uart, UART_INTR_TEST_REG_OFFSET, event);
    reg_wait(&r, uart, UART_INTR_STATE_REG_OFFSET, event, event);
    reg_wait(&r, kDtInstanceIdRvPlic, ip, bit, bit);
    pending(&r, 0);  // A pending but disabled source must not reach the CPU.
    eg2_dev_write32(kDtInstanceIdRvPlic, RV_PLIC_THRESHOLD0_REG_OFFSET,
                    c->arg[1]);
    eg2_dev_write32(kDtInstanceIdRvPlic, ie, bit);
    pending(&r, 0);  // Priority equal to threshold is masked too.
    eg2_dev_write32(kDtInstanceIdRvPlic, RV_PLIC_THRESHOLD0_REG_OFFSET,
                    c->arg[1] - 1);
    pending(&r, 1);
    uint32_t claimed =
        eg2_dev_read32(kDtInstanceIdRvPlic, RV_PLIC_CC0_REG_OFFSET);
    scenario_equal(&r, claimed, irq);
    r.has_observation = true;
    r.observation = claimed;
    eg2_dev_write32(uart, UART_INTR_STATE_REG_OFFSET, event);
    reg_wait(&r, uart, UART_INTR_STATE_REG_OFFSET, event, 0);
    if (claimed != 0)
      eg2_dev_write32(kDtInstanceIdRvPlic, RV_PLIC_CC0_REG_OFFSET, claimed);
    reg_wait(&r, kDtInstanceIdRvPlic, ip, bit, 0);
    pending(&r, 0);
  }
  eg2_dev_write32(uart, UART_INTR_ENABLE_REG_OFFSET, saved_uart);
  eg2_dev_write32(kDtInstanceIdRvPlic, prio, saved_priority);
  eg2_dev_write32(kDtInstanceIdRvPlic, RV_PLIC_THRESHOLD0_REG_OFFSET,
                  saved_threshold);
  scenario_check(&r, eg2_dev_read32(uart, UART_INTR_ENABLE_REG_OFFSET),
                 saved_uart, kScenarioCleanupFailure);
  scenario_check(&r, eg2_dev_read32(kDtInstanceIdRvPlic, prio), saved_priority,
                 kScenarioCleanupFailure);
  scenario_check(
      &r, eg2_dev_read32(kDtInstanceIdRvPlic, RV_PLIC_THRESHOLD0_REG_OFFSET),
      saved_threshold, kScenarioCleanupFailure);
  uint32_t mismatch = 0;
  for (unsigned i = 0; i < RV_PLIC_IE0_MULTIREG_COUNT; ++i) {
    uint32_t offset = RV_PLIC_IE0_0_REG_OFFSET + 4 * i;
    eg2_dev_write32(kDtInstanceIdRvPlic, offset, saved_enable[i]);
    mismatch |= eg2_dev_read32(kDtInstanceIdRvPlic, offset) ^ saved_enable[i];
  }
  scenario_check(&r, mismatch, 0, kScenarioCleanupFailure);
  return r;
}

scenario_result_t scenario_alert_route(const scenario_command_t *c) {
  scenario_result_t r = {.digest = kScenarioHashStart};
  const uint32_t senders[] = {
      kTopEarlgreyAlertIdUart1FatalFault,
      kTopEarlgreyAlertIdUart2FatalFault,
      kTopEarlgreyAlertIdUart3FatalFault,
  };
  uint32_t alert = senders[c->arg[0]];
  uint32_t cause = ALERT_HANDLER_ALERT_CAUSE_0_REG_OFFSET + 4 * alert;
  uint32_t state = ALERT_HANDLER_INTR_STATE_REG_OFFSET;
  uint32_t irq = 1u << ALERT_HANDLER_INTR_STATE_CLASSD_BIT;
  dt_instance_id_t dev = kDtInstanceIdAlertHandler;
  scenario_equal(&r, eg2_dev_read32(dev, cause), 0);
  scenario_equal(&r, eg2_dev_read32(dev, state), 0);
  if (r.status != kScenarioOk)
    return r;
  // The framework routes each sender to class D. Only this cause is
  // expected. Leave all unrelated causes visible to the final sweep.
  eg2_status_expect_alert(alert);
  eg2_status_raise_alert(alert);
  scenario_check(&r, eg2_status_wait_alert(alert, 20000), true,
                 kScenarioTimeout);
  reg_wait(&r, dev, state, UINT32_MAX, irq);
  eg2_status_clear_expected();
  scenario_check(&r, eg2_dev_read32(dev, cause), 0, kScenarioCleanupFailure);
  scenario_check(&r, eg2_dev_read32(dev, state), 0, kScenarioCleanupFailure);
  return r;
}
