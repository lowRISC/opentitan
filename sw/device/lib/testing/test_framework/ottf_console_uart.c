// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdbool.h>
#include <stdint.h>

#include "hw/top/dt/api.h"   // Generated
#include "hw/top/dt/uart.h"  // Generated
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/base/status.h"
#include "sw/device/lib/dif/dif_pinmux.h"
#include "sw/device/lib/dif/dif_rv_plic.h"
#include "sw/device/lib/dif/dif_uart.h"
#include "sw/device/lib/runtime/irq.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_console.h"
#include "sw/device/lib/testing/test_framework/ottf_isrs.h"

#define MODULE_ID MAKE_MODULE_ID('o', 'c', 'u')

/**
 * OTTF console configuration parameters.
 */
enum {
  /**
   * Flow control parameters.
   */
  kFlowControlLowWatermark = 4,   // bytes
  kFlowControlHighWatermark = 8,  // bytes
  kFlowControlRxWatermark = kDifUartWatermarkByte8,
  /**
   * HART PLIC Target.
   */
  kPlicTarget = 0,
};

static status_t ottf_console_uart_getc(void *io) {
  ottf_console_t *console = io;
  uint8_t byte;
  TRY(dif_uart_byte_receive_polled(&console->data.uart.dif, &byte));
  TRY(ottf_console_flow_control(io, kOttfConsoleFlowControlAuto));
  return OK_STATUS(byte);
}

static size_t ottf_console_uart_sink(void *io, const char *buf, size_t len) {
  ottf_console_t *console = io;
  for (size_t i = 0; i < len; ++i) {
    if (dif_uart_byte_send_polled(&console->data.uart.dif, (uint8_t)buf[i]) !=
        kDifOk) {
      return i;
    }
  }
  return len;
}

/**
 * Finds the UART whose primary register block is at `base_addr`.
 */
static bool uart_from_base_addr(uintptr_t base_addr, dt_uart_t *uart) {
  for (size_t i = 0; i < kDtUartCount; i++) {
    if (base_addr == dt_uart_primary_reg_block((dt_uart_t)i)) {
      *uart = (dt_uart_t)i;
      return true;
    }
  }
  return false;
}

void ottf_console_configure_uart(ottf_console_t *console, uintptr_t base_addr) {
  dt_uart_t uart;
  CHECK(uart_from_base_addr(base_addr, &uart),
        "No UART at the console base address");
  console->type = kOttfConsoleUart;
  CHECK_DIF_OK(
      dif_uart_init(mmio_region_from_addr(base_addr), &console->data.uart.dif));
  CHECK(kUartBaudrate <= UINT32_MAX, "kUartBaudrate must fit in uint32_t");
  uint32_t clk_freq_hz =
      dt_clock_frequency(dt_uart_clock(uart, kDtUartClockClk));
  CHECK_DIF_OK(dif_uart_configure(&console->data.uart.dif,
                                  (dif_uart_config_t){
                                      .baudrate = (uint32_t)kUartBaudrate,
                                      .clk_freq_hz = clk_freq_hz,
                                      .parity_enable = kDifToggleDisabled,
                                      .parity = kDifUartParityEven,
                                      .tx_enable = kDifToggleEnabled,
                                      .rx_enable = kDifToggleEnabled,
                                  }));

  console->getc = ottf_console_uart_getc;
  console->sink = ottf_console_uart_sink;
}

static uint32_t get_flow_control_watermark_plic_id(ottf_console_t *console) {
  dt_uart_t uart;
  if (!uart_from_base_addr((uintptr_t)console->data.uart.dif.base_addr.base,
                           &uart)) {
    uart = kDtUart0;
  }
  return dt_uart_irq_to_plic_id(uart, kDtUartIrqRxWatermark);
}

void ottf_console_uart_flow_control_enable(ottf_console_t *console) {
  CHECK(console->type == kOttfConsoleUart);
  const dif_uart_t *uart = &console->data.uart.dif;
  CHECK_DIF_OK(dif_uart_watermark_rx_set(uart, kFlowControlRxWatermark));
  CHECK_DIF_OK(dif_uart_irq_set_enabled(uart, kDifUartIrqRxWatermark,
                                        kDifToggleEnabled));

  // Set IRQ priorities to MAX
  CHECK_DIF_OK(dif_rv_plic_irq_set_priority(
      &ottf_plic, get_flow_control_watermark_plic_id(console),
      kDifRvPlicMaxPriority));
  // Set Ibex IRQ priority threshold level
  CHECK_DIF_OK(dif_rv_plic_target_set_threshold(&ottf_plic, kPlicTarget,
                                                kDifRvPlicMinPriority));
  // Enable IRQs in PLIC
  CHECK_DIF_OK(dif_rv_plic_irq_set_enabled(
      &ottf_plic, get_flow_control_watermark_plic_id(console), kPlicTarget,
      kDifToggleEnabled));

  console->data.uart.flow_control_state = kOttfConsoleFlowControlAuto;
  irq_global_ctrl(true);
  irq_external_ctrl(true);
  // Make sure we're in the Resume state and we emit a Resume to the UART.
  ottf_console_flow_control(console, kOttfConsoleFlowControlResume);
}

// This version of the function is safe to call from within the ISR.
static status_t manage_flow_control(ottf_console_t *console,
                                    ottf_console_flow_control_t ctrl) {
  CHECK(console->type == kOttfConsoleUart);
  const dif_uart_t *uart = &console->data.uart.dif;
  if (console->data.uart.flow_control_state == kOttfConsoleFlowControlNone) {
    return OK_STATUS((int32_t)console->data.uart.flow_control_state);
  }
  if (ctrl == kOttfConsoleFlowControlAuto) {
    uint32_t avail;
    TRY(dif_uart_rx_bytes_available(uart, &avail));
    if (avail < kFlowControlLowWatermark &&
        console->data.uart.flow_control_state !=
            kOttfConsoleFlowControlResume) {
      ctrl = kOttfConsoleFlowControlResume;
    } else if (avail >= kFlowControlHighWatermark &&
               console->data.uart.flow_control_state !=
                   kOttfConsoleFlowControlPause) {
      ctrl = kOttfConsoleFlowControlPause;
    } else {
      return OK_STATUS((int32_t)console->data.uart.flow_control_state);
    }
  }
  uint8_t byte = (uint8_t)ctrl;
  CHECK_DIF_OK(dif_uart_bytes_send(uart, &byte, 1, NULL));
  console->data.uart.flow_control_state = ctrl;
  return OK_STATUS((int32_t)console->data.uart.flow_control_state);
}

static void update_watermark_irq_enable(ottf_console_t *console) {
  const dif_uart_t *uart = &console->data.uart.dif;
  uint32_t avail;
  CHECK_DIF_OK(dif_uart_rx_bytes_available(uart, &avail));
  if (avail < kFlowControlLowWatermark) {
    // Enable RX watermark interrupt when RX FIFO level is below the
    // watermark.
    CHECK_DIF_OK(dif_uart_irq_set_enabled(uart, kDifUartIrqRxWatermark,
                                          kDifToggleEnabled));
  } else if (avail >= kFlowControlHighWatermark) {
    // RX watermark interrupt is status type, so disable the interrupt whilst
    // RX FIFO is above the watermark to avoid an infinite loop of ISRs.
    CHECK_DIF_OK(dif_uart_irq_set_enabled(uart, kDifUartIrqRxWatermark,
                                          kDifToggleDisabled));
  }
}

bool ottf_console_uart_flow_control_isr(ottf_trapframe_t *exc_info,
                                        ottf_console_t *console) {
  CHECK(console->type == kOttfConsoleUart);
  const dif_uart_t *uart = &console->data.uart.dif;
  bool rx;
  CHECK_DIF_OK(dif_uart_irq_is_pending(uart, kDifUartIrqRxWatermark, &rx));
  if (rx) {
    manage_flow_control(console, kOttfConsoleFlowControlAuto);
    update_watermark_irq_enable(console);
    CHECK_DIF_OK(dif_uart_irq_acknowledge(uart, kDifUartIrqRxWatermark));
    return true;
  }
  return false;
}

// The public API has to save and restore interrupts to avoid an
// unexpected write to `console->data.uart.flow_control_state`.
status_t ottf_console_uart_flow_control(ottf_console_t *console,
                                        ottf_console_flow_control_t ctrl) {
  CHECK(console->type == kOttfConsoleUart);
  if (console->data.uart.flow_control_state == kOttfConsoleFlowControlNone) {
    return OK_STATUS(kOttfConsoleFlowControlNone);
  }
  const dif_uart_t *uart = &console->data.uart.dif;
  // Disable the RX watermark interrupt before snapshotting so that there's no
  // window between dif_uart_irq_restore_all and update_watermark_irq_enable
  // where it is incorrectly re-enabled.
  CHECK_DIF_OK(dif_uart_irq_set_enabled(uart, kDifUartIrqRxWatermark,
                                        kDifToggleDisabled));
  dif_uart_irq_enable_snapshot_t snapshot;
  CHECK_DIF_OK(dif_uart_irq_disable_all(uart, &snapshot));
  status_t s = manage_flow_control(console, ctrl);
  CHECK_DIF_OK(dif_uart_irq_restore_all(uart, &snapshot));
  update_watermark_irq_enable(console);
  return s;
}
