// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "hw/top/dt/uart.h"
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/dif/dif_uart.h"
#include "sw/device/lib/runtime/hart.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"

static const uint8_t kSendData[] = "Smoke test!";

OTTF_DEFINE_TEST_CONFIG(.enable_concurrency = false,
                        .console.test_may_clobber = true, );

#ifdef __CHERIOT__
/**
 * More than 4 KiB of globals, so that some accesses fall outside the +/-2 KiB
 * range of `cgp` and the linker must load their capabilities from the
 * captable in the `.got` section (see `cheriot/ottf_common.ld`).
 */
static volatile uint32_t far_buffer[2048];
static volatile uint32_t far_value = 0xa5a5a5a5;

static void check_far_globals(void) {
  for (size_t i = 0; i < sizeof(far_buffer) / sizeof(far_buffer[0]); ++i) {
    far_buffer[i] = (uint32_t)i ^ 0x5a5a5a5a;
  }
  CHECK(far_buffer[0] == 0x5a5a5a5a);
  CHECK(far_buffer[1024] == (1024 ^ 0x5a5a5a5a));
  CHECK(far_buffer[2047] == (2047 ^ 0x5a5a5a5a));
  CHECK(far_value == 0xa5a5a5a5);
}
#endif  // __CHERIOT__

bool test_main(void) {
#ifdef __CHERIOT__
  check_far_globals();
#endif  // __CHERIOT__

  dif_uart_t uart;
  CHECK_DIF_OK(dif_uart_init_from_dt(kDtUart0, &uart));
  CHECK(kUartBaudrate <= UINT32_MAX, "kUartBaudrate must fit in uint32_t");
  CHECK(kClockFreqPeripheralHz <= UINT32_MAX,
        "kClockFreqPeripheralHz must fit in uint32_t");
  CHECK_DIF_OK(dif_uart_configure(
      &uart, (dif_uart_config_t){
                 .baudrate = (uint32_t)kUartBaudrate,
                 .clk_freq_hz = (uint32_t)kClockFreqPeripheralHz,
                 .parity_enable = kDifToggleDisabled,
                 .parity = kDifUartParityEven,
                 .tx_enable = kDifToggleEnabled,
                 .rx_enable = kDifToggleEnabled,
             }));
  CHECK_DIF_OK(
      dif_uart_loopback_set(&uart, kDifUartLoopbackSystem, kDifToggleEnabled));
  CHECK_DIF_OK(dif_uart_fifo_reset(&uart, kDifUartDatapathAll));

  // Send all bytes in `kSendData`, and check that they are received via
  // the loopback mechanism.
  for (int i = 0; i < sizeof(kSendData); ++i) {
    CHECK_DIF_OK(dif_uart_byte_send_polled(&uart, kSendData[i]));

    uint8_t receive_byte;
    CHECK_DIF_OK(dif_uart_byte_receive_polled(&uart, &receive_byte));
    CHECK(receive_byte == kSendData[i]);
  }

  return true;
}
