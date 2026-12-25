// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/testing/eg2/eg2_console.h"

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/testing/eg2/eg2_dev.h"

#include "hw/top/rv_core_ibex_regs.h"  // Generated.
#include "hw/top/uart_regs.h"          // Generated.

// The console's channel (eg2_console.h). Written by the chip bench before the
// CPU starts; the image's 0 keeps the console on UART0. A constant in .rodata,
// as kEg2Seed (eg2_params.c): the start-up code would overwrite a writable
// global.
OT_USED OT_SECTION(".rodata") volatile const uint32_t kEg2ConsoleDv = 0;

enum {
  // The DV window's console word: SW_DV_EG2_CONSOLE_ADDR in the chip bench's
  // chip_common_pkg.sv (after OTTF's status word at +0 and log word at +4).
  kEg2DvConsoleOffset = RV_CORE_IBEX_DV_SIM_WINDOW_REG_OFFSET + 8,
  // The first failing line kept for the verdict, cut to this length. Small on
  // purpose: several CHERIoT images are within a few bytes of their 4 KiB of
  // globals.
  kFailureSize = 40,
};

static uint8_t console_verbosity = kEg2VerbosityLow;

// The first console line that reported a failure, repeated in the UART verdict.
// Each line is built here until one matches; that one is kept.
static char failure[kFailureSize];
static uint8_t failure_len;
static bool failure_kept;

void eg2_console_init(void) {
  eg2_dev_write32(
      kDtInstanceIdUart0, UART_CTRL_REG_OFFSET,
      (1u << UART_CTRL_TX_BIT) |
          ((kUartNCOValue & UART_CTRL_NCO_MASK) << UART_CTRL_NCO_OFFSET));
}

void eg2_console_verbosity(eg2_verbosity_t verbosity) {
  console_verbosity = (uint8_t)verbosity;
}

static bool failure_has(const char *word) {
  for (uint32_t i = 0; i < failure_len; ++i) {
    uint32_t j = 0;
    while (word[j] != '\0' && i + j < failure_len &&
           failure[i + j] == word[j]) {
      ++j;
    }
    if (word[j] == '\0') {
      return true;
    }
  }
  return false;
}

static void note_failure(char c) {
  if (failure_kept) {
    return;
  }
  if (c == '\n' || c == '\r') {
    // The must-fail markers name a check ("NIST FAIL vector refused"); they are
    // not its failure.
    if (failure_len != 0 && !failure_has("EG2_INJECT_") &&
        (failure_has("FAIL") || failure_has("MISMATCH") ||
         failure_has("STATUS ") || failure_has("TRAP"))) {
      failure_kept = true;
      return;
    }
    failure_len = 0;
    return;
  }
  if (failure_len < kFailureSize) {
    failure[failure_len++] = c;
  }
}

static uint32_t cycles(void) {
  uint32_t value;
  __asm__ volatile("csrr %0, mcycle" : "=r"(value));
  return value;
}

// Set once UART0 stopped draining: the UART is skipped from then on and the
// test fails.
static bool uart_stalled;

bool eg2_console_uart_stalled(void) { return uart_stalled; }

// Waits up to 10 ms for UART0's STATUS bit `bit` to read `want` (a character
// takes under 1 ms).
static bool uart_wait(uint32_t bit, bool want) {
  if (uart_stalled) {
    return false;
  }
  const uint32_t start = cycles();
  while (((eg2_dev_read32(kDtInstanceIdUart0, UART_STATUS_REG_OFFSET) >> bit) &
          1) != want) {
    if (cycles() - start >= (uint32_t)kClockFreqCpuHz / 100) {
      uart_stalled = true;
      if (kEg2ConsoleDv != 0) {
        // The DV console still works: name the wait that expired.
        for (const char *s = "FAIL uart0 stalled\r\n"; *s != '\0'; ++s) {
          eg2_dev_write32(kDtInstanceIdRvCoreIbex, kEg2DvConsoleOffset,
                          (uint8_t)*s);
        }
      }
      return false;
    }
  }
  return true;
}

static void uart_putc(char c) {
  if (uart_wait(UART_STATUS_TXFULL_BIT, false)) {
    eg2_dev_write32(kDtInstanceIdUart0, UART_WDATA_REG_OFFSET, (uint8_t)c);
  }
}

static void uart_puts(const char *s) {
  for (; *s != '\0'; ++s) {
    uart_putc(*s);
  }
}

static void putc_(char c) {
  note_failure(c);
  if (kEg2ConsoleDv != 0) {
    eg2_dev_write32(kDtInstanceIdRvCoreIbex, kEg2DvConsoleOffset,
                    ((uint32_t)console_verbosity << 8) | (uint8_t)c);
    return;
  }
  uart_putc(c);
}

void eg2_puts(const char *s) {
  for (; *s != '\0'; ++s) {
    putc_(*s);
  }
}

void eg2_puthex(uint32_t value) {
  for (int shift = 28; shift >= 0; shift -= 4) {
    uint32_t nibble = (value >> shift) & 0xf;
    putc_((char)(nibble < 10 ? '0' + nibble : 'a' + nibble - 10));
  }
}

void eg2_putdec(uint32_t value) {
  char digits[10];
  int n = 0;
  do {
    digits[n++] = (char)('0' + value % 10);
    value /= 10;
  } while (value != 0);
  while (n > 0) {
    putc_(digits[--n]);
  }
}

void eg2_uart_drain(void) {
  if (!uart_wait(UART_STATUS_TXIDLE_BIT, true)) {
    return;
  }
  // TXIDLE comes before the receiver has the last character: three more
  // character times (10 bits each) before the status word ends the run
  // (2026-10-27: on Verilator the final "\r\n" of "PASS!\r\n" was lost, so the
  // console never matched; about 2000 cycles there, a few on DV).
  uint32_t cycles =
      3u * 10u * ((uint32_t)kClockFreqCpuHz / (uint32_t)kUartBaudrate);
  for (uint32_t i = 0; i < cycles / 2u; ++i) {
    __asm__ volatile("nop");
  }
}

void eg2_console_uart_verdict(bool passed) {
  if (passed) {
    uart_puts("PASS!\r\n");
  } else {
    uart_puts("FAIL! ");
    if (failure_kept) {
      for (uint32_t i = 0; i < failure_len; ++i) {
        uart_putc(failure[i]);
      }
    } else {
      uart_puts("(no failing console line: see the log)");
    }
    uart_puts("\r\n");
  }
  // The UART line must be out before the run ends on the status word.
  eg2_uart_drain();
}
