// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/testing/eg2/eg2_result.h"

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/lib/testing/eg2/eg2_status.h"

#include "hw/top/gpio_regs.h"          // Generated.
#include "hw/top/rv_core_ibex_regs.h"  // Generated.

// The DV status window's words, as OTTF's `test_status_set` writes them.
enum {
  kEg2DvInTest = 0x4354,
  kEg2DvPassed = 0x900d,
  kEg2DvFailed = 0xbaad,
};

// Non-zero: the run ends at its first failed check (eg2_fail_stop). Written by
// the chip bench for an _inject_fail image; the image's 0 runs every check.
OT_USED OT_SECTION(".rodata") volatile const uint32_t kEg2StopOnFail = 0;

static void dv_status(uint32_t word) {
  eg2_dev_write32(kDtInstanceIdRvCoreIbex,
                  RV_CORE_IBEX_DV_SIM_WINDOW_REG_OFFSET, word);
}

void eg2_result_in_test(void) { dv_status(kEg2DvInTest); }

#ifdef EG2_RESULT_GPIO_PIN
static void gpio_verdict(bool passed) {
  const uint32_t pin = 1u << EG2_RESULT_GPIO_PIN;
  uint32_t out = eg2_dev_read32(kDtInstanceIdGpio0, GPIO_DIRECT_OUT_REG_OFFSET);
  eg2_dev_write32(
      kDtInstanceIdGpio0, GPIO_DIRECT_OE_REG_OFFSET,
      eg2_dev_read32(kDtInstanceIdGpio0, GPIO_DIRECT_OE_REG_OFFSET) | pin);
  if (passed) {
    eg2_dev_write32(kDtInstanceIdGpio0, GPIO_DIRECT_OUT_REG_OFFSET, out | pin);
    return;
  }
  // A failure toggles the pin, so a stuck-high pin is never taken for a pass,
  // and ends low.
  for (int i = 0; i < 8; ++i) {
    out ^= pin;
    eg2_dev_write32(kDtInstanceIdGpio0, GPIO_DIRECT_OUT_REG_OFFSET, out);
  }
  eg2_dev_write32(kDtInstanceIdGpio0, GPIO_DIRECT_OUT_REG_OFFSET, out & ~pin);
}
#else
static void gpio_verdict(bool passed) { (void)passed; }
#endif

bool eg2_test_end(bool passed) {
  passed = eg2_status_check() && passed && !eg2_console_uart_stalled();
#ifndef __CHERIOT__
  // In RISC-V mode OTTF reports the verdict on its own channel (the DV log on
  // sim_dv), without waiting for UART0: the UART's verdict goes out first.
  eg2_console_uart_verdict(passed);
  // The GPIO verdict follows the UART line, so a stall during that line cannot
  // leave a pass.
  passed = passed && !eg2_console_uart_stalled();
  gpio_verdict(passed);
#endif
  return passed && !eg2_console_uart_stalled();
}

void eg2_result_report(bool passed) {
  eg2_console_uart_verdict(passed);
  passed = passed && !eg2_console_uart_stalled();
#ifdef __CHERIOT__
  // CHERIoT mode: the GPIO verdict follows the UART line here, as in
  // eg2_test_end.
  gpio_verdict(passed);
#endif
  dv_status(passed ? kEg2DvPassed : kEg2DvFailed);
  for (;;) {
    __asm__ volatile("wfi");
  }
}

// The check an _inject_fail build broke and that has not failed yet
// (eg2_inject_armed), and how many checks the shared helpers have reported
// failed (eg2_inject_failed), saturating: the broken check counts as caught
// only as the run's first failure. One byte: several CHERIoT images are within
// a few bytes of their 4 KiB of globals.
static const char *inject_armed;
static uint8_t inject_fails_seen;

void eg2_inject_armed(const char *what) {
  inject_armed = what;
  eg2_puts("EG2_INJECT_ARMED ");
  eg2_puts(what);
  eg2_puts("\r\n");
}

void eg2_inject_failed(const char *what) {
  if (inject_fails_seen != UINT8_MAX) {
    ++inject_fails_seen;
  }
  const char *a = inject_armed;
  if (a == NULL) {
    return;
  }
  const char *w = what;
  while (*a != '\0' && *a == *w) {
    ++a;
    ++w;
  }
  if (*a != *w) {
    return;
  }
  inject_armed = NULL;
  // Another check failed first (a run without kEg2StopOnFail, e.g. behind
  // ROM_EXT, goes on after it): the run did not fail for the reason the build
  // broke.
  eg2_puts(inject_fails_seen == 1 ? "EG2_INJECT_CAUGHT "
                                  : "EG2_INJECT_OTHER_FIRST ");
  eg2_puts(what);
  eg2_puts("\r\n");
}

void eg2_fail_stop(void) {
  if (kEg2StopOnFail == 0) {
    return;
  }
  eg2_puts("EG2 must-fail run: stopped at the first failed check\r\n");
#ifndef __CHERIOT__
  gpio_verdict(false);
#endif
  eg2_result_report(false);
}
