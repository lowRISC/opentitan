// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/testing/eg2/eg2_result.h"

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/lib/testing/eg2/eg2_status.h"

#include "hw/top/rv_core_ibex_regs.h"  // Generated.

// The DV status window's words, as OTTF's `test_status_set` writes them.
enum {
  kEg2DvInTest = 0x4354,
  kEg2DvPassed = 0x900d,
  kEg2DvFailed = 0xbaad,
};

// Non-zero: the run ends at its first failed check (eg2_fail_stop). The bench
// writes it for a run that must fail; the image's 0 runs every check.
OT_USED OT_SECTION(".rodata") volatile const uint32_t kEg2StopOnFail = 0;

static void dv_status(uint32_t word) {
  eg2_dev_write32(kEg2DevRvCoreIbexCfg, RV_CORE_IBEX_DV_SIM_WINDOW_REG_OFFSET,
                  word);
}

void eg2_result_in_test(void) { dv_status(kEg2DvInTest); }

bool eg2_test_end(bool passed) {
  passed = eg2_status_check() && passed && !eg2_console_uart_stalled();
#ifndef __CHERIOT__
  // In RISC-V mode OTTF reports the verdict on its own channel without waiting
  // for UART0, so the UART's verdict goes out first.
  eg2_console_uart_verdict(passed);
#endif
  return passed && !eg2_console_uart_stalled();
}

void eg2_result_report(bool passed) {
  eg2_console_uart_verdict(passed);
  passed = passed && !eg2_console_uart_stalled();
  dv_status(passed ? kEg2DvPassed : kEg2DvFailed);
  for (;;) {
    __asm__ volatile("wfi");
  }
}

// The armed check that has not failed yet, and how many checks have failed so
// far (saturating).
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
  // Another check failed first: the run did not fail for the reason the build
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
  eg2_result_report(false);
}
