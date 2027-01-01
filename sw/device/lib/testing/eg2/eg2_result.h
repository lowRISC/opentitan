// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_RESULT_H_
#define OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_RESULT_H_

/**
 * @file
 * @brief The test's verdict, the same in both execution modes.
 *
 * The verdict goes three ways:
 *   - UART0, whichever channel the console uses: `PASS!`, or `FAIL! ` followed
 *     by the first console line that reported a failure (one containing `FAIL`,
 *     `MISMATCH`, `STATUS ` or `TRAP`, cut to 40 characters), so the UART alone
 *     says why (OTTF prints its own verdict in RISC-V mode, `eg2_result_report`
 *     in CHERIoT mode);
 *   - the DV status window of `rv_core_ibex`: 0x900d or 0xbaad, which the bench
 *     watches;
 *   - optionally a GPIO pin, for runs without a UART reader: built with
 *     `EG2_RESULT_GPIO_PIN=<n>`, the pin goes high on a pass and toggles on a
 *     failure. Routing the GPIO to a pad is the platform's (pinmux), not the
 *     test's.
 */

#include <stdbool.h>
#include <stdint.h>

#include "sw/device/lib/testing/eg2/eg2_console.h"

#ifdef __cplusplus
extern "C" {
#endif

/** Marks the start of the test in the DV status window. */
void eg2_result_in_test(void);

/**
 * The end of a test: the final status sweep (`eg2_status_check`), then in
 * RISC-V mode the UART and GPIO verdicts (in CHERIoT mode `eg2_result_report`
 * gives them).
 * Returns `passed` and the sweep's verdict. The framework's `test_main` calls
 * it after the test's body.
 */
bool eg2_test_end(bool passed);

/**
 * Reports the verdict on the console and in the DV status window, then parks
 * the core. For CHERIoT mode and for tests without OTTF; in RISC-V mode OTTF
 * does this.
 */
void eg2_result_report(bool passed) __attribute__((noreturn));

/**
 * Called by the check helpers after they have printed a failed check. In a run
 * that must fail (the bench sets `kEg2StopOnFail` for an _inject_fail image) it
 * reports the failure at once and parks the core: the failure is what the run
 * has to show, and the rest of the test would only take time (hours for the
 * memory and register tests). Otherwise it returns.
 */
void eg2_fail_stop(void);

/**
 * Which check an _inject_fail build broke, and whether that check is what
 * failed. A must-fail run counts as the red run only when the check it broke
 * failed, not when a different check fails, the run hangs or the tool reports
 * an error.
 *
 * eg2_inject_armed(what): called where the build breaks the expected value of
 * check `what` (before that check runs); prints `EG2_INJECT_ARMED <what>`.
 * eg2_inject_failed(what): called by every shared check helper when check
 * `what` fails, after its failure line and before eg2_fail_stop(); when `what`
 * is the armed check it prints `EG2_INJECT_CAUGHT <what>` if it is the run's
 * first failed check, else `EG2_INJECT_OTHER_FIRST <what>` (once). It counts
 * every helper's failure, so the rule holds also where kEg2StopOnFail cannot be
 * set (a signed image behind ROM_EXT runs on after a failure).
 *
 * A grader needs the CAUGHT line before the verdict of every must-fail image
 * that can print the markers (one that links eg2_inject_failed). ARMED without
 * CAUGHT, OTHER_FIRST, or neither (a failure, hang or tool error before the
 * broken check) is a failure for another reason.
 */
void eg2_inject_armed(const char *what);
void eg2_inject_failed(const char *what);

#ifdef __cplusplus
}  // extern "C"
#endif

#endif  // OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_RESULT_H_
