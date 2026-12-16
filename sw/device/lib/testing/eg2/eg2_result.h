// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_RESULT_H_
#define OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_RESULT_H_

/**
 * @file
 * @brief The test's verdict, the same in both execution modes.
 *
 * The verdict goes two ways:
 *
 * - UART0, whichever channel the console uses: `PASS!`, or `FAIL! ` followed
 *   by the first console line that reported a failure, so the UART alone says
 *   why;
 * - the DV status window of `rv_core_ibex`: 0x900d or 0xbaad, which the bench
 *   watches. OTTF writes it in RISC-V mode, `eg2_result_report` in CHERIoT
 *   mode.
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
 * RISC-V mode the UART verdict (in CHERIoT mode `eg2_result_report` gives it).
 * Returns `passed` and the sweep's verdict. The framework's `test_main` calls
 * it after the test's body.
 */
bool eg2_test_end(bool passed);

/**
 * Reports the verdict on the console and in the DV status window, then parks
 * the core. For CHERIoT mode and tests without OTTF; in RISC-V mode OTTF does
 * this.
 */
void eg2_result_report(bool passed) __attribute__((noreturn));

/**
 * Called by the check helpers after they have printed a failed check. In a run
 * that must fail (the bench sets `kEg2StopOnFail`) it reports the failure at
 * once and parks the core: the failure is what the run has to show, and the
 * rest of the test would only take time. Otherwise it returns.
 */
void eg2_fail_stop(void);

/**
 * Which check a must-fail build broke, and whether that check is what failed. A
 * must-fail run passes only when the check it broke is the run's first failure.
 *
 * eg2_inject_armed(what): called where the build breaks the expected value of
 * check `what`, before that check runs; prints `EG2_INJECT_ARMED <what>`.
 * eg2_inject_failed(what): called by every shared check helper when check
 * `what` fails, after its failure line and before eg2_fail_stop(). When `what`
 * is the armed check it prints `EG2_INJECT_CAUGHT <what>` if it is the run's
 * first failed check, else `EG2_INJECT_OTHER_FIRST <what>`.
 */
void eg2_inject_armed(const char *what);
void eg2_inject_failed(const char *what);

#ifdef __cplusplus
}  // extern "C"
#endif

#endif  // OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_RESULT_H_
