// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_CONSOLE_H_
#define OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_CONSOLE_H_

/**
 * @file
 * @brief The test's console, the same in both execution modes.
 *
 * The console has two channels, chosen by `kEg2ConsoleDv`, a constant the chip
 * bench may overwrite before the CPU starts (the image's 0 selects UART0):
 *   - 1, the DV channel: each character is one write to the DV window's console
 *     word (`rv_core_ibex` DV_SIM_WINDOW + 8), with the line's verbosity in
 *     bits 11:8. The bench prints each line in run.log with that UVM verbosity
 *     (`EG2_SW`), so +UVM_VERBOSITY selects what is shown. It avoids the UART's
 *     serialization, but each character is still one store;
 *   - 0, UART0's transmit FIFO, as on every other platform (Verilator, FPGA,
 *     silicon): the image's own value. Each line then takes the UART's time
 *     (about 350 us at 1 Mbaud). `eg2_console_init` sets UART0 up: in CHERIoT
 *     mode the framework's start-up code calls it, in RISC-V mode `test_main`
 *     does on sim_dv (OTTF sets the console up on every other platform, not on
 *     sim_dv).
 *
 * The console keeps the first line that reported a failure (one whose first 40
 * characters contain `FAIL`, `MISMATCH`, `STATUS ` or `TRAP`), cut to 40
 * characters, as a best-effort summary for the verdict on UART0 (eg2_result.h).
 * The pass or fail verdict does not depend on it.
 */

#include <stdbool.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/**
 * Enables UART0's transmitter at the platform's baud rate (CHERIoT mode only
 * needs it).
 */
void eg2_console_init(void);
/** The UVM verbosity the bench prints a console line with (DV channel only). */
typedef enum eg2_verbosity {
  kEg2VerbosityNone = 0,
  kEg2VerbosityLow = 1,
  kEg2VerbosityMedium = 2,
  kEg2VerbosityHigh = 3,
  kEg2VerbosityDebug = 4,
} eg2_verbosity_t;
/**
 * Sets the verbosity of the console lines that follow; the default is
 * `kEg2VerbosityLow`. A line reporting a failure (`FAIL`, `MISMATCH`, `STATUS
 * `, `TRAP`) is always printed, whatever its verbosity.
 */
void eg2_console_verbosity(eg2_verbosity_t verbosity);

/** Writes a NUL-terminated string to the console. */
void eg2_puts(const char *s);

/** Writes `value` as eight hex digits. */
void eg2_puthex(uint32_t value);

/**
 * Waits until UART0 has sent everything written to it, and the receiver had
 * time for the last character: before anything that stops the clock or the run
 * (a low-power entry, the status word).
 */
void eg2_uart_drain(void);

/** Writes `value` in decimal. */
void eg2_putdec(uint32_t value);

/**
 * The verdict line on UART0, whichever channel the console uses: `PASS!`, or
 * `FAIL! ` and the first console line that reported a failure. Waits until
 * UART0 has sent it.
 */
void eg2_console_uart_verdict(bool passed);

/** Whether UART0 stopped draining; the test then fails. */
bool eg2_console_uart_stalled(void);

#ifdef __cplusplus
}  // extern "C"
#endif

#endif  // OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_CONSOLE_H_
