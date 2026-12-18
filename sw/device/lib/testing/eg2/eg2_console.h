// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_CONSOLE_H_
#define OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_CONSOLE_H_

/**
 * @file
 * @brief The test's console, the same in both execution modes.
 *
 * The console has two channels, chosen by `kEg2ConsoleDv`, a constant the
 * chip bench may overwrite before the CPU starts:
 *
 * 1: the DV channel. Each character is one write to the DV window's console
 *    word (`rv_core_ibex` DV_SIM_WINDOW + 8), with the line's verbosity in
 *    bits 11:8. The bench prints each line with that UVM verbosity, so
 *    +UVM_VERBOSITY selects what is shown. It costs no simulated time.
 * 0: the image's own value. UART0's transmit FIFO, as on every other
 *    platform; each line takes the UART's time (about 350 us at 1 Mbaud).
 *
 * `eg2_console_init` sets UART0 up where OTTF does not (on sim_dv, and in
 * CHERIoT mode).
 *
 * The console keeps the first line that reported a failure (one containing
 * `FAIL`, `MISMATCH`, `STATUS ` or `TRAP`, cut to 40 characters) for the
 * verdict on UART0.
 */

#include <stdbool.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/** Enables UART0's transmitter at the platform's baud rate. */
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
 * `kEg2VerbosityLow`.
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
