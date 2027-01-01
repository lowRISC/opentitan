// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_STATUS_H_
#define OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_STATUS_H_

/**
 * @file
 * @brief The status module: is the chip still healthy?
 *
 * `eg2_status_init` gives the module the alert handler: every alert and local
 * alert enabled, all in class D, which never escalates (its CTRL keeps EN
 * clear), so an alert is recorded and the test goes on. In RISC-V mode the
 * framework's test configuration sets OTTF's `ignore_alerts`, so OTTF's own
 * alert catcher stays out of the way.
 *
 * `eg2_status_check` sweeps, and reports on the console each thing that is not
 * as it should be:
 *   - every alert cause and local alert cause, and each class's accumulator and
 *     state;
 *   - every device's error interrupts (INTR_STATE, event-type error interrupts
 *     only);
 *   - every device's error flags in its status and error registers;
 *   - the execution mode (`misa`), against the mode the test was built for;
 *   - the reset reason: anything but a power-on reset.
 * Alerts are the top's alert IDs (`dt_alert_id_t`, e.g.
 * `kTopEarlgreyAlertIdUart1FatalFault`); DT gives each alert's device. Which
 * interrupts and registers are checked is listed in eg2_status.c, with offsets
 * from the IPs' register headers. What a test causes on purpose it declares
 * first (`eg2_status_expect_*`); an expected alert or interrupt that is missing
 * is a failure too.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/testing/eg2/eg2_dev.h"

#ifdef __cplusplus
extern "C" {
#endif

// Every function taking an alert ID traps for an ID at or above kDtAlertCount.

/** Room for an alert's label, "<device> alert <n>", with its terminator. */
enum { kEg2AlertLabelSize = 32 };

/**
 * Configures the alert handler: all alerts and local alerts enabled into class
 * D.
 */
void eg2_status_init(void);

/**
 * Sweeps the chip; returns true if nothing unexpected is set and nothing
 * expected is missing.
 */
bool eg2_status_check(void);

/**
 * Writes the alert's label, "<device> alert <n>" (e.g. "uart1 alert 0"), into
 * `buf`.
 */
void eg2_status_alert_label(size_t alert, char *buf, size_t size);

/** Prints the alert's label on the console. */
void eg2_status_put_alert(size_t alert);

/** Declares that the test raises `alert` on purpose. */
void eg2_status_expect_alert(size_t alert);

/**
 * Sets the exact KMAC ERR_CODE expected at teardown. It retains the last error
 * until reset.
 */
void eg2_status_expect_kmac_error(uint32_t expected);

/**
 * Sets the exact HMAC ERR_CODE expected at teardown. It retains the last error
 * until reset.
 */
void eg2_status_expect_hmac_error(uint32_t expected);

/**
 * Declares that the test raises the error interrupts `mask` of device `dev` on
 * purpose. `dev` is the alert handler or a device with error interrupts; any
 * other device traps.
 */
void eg2_status_expect_intr(dt_instance_id_t dev, uint32_t mask);

/** Raises `alert` through its device's ALERT_TEST register. */
void eg2_status_raise_alert(size_t alert);

/** A device whose error interrupts the sweep checks. */
typedef struct eg2_status_intr {
  dt_instance_id_t dev;
  uint32_t state_offset;  // INTR_STATE
  uint32_t test_offset;   // INTR_TEST
  uint32_t mask;          // its error interrupts
} eg2_status_intr_t;

/** The number of devices whose error interrupts the sweep checks. */
size_t eg2_status_intr_count(void);

/** The `i`-th of those devices. */
const eg2_status_intr_t *eg2_status_intr(size_t i);

/**
 * Raises interrupts `mask` of device `dev` through its INTR_TEST register.
 * `dev` is the alert handler or a device with error interrupts; any other
 * device traps.
 */
void eg2_status_raise_intr(dt_instance_id_t dev, uint32_t mask);

/**
 * Waits until `alert` has reached the alert handler (its cause is set). Alerts
 * travel over a differential handshake and arrive some cycles after the write
 * that raised them. Returns false if it has not arrived after `max_polls`
 * reads.
 */
bool eg2_status_wait_alert(size_t alert, uint32_t max_polls);

/**
 * Clears what the test declared and caused: the expected alerts' causes, class
 * D's accumulator and interrupt, the expected interrupts. The expectations are
 * then forgotten.
 */
void eg2_status_clear_expected(void);

#ifdef __cplusplus
}  // extern "C"
#endif

#endif  // OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_STATUS_H_
