// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_TESTS_EG2_SCENARIOS_SCENARIO_INTERNAL_H_
#define OPENTITAN_SW_DEVICE_TESTS_EG2_SCENARIOS_SCENARIO_INTERNAL_H_

// The check helpers of the scenario handlers.

#include "sw/device/tests/eg2_scenarios/scenario.h"

/**
 * Counts one check, mixes the checked value into the digest and, on the first
 * failure, records the check's number and `failure`.
 *
 * @param[in,out] r The scenario's result.
 * @param actual The value read.
 * @param expected The value it must have.
 * @param failure The status of a mismatch.
 * @return True if the values match.
 */
static inline bool scenario_check(scenario_result_t *r, uint32_t actual,
                                  uint32_t expected,
                                  scenario_status_t failure) {
  ++r->checks;
  r->digest = scenario_hash(r->digest, actual);
  if (actual == expected) {
    return true;
  }
  ++r->failures;
  if (r->status == kScenarioOk) {
    r->failed_check = r->checks;
    r->status = failure;
  }
  return false;
}

/** A check that must match exactly; a mismatch is kScenarioDataMismatch. */
static inline void scenario_equal(scenario_result_t *r, uint32_t actual,
                                  uint32_t expected) {
  scenario_check(r, actual, expected, kScenarioDataMismatch);
}

/** Scenario 1: what a power-on boot left. */
scenario_result_t scenario_cold_boot(const scenario_command_t *command);

/** Scenarios 3 and 4: check the switch with and without a timer request. */
scenario_result_t scenario_handover(const scenario_command_t *command);

/** Request a bench operation for the current command. */
void scenario_send_event(const scenario_command_t *command, uint32_t event,
                         uint32_t first, uint32_t second);

/** Scenario 32: exercise the debug module while the hart runs. */
scenario_result_t scenario_jtag(const scenario_command_t *command);

/** Request a bench operation and check its matching TPM acknowledgment. */
bool scenario_bench_sync(const scenario_command_t *command, uint32_t event,
                         uint32_t first, uint32_t second);

/** Scenario 66: check the selected key input at both levels. */
scenario_result_t scenario_sysrst(const scenario_command_t *command);

/** Poll for a reply while issuing concurrent traffic. */
bool scenario_reply_available(void);

/** Receive and validate the acknowledgment of an earlier request. */
bool scenario_read_ack(const scenario_command_t *command, uint32_t event,
                       uint32_t first, uint32_t second);

/** Check address decoding and CPU and debug system bus traffic. */
scenario_result_t scenario_fabric(const scenario_command_t *command);

/** Check two successive UART interrupts and restore the PLIC. */
scenario_result_t scenario_interrupt(const scenario_command_t *command);

/** Check UART alert delivery and clear the expected alert. */
scenario_result_t scenario_alert_route(const scenario_command_t *command);

/** Check lane writes and surrounding words in SRAM. */
scenario_result_t scenario_sram(const scenario_command_t *command);

/** Check tag invalidation and bounds on peripheral reads. */
scenario_result_t scenario_capability(const scenario_command_t *command);

/** Check persistent tag removal and preservation with an idle or active CPU. */
scenario_result_t scenario_revoke(const scenario_command_t *command);

/** Program and check a reserved data page with ECC enabled. */
scenario_result_t scenario_rram(const scenario_command_t *command);

/** Read public scratch data before and after the direct access lock. */
scenario_result_t scenario_otp(const scenario_command_t *command);

/** Gate an idle peripheral and check register access after restart. */
scenario_result_t scenario_clock(const scenario_command_t *command);

/** Check the HMAC peripheral in unkeyed SHA-256 mode. */
scenario_result_t scenario_hmac(const scenario_command_t *command);

/** Identify one intentionally corrupted SRAM comparison. */
scenario_result_t scenario_data_control(const scenario_command_t *command);

/** Toggle a GPIO1 pad and synchronize each observation. */
scenario_result_t scenario_gpio(const scenario_command_t *command);

/** Run a non-console UART in system loopback. */
scenario_result_t scenario_uart(const scenario_command_t *command);

/** Check both ends of a pad-to-pad I2C transfer. */
scenario_result_t scenario_i2c(const scenario_command_t *command);

/** Check ADC filter events and captured samples. */
scenario_result_t scenario_adc(const scenario_command_t *command);

#endif  // OPENTITAN_SW_DEVICE_TESTS_EG2_SCENARIOS_SCENARIO_INTERNAL_H_
