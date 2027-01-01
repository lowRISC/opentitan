// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Scenario 2, warm reset: software resets the chip and the next boot checks
// what the reset kept and what it cleared.

#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/silicon_creator/lib/drivers/retention_sram.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/rstmgr_regs.h"
#include "hw/top/rv_core_ibex_regs.h"
#include "hw/top/uart_regs.h"

enum {
  kRecordMagic = 0x52534345,  // "ECSR"
  kPatternWords = 4,
  // How many reads of the UART register to wait for the reset.
  kResetPolls = 1000,
  // A baud rate that is not the reset value; nothing is sent.
  kUartMarker = 32u << UART_CTRL_NCO_OFFSET,
};

// The command in flight, kept in the owner's part of the retention SRAM. The
// test ROM does not write there.
typedef struct reset_record {
  uint32_t magic;
  uint32_t frame[kScenarioWords];
  uint32_t pattern[kPatternWords];
} reset_record_t;

static volatile reset_record_t *record(void) {
  return (volatile reset_record_t *)retention_sram_get()->owner.reserved;
}

static uint32_t expected_reason = 1u << RSTMGR_RESET_INFO_POR_BIT;

uint32_t scenario_expected_reset_reason(void) { return expected_reason; }

// Word `i` of the pattern; the odd multiplier makes the words differ.
static uint32_t pattern_word(uint32_t seed, uint32_t i) {
  return seed ^ (0x9e3779b9u * i);
}

scenario_result_t scenario_warm_reset(const scenario_command_t *command) {
  scenario_result_t r = {.digest = kScenarioHashStart};
  volatile reset_record_t *saved = record();
  uint32_t frame[kScenarioWords];
  scenario_encode(command, frame);
  for (uint32_t i = 0; i < kScenarioWords; ++i) {
    saved->frame[i] = frame[i];
  }
  for (uint32_t i = 0; i < kPatternWords; ++i) {
    saved->pattern[i] = pattern_word(command->arg[0], i);
  }
  eg2_dev_write32(kDtInstanceIdUart2, UART_CTRL_REG_OFFSET, kUartMarker);
  if (eg2_dev_read32(kDtInstanceIdUart2, UART_CTRL_REG_OFFSET) != kUartMarker) {
    r.status = kScenarioDataMismatch;
    return r;
  }
  saved->magic = kRecordMagic;
  eg2_dev_write32(kDtInstanceIdRstmgr, RSTMGR_RESET_REQ_REG_OFFSET,
                  kMultiBitBool4True);
  for (uint32_t i = 0; i < kResetPolls; ++i) {
    (void)eg2_dev_read32(kDtInstanceIdUart2, UART_CTRL_REG_OFFSET);
  }
  // The chip did not reset.
  saved->magic = 0;
  r.status = kScenarioTimeout;
  return r;
}

bool scenario_reset_resume(scenario_command_t *command,
                           scenario_result_t *result) {
  const uint32_t reason = retention_sram_get()->creator.reset_reasons;
  volatile reset_record_t *saved = record();
  if (reason == 1u << RSTMGR_RESET_INFO_POR_BIT) {
    return false;
  }
  expected_reason = 1u << RSTMGR_RESET_INFO_SW_RESET_BIT;
  *command = (scenario_command_t){0};
  *result = (scenario_result_t){.digest = kScenarioHashStart};
  uint32_t frame[kScenarioWords];
  for (uint32_t i = 0; i < kScenarioWords; ++i) {
    frame[i] = saved->frame[i];
  }
  const bool valid = saved->magic == kRecordMagic &&
                     scenario_decode(frame, frame[2], command) &&
                     command->id == kScenarioWarmReset;
  // Another reset must not find this record.
  saved->magic = 0;
  // 1: the command survived the reset.
  scenario_equal(result, valid, true);
  if (!valid) {
    return true;
  }
  // 2: the software request is the only reset reason.
  scenario_equal(result, reason, expected_reason);
  // 3-6: the retention SRAM kept the pattern.
  for (uint32_t i = 0; i < kPatternWords; ++i) {
    scenario_equal(result, saved->pattern[i], pattern_word(command->arg[0], i));
  }
  // 7: the reset cleared a peripheral's configuration.
  scenario_equal(result,
                 eg2_dev_read32(kDtInstanceIdUart2, UART_CTRL_REG_OFFSET),
                 UART_CTRL_REG_RESVAL);
  // 8: the CPU is in the image's mode again.
#ifdef __CHERIOT__
  const uint32_t mode = kMultiBitBool4True;
#else
  const uint32_t mode = RV_CORE_IBEX_CHERIOT_ENA_REG_RESVAL;
#endif
  scenario_equal(result,
                 eg2_dev_read32(kDtInstanceIdRvCoreIbex,
                                RV_CORE_IBEX_CHERIOT_ENA_REG_OFFSET),
                 mode);
  if (result->status == kScenarioOk) {
    // The host compares the recovered seed with the one it sent.
    result->digest = command->arg[0];
  }
  return true;
}
