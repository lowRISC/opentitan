// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Scenario 1, cold boot: what a power-on boot left, as this image sees it.

#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/silicon_creator/lib/drivers/retention_sram.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/rstmgr_regs.h"
#include "hw/top/rv_core_ibex_regs.h"
#include "hw/top/sram_ctrl_regs.h"

enum {
  kMisaE = 1u << 4,
  kMisaI = 1u << 8,
};

scenario_result_t scenario_cold_boot(const scenario_command_t *command) {
  (void)command;
  scenario_result_t r = {.digest = kScenarioHashStart};
#ifdef __CHERIOT__
  const uint32_t isa = kMisaE;
  const uint32_t mode = kMultiBitBool4True;
#else
  // A RISC-V image never writes CHERIOT_ENA, so it keeps its reset value.
  const uint32_t isa = kMisaI;
  const uint32_t mode = RV_CORE_IBEX_CHERIOT_ENA_REG_RESVAL;
#endif
  uint32_t misa;
  __asm__ volatile("csrr %0, misa" : "=r"(misa));
  // 1: the base instruction set the image was built for.
  scenario_equal(&r, misa & (kMisaE | kMisaI), isa);
  // 2: the CHERIoT mode register.
  scenario_equal(&r,
                 eg2_dev_read32(kDtInstanceIdRvCoreIbex,
                                RV_CORE_IBEX_CHERIOT_ENA_REG_OFFSET),
                 mode);
  // 3: a power-on reset, as the test ROM recorded it before clearing
  // RESET_INFO.
  r.observation = retention_sram_get()->creator.reset_reasons;
  scenario_equal(&r, r.observation, 1u << RSTMGR_RESET_INFO_POR_BIT);
  r.has_observation = true;
  const uint32_t status =
      eg2_dev_read32(kDtInstanceIdSramCtrlMain, SRAM_CTRL_STATUS_REG_OFFSET);
  // 4: no new main SRAM scrambling key from OTP; the test ROM never asks.
  scenario_equal(&r, (status >> SRAM_CTRL_STATUS_SCR_KEY_VALID_BIT) & 1, 0);
  // 5: no main SRAM initialisation error.
  scenario_equal(&r, (status >> SRAM_CTRL_STATUS_INIT_ERROR_BIT) & 1, 0);
  return r;
}
