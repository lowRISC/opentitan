// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Scenario 1, cold boot: what a power-on boot left, as this image sees it.

#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/silicon_creator/lib/drivers/retention_sram.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/lc_ctrl_regs.h"
#include "hw/top/otp_ctrl_regs.h"
#include "hw/top/rstmgr_regs.h"
#include "hw/top/rv_core_ibex_regs.h"
#include "hw/top/rv_timer_regs.h"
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

scenario_result_t scenario_handover(const scenario_command_t *command) {
#ifndef __CHERIOT__
  (void)command;
  return (scenario_result_t){.status = kScenarioUnsupported};
#else
  scenario_result_t r = {.digest = kScenarioHashStart};
  const bool irq = command->id == kScenarioHandoverInterrupt;
  const uint32_t timer_bit = 1u << 7;
  // The RISC-V hook records MIP.MTIP at retention offset 0xd00, in
  // the test-owned part of the silicon owner area.
  volatile uint32_t *before =
      &retention_sram_get()->owner.reserved[(0xd00 - 0x800) / 4];
  uint32_t pending;
  __asm__ volatile("csrr %0, mip" : "=r"(pending));
  scenario_equal(&r, *before, irq ? timer_bit : 0);
  r.observation = pending & timer_bit;
  r.has_observation = true;
  scenario_equal(&r, r.observation, irq ? timer_bit : 0);
  scenario_equal(
      &r, eg2_dev_read32(kDtInstanceIdRvTimer, RV_TIMER_INTR_STATE0_REG_OFFSET),
      irq);
  if (irq) {
    eg2_dev_write32(kDtInstanceIdRvTimer, RV_TIMER_INTR_ENABLE0_REG_OFFSET, 0);
    eg2_dev_write32(kDtInstanceIdRvTimer, RV_TIMER_INTR_STATE0_REG_OFFSET, 1);
    for (unsigned i = 0; i < 512; ++i) {
      __asm__ volatile("csrr %0, mip" : "=r"(pending));
      if ((pending & timer_bit) == 0)
        break;
    }
  }
  scenario_check(&r, pending & timer_bit, 0, kScenarioCleanupFailure);
  *before = 0;
  scenario_check(&r, *before, 0, kScenarioCleanupFailure);

  // The hook closes these 17 write enables before the switch.
  const dt_instance_id_t sram[] = {
      kDtInstanceIdSramCtrlMain,
      kDtInstanceIdSramCtrlSec,
      kDtInstanceIdSramCtrlRet,
      kDtInstanceIdSramCtrlMeta,
  };
  for (unsigned i = 0; i < 4; ++i) {
    scenario_equal(
        &r, eg2_dev_read32(sram[i], SRAM_CTRL_EXEC_REGWEN_REG_OFFSET), 0);
    scenario_equal(
        &r, eg2_dev_read32(sram[i], SRAM_CTRL_CTRL_REGWEN_REG_OFFSET), 0);
  }
  scenario_equal(&r,
                 eg2_dev_read32(kDtInstanceIdOtpCtrl,
                                OTP_CTRL_CHECK_TRIGGER_REGWEN_REG_OFFSET),
                 0);
  scenario_equal(
      &r,
      eg2_dev_read32(kDtInstanceIdOtpCtrl, OTP_CTRL_CHECK_REGWEN_REG_OFFSET),
      0);
  scenario_equal(&r,
                 eg2_dev_read32(kDtInstanceIdLcCtrl,
                                LC_CTRL_CLAIM_TRANSITION_IF_REGWEN_REG_OFFSET),
                 0);
  const uint32_t offsets[] = {
      RV_CORE_IBEX_IBUS_REGWEN_0_REG_OFFSET,
      RV_CORE_IBEX_IBUS_REGWEN_1_REG_OFFSET,
      RV_CORE_IBEX_DBUS_REGWEN_0_REG_OFFSET,
      RV_CORE_IBEX_DBUS_REGWEN_1_REG_OFFSET,
      RV_CORE_IBEX_MCOUNTEREN_WRITABLE_REGWEN_REG_OFFSET,
      RV_CORE_IBEX_NMI_ENABLE_REGWEN_REG_OFFSET,
      RV_CORE_IBEX_CHERIOT_ENA_REGWEN_REG_OFFSET,
  };
  for (unsigned i = 0; i < sizeof(offsets) / sizeof(offsets[0]); ++i) {
    scenario_equal(&r, eg2_dev_read32(kDtInstanceIdRvCoreIbex, offsets[i]), 0);
  }
  uint32_t misa;
  __asm__ volatile("csrr %0, misa" : "=r"(misa));
  scenario_equal(&r, misa & (kMisaE | kMisaI), kMisaE);
  scenario_equal(&r,
                 eg2_dev_read32(kDtInstanceIdRvCoreIbex,
                                RV_CORE_IBEX_CHERIOT_ENA_REG_OFFSET),
                 kMultiBitBool4True);
  void *volatile slot = &r;
  scenario_equal(&r, __builtin_cheri_tag_get(slot), 1);
  return r;
#endif
}
