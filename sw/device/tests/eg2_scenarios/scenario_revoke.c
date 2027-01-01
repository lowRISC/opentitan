// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "hw/top/top_earlgrey.h"
#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/cheriot_mem_sys_regs.h"

#ifdef __CHERIOT__
// The test owns these disjoint, aligned windows in secondary SRAM. Keep
// the slot array allocated even if the engine does not finish in time.
static void *window(uint32_t address, uint32_t size) {
  void *root;
  __asm__ volatile("cspecialr %0, mtdc" : "=C"(root));
  return __builtin_cheri_bounds_set_exact(
      __builtin_cheri_address_set(root, address), size);
}
#endif

scenario_result_t scenario_revoke(const scenario_command_t *c) {
#ifndef __CHERIOT__
  (void)c;
  return (scenario_result_t){.status = kScenarioUnsupported};
#else
  scenario_result_t r = {.digest = kScenarioHashStart};
  const dt_instance_id_t dev = kDtInstanceIdCheriotMemSys;
  const uint32_t ready = CHERIOT_MEM_SYS_TBRE_REGWEN_REG_OFFSET;
  const uint32_t intr = CHERIOT_MEM_SYS_INTR_STATE_REG_OFFSET;
  const uint32_t addr = CHERIOT_MEM_SYS_TBRE_BASE_ADDR_SHADOWED_REG_OFFSET;
  const uint32_t size = CHERIOT_MEM_SYS_TBRE_NUM_CAPS_SHADOWED_REG_OFFSET;
  const uint32_t epoch = CHERIOT_MEM_SYS_TBRE_EPOCH_REG_OFFSET;
  const uint32_t sec = TOP_EARLGREY_SRAM_CTRL_SEC_RAM_BASE_ADDR;
  const uint32_t target = sec + 0x1000;
  const uint32_t granule =
      (target - TOP_EARLGREY_SRAM_CTRL_MAIN_RAM_BASE_ADDR) / 8;
  const uint32_t mask = 1u << (granule % 32);
  volatile uint32_t *bitmap = window(
      TOP_EARLGREY_CHERIOT_MEM_SYS_REVBM_BASE_ADDR + 4 * (granule / 32), 4);
  void *volatile *slots = window(sec + 0x2000, 0x2000);
  volatile uint32_t *traffic = window(sec + 0x1100, 64);
  const bool busy = c->id == kScenarioRevokeTraffic;
  const uint32_t count = c->arg[0];
  const uint32_t sweep = busy ? 1024 : count;
  scenario_equal(&r, eg2_dev_read32(dev, ready), 1);
  scenario_equal(&r, eg2_dev_read32(dev, intr) & 1, 0);
  if (r.status != kScenarioOk)
    return r;

  uint32_t saved = *bitmap;
  uint32_t saved_addr = eg2_dev_read32(dev, addr);
  uint32_t saved_size = eg2_dev_read32(dev, size);
  uint32_t prior = eg2_dev_read32(dev, epoch);
  scenario_equal(&r, saved & mask, 0);
  if (r.status != kScenarioOk)
    return r;

  for (uint32_t i = 0; i < sweep; ++i) {
    slots[i] = i < count ? window(target + 64 * (i & 1), 64) : (void *)0;
  }
  for (uint32_t i = 0; i < 16; ++i)
    traffic[i] = c->arg[2] ^ i;
  scenario_equal(&r, __builtin_cheri_tag_get(slots[0]), 1);
  scenario_equal(&r, __builtin_cheri_tag_get(slots[1]), 1);
  *bitmap = saved | mask;
  __asm__ volatile("fence rw, rw" ::: "memory");
  scenario_equal(&r, __builtin_cheri_tag_get(slots[0]), 0);
  scenario_equal(&r, __builtin_cheri_tag_get(slots[1]), 1);

  eg2_dev_write32_shadowed(dev, addr, sec + 0x2000);
  eg2_dev_write32_shadowed(dev, size, sweep);
  eg2_dev_write32(dev, CHERIOT_MEM_SYS_TBRE_START_REG_OFFSET, 1);
  if (busy) {
    for (uint32_t i = 0; i < 16; ++i)
      traffic[i] ^= c->arg[1];
    // Require the engine still to be active after the last store.
    scenario_equal(&r, eg2_dev_read32(dev, ready), 0);
  }
  bool done = false;
  for (unsigned i = 0; i < 20000; ++i) {
    if (eg2_dev_read32(dev, ready) == 1) {
      done = true;
      break;
    }
  }
  if (!scenario_check(&r, done, true, kScenarioTimeout)) {
    *bitmap = saved;
    return r;
  }
  scenario_equal(
      &r, eg2_dev_read32(dev, CHERIOT_MEM_SYS_TBRE_STATUS_REG_OFFSET), 0);
  scenario_equal(&r, eg2_dev_read32(dev, epoch), prior + 2);
  scenario_equal(&r, eg2_dev_read32(dev, intr) & 1, 1);

  // Remove the load barrier before checking persistence of every tag.
  *bitmap = saved;
  __asm__ volatile("fence rw, rw" ::: "memory");
  for (uint32_t i = 0; i < count; ++i) {
    scenario_equal(&r, __builtin_cheri_tag_get(slots[i]), i & 1);
    slots[i] = (void *)0;
  }
  uint32_t mismatch = 0;
  for (uint32_t i = 0; i < 16; ++i) {
    mismatch |= traffic[i] ^ c->arg[2] ^ i ^ (busy ? c->arg[1] : 0);
    traffic[i] = 0;
  }
  scenario_equal(&r, mismatch, 0);
  eg2_dev_write32(dev, intr, 1);
  eg2_dev_write32_shadowed(dev, addr, saved_addr);
  eg2_dev_write32_shadowed(dev, size, saved_size);
  scenario_check(&r, *bitmap, saved, kScenarioCleanupFailure);
  scenario_check(&r, eg2_dev_read32(dev, addr), saved_addr,
                 kScenarioCleanupFailure);
  scenario_check(&r, eg2_dev_read32(dev, size), saved_size,
                 kScenarioCleanupFailure);
  scenario_check(&r, eg2_dev_read32(dev, intr) & 1, 0, kScenarioCleanupFailure);
  return r;
#endif
}
