// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "hw/top/top_earlgrey.h"
#include "sw/device/lib/testing/eg2/eg2_dev.h"
#include "sw/device/tests/eg2_scenarios/scenario_internal.h"

#include "hw/top/rram_ctrl_regs.h"

enum {
  kEg2RramHostBase = TOP_EARLGREY_RRAM_CTRL_HOST_BASE_ADDR,
  kEg2RramHostSize = TOP_EARLGREY_RRAM_CTRL_HOST_SIZE_BYTES,
  kEg2RramPrimBase = TOP_EARLGREY_RRAM_MACRO_PRIM_BASE_ADDR,
  kEg2RramPageBytes = 512,
  kEg2RramWordBytes = 16,  // one RRAM word: four bus words
  kEg2RramDataPages = 4096,
  kEg2RramInfoPages = 8,
  kEg2RramOtpIntgPage = 4090,
  kEg2RramOtpFirstPage = 4091,
  kEg2RramOtpStartAddr = 0x1FF600,  // README "Address Map": OtpStartAddr
  kEg2RramOtpIntgAddr = 0x1FF400,   // OtpIntgStartAddr
  kEg2RramScratchFirstPage = 3584,
  kEg2RramScratchLastPage = 4089,
  kEg2RramMaxOpWords = 1024,
  kEg2RramFifoDepth = 16,
  kEg2RramExecMagic =
      0xa26a38f7,  // programmers_guide.md "Code Execution from RRAM"
  kEg2RramRegions = 10,
  kEg2RramMubiTrue = 0x6,
  kEg2RramMubiFalse = 0x9,
};

/** Region attributes (MP_REGION_CFG, DEFAULT_REGION, INFO_PAGE_CFG): each
 * MuBi4True when set. */
enum {
  kEg2RramAttrRd = 1u << 0,
  kEg2RramAttrWr = 1u << 1,
  kEg2RramAttrScr = 1u << 2,
  kEg2RramAttrEcc = 1u << 3,
  kEg2RramAttrAll = 0xf,
};

/** Controller operations (CONTROL.OP) and partitions (CONTROL.PARTITION). */
enum {
  kEg2RramOpRead = 0,
  kEg2RramOpWrite = 1,
  kEg2RramOpRewrite = 2,
  kEg2RramPartData = 0,
  kEg2RramPartInfo = 1,
};

typedef struct eg2_rram_result {
  uint32_t op_status;  // OP_STATUS (done, err)
  uint32_t err_code;   // ERR_CODE, read before it is cleared
  uint32_t err_addr;   // ERR_ADDR
  uint32_t words;      // words pushed or popped
} eg2_rram_result_t;

static uint32_t eg2_rram_reg(uint32_t offset) {
  return eg2_dev_read32(kDtInstanceIdRramCtrl, offset);
}

static void eg2_rram_reg_wr(uint32_t offset, uint32_t value) {
  eg2_dev_write32(kDtInstanceIdRramCtrl, offset, value);
}

static bool eg2_rram_wait_init(uint32_t polls) {
  const uint32_t ready = (1u << RRAM_CTRL_STATUS_INIT_DONE_BIT) |
                         (1u << RRAM_CTRL_STATUS_KEYS_VALID_BIT);
  if ((eg2_rram_reg(RRAM_CTRL_STATUS_REG_OFFSET) & ready) != ready) {
    eg2_rram_reg_wr(RRAM_CTRL_INIT_REG_OFFSET, 1u << RRAM_CTRL_INIT_VAL_BIT);
  }
  for (uint32_t i = 0; i < polls; ++i) {
    if ((eg2_rram_reg(RRAM_CTRL_STATUS_REG_OFFSET) & ready) == ready) {
      return true;
    }
  }
  return false;
}

static uint32_t mubi(uint32_t attrs, uint32_t bit) {
  return (attrs & bit) ? kEg2RramMubiTrue : kEg2RramMubiFalse;
}

static uint32_t eg2_rram_region_cfg(uint32_t attrs) {
  return (uint32_t)kEg2RramMubiTrue << RRAM_CTRL_MP_REGION_CFG_0_EN_0_OFFSET |
         mubi(attrs, kEg2RramAttrRd)
             << RRAM_CTRL_MP_REGION_CFG_0_RD_EN_0_OFFSET |
         mubi(attrs, kEg2RramAttrWr)
             << RRAM_CTRL_MP_REGION_CFG_0_WR_EN_0_OFFSET |
         mubi(attrs, kEg2RramAttrScr)
             << RRAM_CTRL_MP_REGION_CFG_0_SCRAMBLE_EN_0_OFFSET |
         mubi(attrs, kEg2RramAttrEcc)
             << RRAM_CTRL_MP_REGION_CFG_0_ECC_EN_0_OFFSET;
}

static uint32_t eg2_rram_free_region(void) {
  for (uint32_t i = kEg2RramRegions; i-- > 0;) {
    uint32_t cfg = eg2_rram_reg(RRAM_CTRL_MP_REGION_CFG_0_REG_OFFSET + 4 * i);
    uint32_t regwen =
        eg2_rram_reg(RRAM_CTRL_REGION_CFG_REGWEN_0_REG_OFFSET + 4 * i);
    if ((cfg & 0xf) != kEg2RramMubiTrue && (regwen & 1) != 0) {
      return i;
    }
  }
  return kEg2RramRegions;
}

static void eg2_rram_region_off(uint32_t idx) {
  eg2_rram_reg_wr(RRAM_CTRL_MP_REGION_CFG_0_REG_OFFSET + 4 * idx,
                  RRAM_CTRL_MP_REGION_CFG_0_REG_RESVAL);
}

static void eg2_rram_region_set(uint32_t idx, uint32_t base_page,
                                uint32_t pages, uint32_t attrs) {
  // Disabled while the placement changes, so no half-written region is ever
  // active.
  eg2_rram_region_off(idx);
  eg2_rram_reg_wr(RRAM_CTRL_MP_REGION_0_REG_OFFSET + 4 * idx,
                  (base_page & RRAM_CTRL_MP_REGION_0_BASE_0_MASK)
                          << RRAM_CTRL_MP_REGION_0_BASE_0_OFFSET |
                      ((pages - 1) & RRAM_CTRL_MP_REGION_0_SIZE_0_MASK)
                          << RRAM_CTRL_MP_REGION_0_SIZE_0_OFFSET);
  eg2_rram_reg_wr(RRAM_CTRL_MP_REGION_CFG_0_REG_OFFSET + 4 * idx,
                  eg2_rram_region_cfg(attrs));
}

static void eg2_rram_start(uint32_t op, uint32_t part, uint32_t byte_addr,
                           uint32_t words) {
  eg2_rram_reg_wr(RRAM_CTRL_OP_STATUS_REG_OFFSET, 0);
  eg2_rram_reg_wr(RRAM_CTRL_ADDR_REG_OFFSET, byte_addr);
  uint32_t ctrl = (op & RRAM_CTRL_CONTROL_OP_MASK)
                      << RRAM_CTRL_CONTROL_OP_OFFSET |
                  (part & 1) << RRAM_CTRL_CONTROL_PARTITION_BIT |
                  ((words - 1) & RRAM_CTRL_CONTROL_NUM_MASK)
                      << RRAM_CTRL_CONTROL_NUM_OFFSET;
  // The fields first, then START with them (CONTROL.START: "only ... at the
  // same time or after the other fields").
  eg2_rram_reg_wr(RRAM_CTRL_CONTROL_REG_OFFSET, ctrl);
  eg2_rram_reg_wr(RRAM_CTRL_CONTROL_REG_OFFSET,
                  ctrl | 1u << RRAM_CTRL_CONTROL_START_BIT);
}

static bool eg2_rram_push(uint32_t word, uint32_t polls) {
  for (uint32_t i = 0; i < polls; ++i) {
    if (!(eg2_rram_reg(RRAM_CTRL_STATUS_REG_OFFSET) &
          (1u << RRAM_CTRL_STATUS_WR_FULL_BIT))) {
      eg2_rram_reg_wr(RRAM_CTRL_WR_FIFO_REG_OFFSET, word);
      return true;
    }
  }
  return false;
}

static bool eg2_rram_pop(uint32_t *word, uint32_t polls) {
  for (uint32_t i = 0; i < polls; ++i) {
    if (!(eg2_rram_reg(RRAM_CTRL_STATUS_REG_OFFSET) &
          (1u << RRAM_CTRL_STATUS_RD_EMPTY_BIT))) {
      *word = eg2_rram_reg(RRAM_CTRL_RD_FIFO_REG_OFFSET);
      return true;
    }
  }
  return false;
}

static bool eg2_rram_wait_done(eg2_rram_result_t *r, uint32_t polls) {
  for (uint32_t i = 0; i < polls; ++i) {
    uint32_t st = eg2_rram_reg(RRAM_CTRL_OP_STATUS_REG_OFFSET);
    if (st & (1u << RRAM_CTRL_OP_STATUS_DONE_BIT)) {
      r->op_status = st;
      r->err_code = eg2_rram_reg(RRAM_CTRL_ERR_CODE_REG_OFFSET);
      r->err_addr = eg2_rram_reg(RRAM_CTRL_ERR_ADDR_REG_OFFSET);
      eg2_rram_reg_wr(RRAM_CTRL_ERR_CODE_REG_OFFSET, r->err_code);
      eg2_rram_reg_wr(RRAM_CTRL_OP_STATUS_REG_OFFSET, 0);
      eg2_rram_reg_wr(RRAM_CTRL_INTR_STATE_REG_OFFSET,
                      1u << RRAM_CTRL_INTR_STATE_OP_DONE_BIT);
      return true;
    }
  }
  return false;
}

enum { kPolls = 200000 };

static bool eg2_rram_write(uint32_t part, uint32_t byte_addr,
                           const uint32_t *data, uint32_t words,
                           eg2_rram_result_t *r) {
  r->words = 0;
  eg2_rram_start(kEg2RramOpWrite, part, byte_addr, words);
  for (uint32_t i = 0; i < words; ++i) {
    if (!eg2_rram_push(data[i], kPolls)) {
      break;
    }
    ++r->words;
  }
  return eg2_rram_wait_done(r, kPolls);
}

static bool eg2_rram_read(uint32_t part, uint32_t byte_addr, uint32_t *data,
                          uint32_t words, eg2_rram_result_t *r) {
  r->words = 0;
  eg2_rram_start(kEg2RramOpRead, part, byte_addr, words);
  for (uint32_t i = 0; i < words; ++i) {
    if (!eg2_rram_pop(&data[i], kPolls)) {
      break;
    }
    ++r->words;
  }
  return eg2_rram_wait_done(r, kPolls);
}

// Each transfer must complete without an error and move the requested
// number of bus words. Do not compare data from a partial transfer.
static bool completed(scenario_result_t *r, bool done,
                      const eg2_rram_result_t *op, uint32_t words) {
  if (!scenario_check(r, done, true, kScenarioTimeout))
    return false;
  scenario_equal(r, op->op_status, 1u << RRAM_CTRL_OP_STATUS_DONE_BIT);
  scenario_equal(r, op->err_code, 0);
  scenario_equal(r, op->words, words);
  return r->status == kScenarioOk;
}

static volatile uint32_t *host_page(uint32_t offset) {
#ifdef __CHERIOT__
  void *root;
  __asm__ volatile("cspecialr %0, mtdc" : "=C"(root));
  void *page = __builtin_cheri_address_set(root, kEg2RramHostBase + offset);
  return __builtin_cheri_bounds_set_exact(page, kEg2RramPageBytes);
#else
  return (volatile uint32_t *)(uintptr_t)(kEg2RramHostBase + offset);
#endif
}

// After a corrected read: the interrupt, the count and location of this
// correction kind, the other kind's unchanged; returns the new count.
static uint32_t correction(scenario_result_t *r, unsigned count_reg,
                           unsigned loc_reg, unsigned other_count,
                           unsigned other_loc, uint32_t prior,
                           uint32_t other_value, uint32_t other_location,
                           uint32_t irq, uint32_t offset) {
  uint32_t count = eg2_rram_reg(count_reg);
  uint32_t both = (1u << RRAM_CTRL_INTR_STATE_CORR1_ERR_BIT) |
                  (1u << RRAM_CTRL_INTR_STATE_CORR2_ERR_BIT);
  scenario_equal(r, eg2_rram_reg(RRAM_CTRL_INTR_STATE_REG_OFFSET) & both, irq);
  // At least one macro read. Instruction-fetch contention may evict a buffer
  // entry between host loads; each new macro read must be counted.
  scenario_equal(r, count > prior, true);
  scenario_equal(r, eg2_rram_reg(loc_reg), offset);
  scenario_equal(r, eg2_rram_reg(other_count), other_value);
  scenario_equal(r, eg2_rram_reg(other_loc), other_location);
  eg2_rram_reg_wr(RRAM_CTRL_INTR_STATE_REG_OFFSET, both);
  return count;
}

static void repair(const scenario_command_t *c, scenario_result_t *r,
                   uint32_t base, const uint32_t data[128]) {
  const uint32_t offset = base + kEg2RramWordBytes * c->arg[1];
  uint32_t actual[128];
  eg2_rram_result_t op = {0};
  unsigned count = c->arg[2] == 1 ? RRAM_CTRL_CORR1_ERR_CNT_REG_OFFSET
                                  : RRAM_CTRL_CORR2_ERR_CNT_REG_OFFSET;
  unsigned loc = c->arg[2] == 1 ? RRAM_CTRL_CORR1_ERR_LOC_REG_OFFSET
                                : RRAM_CTRL_CORR2_ERR_LOC_REG_OFFSET;
  unsigned other_count = c->arg[2] == 1 ? RRAM_CTRL_CORR2_ERR_CNT_REG_OFFSET
                                        : RRAM_CTRL_CORR1_ERR_CNT_REG_OFFSET;
  unsigned other_loc = c->arg[2] == 1 ? RRAM_CTRL_CORR2_ERR_LOC_REG_OFFSET
                                      : RRAM_CTRL_CORR1_ERR_LOC_REG_OFFSET;
  uint32_t saved_count = eg2_rram_reg(count),
           saved_other = eg2_rram_reg(other_count);
  uint32_t saved_other_loc = eg2_rram_reg(other_loc);
  uint32_t irq = 1u << (c->arg[2] == 1 ? RRAM_CTRL_INTR_STATE_CORR1_ERR_BIT
                                       : RRAM_CTRL_INTR_STATE_CORR2_ERR_BIT);
  uint32_t both = (1u << RRAM_CTRL_INTR_STATE_CORR1_ERR_BIT) |
                  (1u << RRAM_CTRL_INTR_STATE_CORR2_ERR_BIT);
  eg2_rram_reg_wr(count, 0);
  eg2_rram_reg_wr(RRAM_CTRL_INTR_STATE_REG_OFFSET, both);
  scenario_equal(r, eg2_rram_reg(count), 0);
  scenario_equal(r, eg2_rram_reg(RRAM_CTRL_INTR_STATE_REG_OFFSET) & both, 0);
  if (r->status != kScenarioOk)
    goto restore;

  if (!scenario_check(r, scenario_bench_sync(c, 1, offset, c->arg[2]), true,
                      kScenarioTimeout))
    goto restore_page;
  // Verify the whole page against known data before trusting Rewrite.
  bool done = eg2_rram_read(kEg2RramPartData, base, actual, 128, &op);
  if (!completed(r, done, &op, 128))
    goto restore_page;
  for (unsigned i = 0; i < 128; ++i)
    scenario_equal(r, actual[i], data[i]);
  correction(r, count, loc, other_count, other_loc, 0, saved_other,
             saved_other_loc, irq, offset);
  if (r->status != kScenarioOk)
    goto restore_page;

  op.words = 0;
  eg2_rram_start(kEg2RramOpRewrite, kEg2RramPartData, offset, 4);
  done = eg2_rram_wait_done(&op, kPolls);
  if (!completed(r, done, &op, 0))
    goto restore_page;
  uint32_t n = eg2_rram_reg(count);
  eg2_rram_reg_wr(RRAM_CTRL_INTR_STATE_REG_OFFSET, both);
  // Evict the repaired row from the four-entry buffer before checking it.
  volatile uint32_t *host = host_page(base);
  for (unsigned i = 0; i < 20; ++i) {
    unsigned word = c->arg[1] < 16 ? 108 + i : i;
    scenario_equal(r, host[word], data[word]);
  }
  done = eg2_rram_read(kEg2RramPartData, offset, actual, 4, &op);
  if (!completed(r, done, &op, 4))
    goto restore_page;
  for (unsigned i = 0; i < 4; ++i) {
    unsigned word = 4 * c->arg[1] + i;
    scenario_equal(r, actual[i], data[word]);
    scenario_equal(r, host[word], data[word]);
  }
  scenario_equal(r, eg2_rram_reg(count), n);
  scenario_equal(r, eg2_rram_reg(other_count), saved_other);
  scenario_equal(r, eg2_rram_reg(RRAM_CTRL_INTR_STATE_REG_OFFSET) & both, 0);
  if (r->status == kScenarioOk)
    goto restore;
restore_page:
  // On failure remove the fault using the original data, even if a
  // corrected read or a Rewrite could not be trusted.
  done = eg2_rram_write(kEg2RramPartData, base, data, 128, &op);
  scenario_check(r, done && op.err_code == 0 && op.words == 128, true,
                 kScenarioCleanupFailure);
restore:
  eg2_rram_reg_wr(RRAM_CTRL_INTR_STATE_REG_OFFSET, both);
  eg2_rram_reg_wr(count, saved_count);
  scenario_check(r, eg2_rram_reg(count), saved_count, kScenarioCleanupFailure);
  scenario_check(r, eg2_rram_reg(RRAM_CTRL_INTR_STATE_REG_OFFSET) & both, 0,
                 kScenarioCleanupFailure);
}

scenario_result_t scenario_rram(const scenario_command_t *c) {
  scenario_result_t r = {.digest = kScenarioHashStart};
  // Pages 3584..3587 are above the image and below the OTP pages.
  uint32_t page = kEg2RramScratchFirstPage + c->arg[0];
  if (c->id == kScenarioRramRepair)
    page += 4;  // Separate fault pages.
  uint32_t offset = page * kEg2RramPageBytes;
  uint32_t data[128], actual[128];
  eg2_rram_result_t op = {0};
  if (!scenario_check(&r, eg2_rram_wait_init(20000), true, kScenarioTimeout)) {
    return r;
  }
  uint32_t region = eg2_rram_free_region();
  if (!scenario_check(&r, region < kEg2RramRegions, true,
                      kScenarioBadArgument)) {
    return r;
  }
  uint32_t cfg = RRAM_CTRL_MP_REGION_CFG_0_REG_OFFSET + 4 * region;
  uint32_t pos = RRAM_CTRL_MP_REGION_0_REG_OFFSET + 4 * region;
  uint32_t saved_cfg = eg2_rram_reg(cfg);
  uint32_t saved_pos = eg2_rram_reg(pos);
  uint32_t attrs = kEg2RramAttrRd | kEg2RramAttrWr | kEg2RramAttrEcc;
  if (c->arg[7])
    attrs |= kEg2RramAttrScr;
  eg2_rram_region_set(region, page, 1, attrs);
  for (uint32_t i = 0; i < 128; ++i) {
    data[i] = c->arg[3] ^ (0x9e3779b9u * i);
  }
  bool done = eg2_rram_write(kEg2RramPartData, offset, data, 128, &op);
  if (!completed(&r, done, &op, 128))
    goto cleanup;
  if (c->id == kScenarioRramRepair) {
    repair(c, &r, offset, data);
    goto cleanup;
  }
  done = eg2_rram_read(kEg2RramPartData, offset, actual, 128, &op);
  if (!completed(&r, done, &op, 128))
    goto cleanup;
  for (uint32_t i = 0; i < 128; ++i)
    scenario_equal(&r, actual[i], data[i]);
  if (c->id == kScenarioRramPaths) {
    volatile uint32_t *host = host_page(offset);
    for (uint32_t i = 0; i < 128; ++i)
      scenario_equal(&r, host[i], data[i]);
  }
cleanup:
  eg2_rram_region_off(region);
  eg2_rram_reg_wr(pos, saved_pos);
  eg2_rram_reg_wr(cfg, saved_cfg);
  scenario_check(&r, eg2_rram_reg(pos), saved_pos, kScenarioCleanupFailure);
  scenario_check(&r, eg2_rram_reg(cfg), saved_cfg, kScenarioCleanupFailure);
  return r;
}
