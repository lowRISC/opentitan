// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/drivers/ast.h"

#include "hw/top_earlgrey/ip/ast/data/ast_trim.h"
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/otp.h"

#include "ast_regs.h"
#include "clkmgr_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"
#include "otp_ctrl_regs.h"
#include "sensor_ctrl_regs.h"

// Tops that split the AST into several bus windows name the register window
// TOP_EARLGREY_AST_CORE_BASE_ADDR; tops with a single window name it
// TOP_EARLGREY_AST_BASE_ADDR.
#ifndef TOP_EARLGREY_AST_CORE_BASE_ADDR
#define TOP_EARLGREY_AST_CORE_BASE_ADDR TOP_EARLGREY_AST_BASE_ADDR
#endif

#ifndef OT_PLATFORM_RV32
// Provide a definition for off-target unit tests.
const uint32_t kAstCheckPollCpuCycles = 10000;
#endif

enum {
  kBaseSensorCtrl = TOP_EARLGREY_SENSOR_CTRL_AON_BASE_ADDR,
  kBaseAst = TOP_EARLGREY_AST_CORE_BASE_ADDR,
  // REGA0 .. REGAn are the registers below REGAL, which is the last one.
  kAstRegaCount = AST_REGAL_REG_OFFSET / sizeof(uint32_t),
  kBaseClkmgr = TOP_EARLGREY_CLKMGR_AON_BASE_ADDR,
  kAstCfgWords = OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_SIZE / sizeof(uint32_t),
};

static_assert(AST_TRIM_MAX_OTP_WORD < kAstCfgWords,
              "The AST configuration map uses a word past "
              "CREATOR_SW_CFG_AST_CFG");

// Register maps that end with REGAL at 0x98 have no register after REGA37.
// Any other REGAL offset means the map has more registers, and the final
// write of the configuration map must then find its register.
#if !defined(AST_TRIM_FINAL_WRITE_REG_OFFSET) && AST_REGAL_REG_OFFSET != 0x98
#error "AST map extends past REGA37 but has no register for the final write"
#endif

rom_error_t ast_check(lifecycle_state_t lc_state) {
  // In some lifecycle states we want to continue the boot process even if the
  // AST is not initialized. Note that in these states OTP may not have been
  // configured.
  switch (launder32(lc_state)) {
    case kLcStateTest:
      HARDENED_CHECK_EQ(lc_state, kLcStateTest);
      return kErrorOk;
    case kLcStateRma:
      HARDENED_CHECK_EQ(lc_state, kLcStateRma);
      return kErrorOk;
    case kLcStateDev:
      HARDENED_CHECK_EQ(lc_state, kLcStateDev);
      break;
    case kLcStateProd:
      HARDENED_CHECK_EQ(lc_state, kLcStateProd);
      break;
    case kLcStateProdEnd:
      HARDENED_CHECK_EQ(lc_state, kLcStateProdEnd);
      break;
    default:
      HARDENED_TRAP();
  }

  // OTP can be configured to skip AST initialization. In this situation we do
  // not check that AST_INIT_DONE is set.
  uint32_t en = otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_INIT_EN_OFFSET);
  if (launder32(en) == kMultiBitBool4False) {
    HARDENED_CHECK_EQ(en, kMultiBitBool4False);
    return kErrorOk;
  }

#ifdef AST_TRIM_FINAL_WRITE_REG_OFFSET
  // The final write of `ast_trim_apply()` must have been committed. A
  // shadowed register reports no error if the second write is missing, so the
  // read-back is the only way to see that the value was not committed.
  uint32_t final_value =
      abs_mmio_read32(kBaseAst + AST_TRIM_FINAL_WRITE_REG_OFFSET) &
      AST_TRIM_FINAL_WRITE_MASK;
  if (launder32(final_value) != AST_TRIM_FINAL_WRITE_VALUE) {
    return kErrorAstFinalWriteNotCommitted;
  }
  HARDENED_CHECK_EQ(final_value, AST_TRIM_FINAL_WRITE_VALUE);
#endif

  // AST initialization may take up to 100us. It is most likely already complete
  // at this point but for resilience poll for up to 100us.
  uint32_t mcycle;
  rom_error_t res = kErrorAstInitNotDone;
  CSR_WRITE(CSR_REG_MCYCLE, 0);
  do {
    CSR_READ(CSR_REG_MCYCLE, &mcycle);
    hardened_bool_t init_done = ast_init_done();
    if (init_done != kHardenedBoolFalse) {
      static_assert(kErrorOk == (rom_error_t)kHardenedBoolTrue,
                    "kErrorOk must be equal to kHardenedBoolTrue");
      res = (rom_error_t)init_done;
      break;
    }
  } while (mcycle < kAstCheckPollCpuCycles);

  return res;
}

/**
 * One OTP bit-field -> one AST register bit-field.
 *
 * All members are bytes, so the table packs to 6 bytes per entry with no
 * padding and no misaligned access.
 */
typedef struct ast_trim_field {
  /** Word index inside CREATOR_SW_CFG_AST_CFG. */
  uint8_t otp_word;
  /** AST REGAn index, register offset = n * 4. */
  uint8_t reg_idx;
  /** Field LSB in the OTP word. */
  uint8_t src_lsb;
  /** Field LSB in the AST register. */
  uint8_t dst_lsb;
  /** Field width in bits, 1..32. */
  uint8_t width;
  /** Bit index into the group valid word. */
  uint8_t group;
} ast_trim_field_t;

/*
 * The AST configuration map of this top, generated from
 * hw/top_earlgrey/ip/ast/data/ast_trim.hjson. The fields are written phase by
 * phase, each phase followed by its settling wait. Within a phase, the fields
 * of one register are adjacent, so each register is read-modify-written once
 * per phase. The early fields are written by rom_start.S before entropy_src
 * is enabled, and only checked here.
 */
static const ast_trim_field_t kAstTrimFields[] = {AST_TRIM_FIELDS};
static const ast_trim_field_t kAstTrimEarlyFields[] = {AST_TRIM_EARLY_FIELDS};
static const uint8_t kAstTrimPhaseEnds[] = AST_TRIM_PHASE_ENDS;
static const uint32_t kAstTrimPhaseSettleCycles[] =
    AST_TRIM_PHASE_SETTLE_CYCLES;

static_assert(ARRAYSIZE(kAstTrimFields) == AST_TRIM_FIELD_COUNT,
              "Unexpected number of AST configuration fields");
static_assert(ARRAYSIZE(kAstTrimEarlyFields) == AST_TRIM_EARLY_FIELD_COUNT,
              "Unexpected number of early AST configuration fields");
static_assert(ARRAYSIZE(kAstTrimPhaseEnds) == AST_TRIM_PHASE_COUNT &&
                  ARRAYSIZE(kAstTrimPhaseSettleCycles) == AST_TRIM_PHASE_COUNT,
              "Unexpected number of AST configuration phases");
static_assert(AST_TRIM_JITTER_AFTER_PHASE < AST_TRIM_PHASE_COUNT,
              "The jittery clock must be enabled after one of the phases");

/*
 * `sec_mmio` writes in `ast_trim_apply()`: one per register in each phase,
 * plus the final write.
 */
#ifdef AST_TRIM_FINAL_WRITE_REG_OFFSET
SEC_MMIO_ASSERT_WRITE_INCREMENT(kAstSecMmioTrimApply,
                                AST_TRIM_SEC_MMIO_WRITES + 1);
#else
SEC_MMIO_ASSERT_WRITE_INCREMENT(kAstSecMmioTrimApply, AST_TRIM_SEC_MMIO_WRITES);
#endif

/**
 * Applies one phase of trim fields: merges every valid-group field that
 * targets the same register and writes that register once.
 *
 * Every register is written through `sec_mmio`, which reads the value back
 * and keeps it for `sec_mmio_check_values()`. A register whose fields are all
 * gated off gets its current value written back, so the number of writes
 * does not depend on OTP. This needs every register in the map to read back
 * what was written and to have no hardware-written field.
 *
 * @param fields Fields of this phase.
 * @param count Number of entries in `fields`.
 * @param otp CREATOR_SW_CFG_AST_CFG words.
 * @param valid_mask Group valid word.
 * @param[in,out] written Bit n of word n / 32 is set for each REGAn written.
 */
static void ast_trim_fields_apply(const ast_trim_field_t *fields, size_t count,
                                  const uint32_t *otp, uint32_t valid_mask,
                                  uint32_t written[2]) {
  size_t i = 0;
  while (i < count) {
    uint8_t reg_idx = fields[i].reg_idx;
    uint32_t addr = kBaseAst + ((uint32_t)reg_idx << 2);
    uint32_t reg = abs_mmio_read32(addr);
    for (; i < count && fields[i].reg_idx == reg_idx; ++i) {
      const ast_trim_field_t *f = &fields[i];
      if (!bitfield_bit32_read(valid_mask, f->group)) {
        continue;
      }
      uint32_t mask = UINT32_MAX >> (32 - f->width);
      reg &= ~(mask << f->dst_lsb);
      reg |= ((otp[f->otp_word] >> f->src_lsb) & mask) << f->dst_lsb;
    }
    sec_mmio_write32(addr, reg);
    written[reg_idx >> 5] |= 1u << (reg_idx & 31);
  }
}

/**
 * Compares every valid-group field in the AST registers with OTP.
 *
 * @param fields Fields to compare.
 * @param count Number of entries in `fields`.
 * @param otp CREATOR_SW_CFG_AST_CFG words.
 * @param valid_mask Group valid word.
 * @return The bitwise OR of the differences: zero if every field matches.
 */
static uint32_t ast_trim_fields_diff(const ast_trim_field_t *fields,
                                     size_t count, const uint32_t *otp,
                                     uint32_t valid_mask) {
  uint32_t diff = 0;
  uint32_t i = 0;
  for (; launder32(i) < count; ++i) {
    const ast_trim_field_t *f = &fields[i];
    if (!bitfield_bit32_read(valid_mask, f->group)) {
      continue;
    }
    uint32_t mask = UINT32_MAX >> (32 - f->width);
    uint32_t reg = abs_mmio_read32(kBaseAst + ((uint32_t)f->reg_idx << 2));
    diff |= ((reg >> f->dst_lsb) ^ (otp[f->otp_word] >> f->src_lsb)) & mask;
  }
  HARDENED_CHECK_EQ(i, count);
  return diff;
}

/** Busy-waits for at least `cpu_cycles` CPU cycles. */
static void ast_trim_settle(uint32_t cpu_cycles) {
  uint32_t mcycle;
  CSR_WRITE(CSR_REG_MCYCLE, 0);
  do {
    CSR_READ(CSR_REG_MCYCLE, &mcycle);
  } while (mcycle < cpu_cycles);
}

/**
 * Enables the jittery clock if not strictly disabled in OTP, and then locks
 * the setting so that later firmware cannot turn it off.
 *
 * Use hardcoded kMultiBitBool4True as the enable word to reduce all other
 * possible OTP values to true.
 */
static void ast_jitter_enable(void) {
  if (otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_JITTER_EN_OFFSET) !=
      kMultiBitBool4False) {
    abs_mmio_write32(kBaseClkmgr + CLKMGR_JITTER_ENABLE_REG_OFFSET,
                     kMultiBitBool4True);
#ifdef CLKMGR_JITTER_REGWEN_REG_OFFSET
    abs_mmio_write32(kBaseClkmgr + CLKMGR_JITTER_REGWEN_REG_OFFSET, 0);
#endif
  }
}

enum {
  /**
   * Generic AST patch table in CREATOR_SW_CFG_RESERVED, words 0~6: REG_IDX,
   * DST_LSB and WIDTH (one byte per entry, entry i in byte i), then VALUE0~3.
   */
  kAstPatchEntries = 4,
  kAstPatchWords = 3 + kAstPatchEntries,
  kAstPatchRegIdxWord = 0,
  kAstPatchDstLsbWord = 1,
  kAstPatchWidthWord = 2,
  kAstPatchValueWord = 3,
};

static_assert(OTP_CTRL_PARAM_CREATOR_SW_CFG_RESERVED_SIZE >=
                  kAstPatchWords * sizeof(uint32_t),
              "CREATOR_SW_CFG_RESERVED must hold the generic AST patch table");
static_assert(AST_TRIM_PATCH_FIRST_GROUP + kAstPatchEntries <= 32,
              "The patch entry groups must fit in the group valid word");

rom_error_t ast_trim_apply(void) {
  // Read the whole CREATOR_SW_CFG_AST_CFG item once; kAstCfgWords tracks
  // whatever size is defined in the OTP map.
  uint32_t otp[kAstCfgWords];
  otp_read(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET, otp, kAstCfgWords);
  uint32_t valid_mask = otp[AST_TRIM_GROUP_VALID_WORD];

  // REGAn registered with sec_mmio by the phases, see
  // `ast_trim_fields_apply()`.
  uint32_t trim_regs[2] = {0, 0};

  uint32_t begin = 0;
  uint32_t phase = 0;
  for (; launder32(phase) < AST_TRIM_PHASE_COUNT; ++phase) {
    uint32_t end = kAstTrimPhaseEnds[phase];
    ast_trim_fields_apply(&kAstTrimFields[begin], end - begin, otp, valid_mask,
                          trim_regs);
    if (kAstTrimPhaseSettleCycles[phase] != 0) {
      ast_trim_settle(kAstTrimPhaseSettleCycles[phase]);
    }
    if (phase == AST_TRIM_JITTER_AFTER_PHASE) {
      ast_jitter_enable();
    }
    begin = end;
  }
  HARDENED_CHECK_EQ(phase, AST_TRIM_PHASE_COUNT);
  HARDENED_CHECK_EQ(begin, AST_TRIM_FIELD_COUNT);

  // Read the configuration from OTP again and compare every field that was
  // applied, including the early fields written by rom_start.S, with the AST
  // registers. This catches a write that was skipped and a value that was
  // computed wrongly: sec_mmio only checks that a register still holds the
  // value that was written. It runs before the generic patch entries, which
  // may change these fields and are checked one by one below.
  otp_read(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET, otp, kAstCfgWords);
  valid_mask = otp[AST_TRIM_GROUP_VALID_WORD];
  uint32_t diff =
      ast_trim_fields_diff(kAstTrimEarlyFields, ARRAYSIZE(kAstTrimEarlyFields),
                           otp, valid_mask) |
      ast_trim_fields_diff(kAstTrimFields, ARRAYSIZE(kAstTrimFields), otp,
                           valid_mask);
  if (launder32(diff) != 0) {
    return kErrorAstTrimMismatch;
  }
  HARDENED_CHECK_EQ(diff, 0);

  // Generic AST register patch, CREATOR_SW_CFG_RESERVED words 0~6: up to 4
  // independent (reg_idx, dst_lsb, width, value) entries, each a
  // read-modify-write into any AST REGAn. Entry i is enabled by group
  // AST_TRIM_PATCH_FIRST_GROUP + i of the group valid word. The table is kept
  // out of CREATOR_SW_CFG_AST_CFG so that item keeps its size: it is written
  // from the OTP image (one value per SKU, not per chip) and, unlike AST_CFG,
  // it is part of the CREATOR_SW_CFG measurement. Applied after all phases so
  // that a patch can override a field of the map if needed. A patch is
  // written without the phase order and settling waits above, so it must not
  // be used for fields of a phase that is followed by a wait.
  //
  // Registers with write side effects (AST_TRIM_PATCH_DENY_LO/HI) are never
  // patched: the entry is skipped and the register is neither read nor
  // written.
  uint32_t patch[kAstPatchWords];
  otp_read(OTP_CTRL_PARAM_CREATOR_SW_CFG_RESERVED_OFFSET, patch,
           kAstPatchWords);
  for (unsigned entry = 0; entry < kAstPatchEntries; ++entry) {
    if (!bitfield_bit32_read(valid_mask, AST_TRIM_PATCH_FIRST_GROUP + entry)) {
      continue;
    }
    uint8_t reg_idx = (uint8_t)(patch[kAstPatchRegIdxWord] >> (8 * entry));
    uint8_t dst_lsb = (uint8_t)(patch[kAstPatchDstLsbWord] >> (8 * entry));
    uint8_t width = (uint8_t)(patch[kAstPatchWidthWord] >> (8 * entry));
    uint32_t value = patch[kAstPatchValueWord + entry];
    // reg_idx must name a REGAn: REGAL would set AST_INIT_DONE early, and an
    // offset past it is not decoded and raises a bus error.
    if (reg_idx >= kAstRegaCount || width < 1 || width > 32 ||
        dst_lsb > 32 - width) {
      continue;
    }
    uint32_t deny =
        reg_idx < 32 ? AST_TRIM_PATCH_DENY_LO : AST_TRIM_PATCH_DENY_HI;
    if (bitfield_bit32_read(deny, reg_idx & 31)) {
      continue;
    }
    uint32_t addr = kBaseAst + ((uint32_t)reg_idx << 2);
    uint32_t mask = UINT32_MAX >> (32 - width);
    uint32_t reg = abs_mmio_read32(addr);
    reg &= ~(mask << dst_lsb);
    reg |= (value & mask) << dst_lsb;
    abs_mmio_write32(addr, reg);
    // A patch of a register written by the phases changes a value that
    // sec_mmio already holds: check the new value and update sec_mmio with
    // it, so that `sec_mmio_check_values()` compares against the patched
    // value. A patch of any other register is not registered, because the
    // register may have hardware-written fields. No write is counted, so the
    // sec_mmio write count does not depend on OTP.
    if (bitfield_bit32_read(trim_regs[reg_idx >> 5], reg_idx & 31)) {
      uint32_t readback = sec_mmio_read32(addr);
      HARDENED_CHECK_EQ(readback, reg);
    }
  }

  // Writing REGAL sets AST_INIT_DONE; per the AST's regal_we logic this is
  // triggered by the write itself (reg2hw.regal.qe), not by the written
  // value, so no OTP word needs to be reserved to source it.
  abs_mmio_write32(kBaseAst + AST_REGAL_REG_OFFSET, 0);
  ast_trim_settle(AST_TRIM_FINAL_SETTLE_CYCLES);

#ifdef AST_TRIM_FINAL_WRITE_REG_OFFSET
  // The final write comes after every other write and wait above, as the
  // configuration map requires. The register is shadowed: it commits only
  // after two consecutive writes of the same value, and a read resets the
  // write phase. The first read puts the register in a known phase;
  // `sec_mmio_write32_shadowed()` then writes twice with no access in between,
  // reads the committed value back and keeps it for `sec_mmio_check_values()`.
  // Register bits outside AST_TRIM_FINAL_WRITE_MASK must read as 0.
  // `ast_check()` also reads the value back. Done on every boot: a deep sleep
  // resets the AST registers.
  OT_DISCARD(abs_mmio_read32(kBaseAst + AST_TRIM_FINAL_WRITE_REG_OFFSET));
  sec_mmio_write32_shadowed(kBaseAst + AST_TRIM_FINAL_WRITE_REG_OFFSET,
                            AST_TRIM_FINAL_WRITE_VALUE);
#endif
  return kErrorOk;
}

OT_WARN_UNUSED_RESULT
static bool done_bit_get(void) {
  uint32_t reg =
      abs_mmio_read32(kBaseSensorCtrl + SENSOR_CTRL_STATUS_REG_OFFSET);
  return bitfield_bit32_read(reg, SENSOR_CTRL_STATUS_AST_INIT_DONE_BIT);
}

hardened_bool_t ast_init_done(void) {
  static_assert(kHardenedBoolTrue == 0x739,
                "This function expects kHardenedBoolTrue to be 0x739");

  // The code below reads the AST_INIT_DONE bit twice and modifies `res` with
  // the result of each attempt. `res` should be `kHardenedBoolTrue` if all
  // attempts return true.
  hardened_bool_t res = 0x631;
  res |= (hardened_bool_t)done_bit_get() << 3;
  res |= (hardened_bool_t)done_bit_get() << 8;

  if (res != kHardenedBoolTrue) {
    return kHardenedBoolFalse;
  }
  return res;
}
