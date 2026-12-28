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
#include "sw/device/silicon_creator/lib/drivers/rnd.h"

#include "ast_regs.h"
#include "entropy_src_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"
#include "otp_ctrl_regs.h"
#include "sensor_ctrl_regs.h"

// Tops that split the AST into several bus windows name the register window
// TOP_EARLGREY_AST_CORE_BASE_ADDR; tops with a single window name it
// TOP_EARLGREY_AST_BASE_ADDR.
#ifndef TOP_EARLGREY_AST_CORE_BASE_ADDR
#define TOP_EARLGREY_AST_CORE_BASE_ADDR TOP_EARLGREY_AST_BASE_ADDR
#endif

// ast_trim.h decides from the top header whether the register sequences are
// built. Check that it saw the same top header as this file.
#if defined(TOP_EARLGREY_AST_RT_DS_BASE_ADDR) != defined(AST_SEQ_ENABLED)
#error "The register sequences do not match the AST bus windows of the top"
#endif

#ifndef OT_PLATFORM_RV32
// Provide a definition for off-target unit tests.
const uint32_t kAstCheckPollCpuCycles = 10000;
#endif

enum {
  kBaseSensorCtrl = TOP_EARLGREY_SENSOR_CTRL_AON_BASE_ADDR,
  kBaseAst = TOP_EARLGREY_AST_CORE_BASE_ADDR,
  kBaseEntropySrc = TOP_EARLGREY_ENTROPY_SRC_BASE_ADDR,
  // REGA0 .. REGAn are the registers below REGAL, which is the last one.
  kAstRegaCount = AST_REGAL_REG_OFFSET / sizeof(uint32_t),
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

// `ast_seq_step()` tells the op kinds apart by their order, and finds the
// read mask with `AST_SEQ_OP_MASKED`.
static_assert(AST_SEQ_OP_REPEAT <= AST_SEQ_OP_MASK &&
                  (AST_SEQ_OP_MASKED & AST_SEQ_OP_MASK) == 0 &&
                  AST_SEQ_OP_MASKED < (1 << AST_SEQ_WINDOW_SHIFT),
              "Unexpected encoding of the AST sequence op field");
static_assert(AST_SEQ_OP_BRIDGE_WRITE_RANDOM < AST_SEQ_OP_BRIDGE_WRITE &&
                  AST_SEQ_OP_BRIDGE_WRITE < AST_SEQ_OP_BRIDGE_READ &&
                  AST_SEQ_OP_BRIDGE_READ < AST_SEQ_OP_CSR_READ &&
                  AST_SEQ_OP_CSR_READ < AST_SEQ_OP_CSR_WRITE &&
                  AST_SEQ_OP_CSR_WRITE < AST_SEQ_OP_CSR_WRITE_SHADOWED,
              "Unexpected order of the AST sequence op kinds");

#ifdef AST_SEQ_ENABLED
/*
 * Register sequences of this top, generated from the configuration map, and
 * the base addresses of their bus windows. See `ast_seq_run()`.
 */
static const uint32_t kAstSeqWindowBases[] = AST_SEQ_WINDOW_BASES;
static_assert(ARRAYSIZE(kAstSeqWindowBases) == AST_SEQ_WINDOW_COUNT,
              "Unexpected number of AST sequence windows");
#if AST_SEQ_APPLY_COUNT > 0
static const ast_seq_op_t kAstSeqApplyOps[] = {AST_SEQ_APPLY_OPS};
static_assert(ARRAYSIZE(kAstSeqApplyOps) == AST_SEQ_APPLY_COUNT,
              "Unexpected number of AST apply sequence ops");
#endif
#if AST_SEQ_CHECK_COUNT > 0
static const ast_seq_op_t kAstSeqCheckOps[] = {AST_SEQ_CHECK_OPS};
static_assert(ARRAYSIZE(kAstSeqCheckOps) == AST_SEQ_CHECK_COUNT,
              "Unexpected number of AST check sequence ops");
#endif
#endif  // AST_SEQ_ENABLED

#ifdef AST_TRIM_THERMAL_EN_REG
static_assert(AST_TRIM_THERMAL_EN_REG < kAstRegaCount,
              "The thermal sensor enable must be in a REGAn register");
#endif

/**
 * Reads a 4-bit setting, such as a multi-bit boolean, from the SKU word of
 * CREATOR_SW_CFG_RESERVED.
 *
 * @param shift Bit position of the setting in the SKU word.
 */
static uint32_t ast_sku_read(uint32_t shift) {
  return (otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_RESERVED_OFFSET +
                     AST_TRIM_SKU_WORD * sizeof(uint32_t)) >>
          shift) &
         0xf;
}

/**
 * Checks the enable field of the register sequences before they are skipped.
 *
 * kMultiBitBool4False skips them. 0 (not programmed) also skips them, so that
 * an OTP image without values for their blocks boots, but only if no group in
 * `AST_SEQ_EXPLICIT_GROUPS` is valid: a chip that holds values for the blocks
 * must not leave them off only because the SKU word was not programmed. Any
 * other value is an error.
 *
 * Skipping the sequences also skips their checks and the switch of the blocks
 * to hardware control. So the field is read again before they are skipped,
 * so that one fault on the OTP read or on a decision does not skip them: both
 * reads must agree, and neither may be kMultiBitBool4True.
 *
 * @param enable Value of the enable field, not kMultiBitBool4True.
 * @return `kErrorOk` if the sequences may be skipped, else `kErrorAstSeqOtp`.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t ast_seq_skip_check(uint32_t enable) {
  if (enable != kMultiBitBool4False) {
    if (enable != 0) {
      return kErrorAstSeqOtp;
    }
    uint32_t programmed =
        otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET +
                   AST_TRIM_GROUP_VALID_WORD * sizeof(uint32_t)) &
        AST_SEQ_EXPLICIT_GROUPS;
    if (launder32(programmed) != 0) {
      return kErrorAstSeqOtp;
    }
    HARDENED_CHECK_EQ(programmed, 0);
  }
  uint32_t again = ast_sku_read(AST_SEQ_ENABLE_SHIFT);
  HARDENED_CHECK_EQ(again, enable);
  HARDENED_CHECK_NE(again, kMultiBitBool4True);
  return kErrorOk;
}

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

  uint32_t en = otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_INIT_EN_OFFSET);

  // rom_start.S sets entropy_src CONF.RNG_FIPS, the `rng_fips` input of the
  // noise source, from OTP without a check: kMultiBitBool4True only if
  // AST_INIT_EN and the RNG_FIPS field of the SKU word are both
  // kMultiBitBool4True, else kMultiBitBool4False. Read it back, so that a
  // fault on that path does not leave the noise source in the other mode. The
  // field is checked whether or not AST initialization is enabled.
  uint32_t rng_fips = kMultiBitBool4False;
  if (launder32(en) == kMultiBitBool4True &&
      launder32(ast_sku_read(AST_TRIM_RNG_FIPS_SHIFT)) == kMultiBitBool4True) {
    rng_fips = kMultiBitBool4True;
  }
  uint32_t conf_rng_fips = bitfield_field32_read(
      abs_mmio_read32(kBaseEntropySrc + ENTROPY_SRC_CONF_REG_OFFSET),
      ENTROPY_SRC_CONF_RNG_FIPS_FIELD);
  if (launder32(conf_rng_fips) != rng_fips) {
    return kErrorAstTrimMismatch;
  }
  HARDENED_CHECK_EQ(conf_rng_fips, rng_fips);

  // OTP can be configured to skip AST initialization. In this situation we do
  // not check that AST_INIT_DONE is set.
  if (launder32(en) == kMultiBitBool4False) {
    HARDENED_CHECK_EQ(en, kMultiBitBool4False);
    return kErrorOk;
  }

#ifdef AST_TRIM_FINAL_WRITE_REG_OFFSET
  // The final write of `ast_trim_apply()` must have been committed. A
  // shadowed register reports no error if the second write is missing, so the
  // read-back is the only way to see that the value was not committed. Only
  // the bits that the write sets are compared: the register is set-only, and
  // the reset value of its other bits depends on the AST.
  static_assert((AST_TRIM_FINAL_WRITE_RESVAL & AST_TRIM_FINAL_WRITE_MASK) !=
                    AST_TRIM_FINAL_WRITE_VALUE,
                "The final write must change the register");
#ifdef AST_SEQ_ENABLED
  // With the bus windows, the final write is only done if the sequences are
  // enabled; otherwise the register must not hold the value. A fault on
  // either decision gives the other result.
  bool final_write =
      launder32(ast_sku_read(AST_SEQ_ENABLE_SHIFT)) == kMultiBitBool4True;
#else
  bool final_write = true;
#endif
  uint32_t final_value =
      abs_mmio_read32(kBaseAst + AST_TRIM_FINAL_WRITE_REG_OFFSET) &
      AST_TRIM_FINAL_WRITE_MASK;
  if (final_write) {
    if (launder32(final_value) != AST_TRIM_FINAL_WRITE_VALUE) {
      return kErrorAstFinalWriteNotCommitted;
    }
    HARDENED_CHECK_EQ(final_value, AST_TRIM_FINAL_WRITE_VALUE);
  } else {
    if (launder32(final_value) == AST_TRIM_FINAL_WRITE_VALUE) {
      return kErrorAstFinalWriteNotCommitted;
    }
    HARDENED_CHECK_NE(final_value, AST_TRIM_FINAL_WRITE_VALUE);
  }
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

#if defined(AST_SEQ_ENABLED) && AST_SEQ_CHECK_COUNT > 0
  // The check sequence needs an initialized AST.
  HARDENED_RETURN_IF_ERROR(res);
  HARDENED_RETURN_IF_ERROR(
      ast_seq_run(kAstSeqCheckOps, AST_SEQ_CHECK_COUNT, kAstSeqWindowBases));
#elif !defined(AST_SEQ_ENABLED)
  // This top has no bus windows for the blocks of the register sequences, so
  // the sequences cannot run. An OTP image that enables them was made for a
  // top that has them, and booting with the blocks left off would hide this:
  // it is an error, like an invalid enable field. The other values are
  // checked as if the sequences were skipped.
  HARDENED_RETURN_IF_ERROR(res);
  uint32_t enable = ast_sku_read(AST_SEQ_ENABLE_SHIFT);
  if (launder32(enable) == kMultiBitBool4True) {
    return kErrorAstSeqOtp;
  }
  HARDENED_CHECK_NE(enable, kMultiBitBool4True);
  HARDENED_RETURN_IF_ERROR(ast_seq_skip_check(enable));
#endif

  return res;
}

/*
 * The AST configuration map of this top, generated from
 * hw/top_earlgrey/ip/ast/data/ast_trim.hjson; see ast_trim.h for the packing
 * of the entries. rom_start.S applies the fields phase by phase, each phase
 * with a valid field followed by its settling wait, before entropy_src is
 * enabled.
 * `ast_trim_apply()` only compares them with OTP.
 *
 * The tables are placed in the .crt output section (rom.ld, test_rom.ld) so
 * that rom_start.S can read them in the ROM region that the ePMP allows at
 * reset.
 */
OT_SECTION(".crt.ast_trim")
const uint32_t kAstTrimFields[] = {AST_TRIM_FIELDS};
OT_SECTION(".crt.ast_trim")
const uint32_t kAstTrimPhases[] = {AST_TRIM_PHASES};

static_assert(ARRAYSIZE(kAstTrimFields) == AST_TRIM_FIELD_COUNT,
              "Unexpected number of AST configuration fields");
static_assert(ARRAYSIZE(kAstTrimPhases) == AST_TRIM_PHASE_COUNT,
              "Unexpected number of AST configuration phases");

/** REGAn written by rom_start.S: bit n of word n / 32. */
static const uint32_t kAstTrimRegs[2] = {AST_TRIM_REGS_LO, AST_TRIM_REGS_HI};

/**
 * Compares every valid-group field in the AST registers with OTP.
 *
 * @param otp CREATOR_SW_CFG_AST_CFG words.
 * @param valid_mask Group valid word.
 * @return The bitwise OR of the differences: zero if every field matches.
 */
static uint32_t ast_trim_fields_diff(const uint32_t *otp, uint32_t valid_mask) {
  uint32_t diff = 0;
  uint32_t i = 0;
  for (; launder32(i) < AST_TRIM_FIELD_COUNT; ++i) {
    uint32_t e = kAstTrimFields[i];
    if (!bitfield_bit32_read(valid_mask, e >> AST_TRIM_FIELD_GROUP_SHIFT)) {
      continue;
    }
    uint32_t reg_idx = e & AST_TRIM_FIELD_REG_MASK;
    uint32_t otp_word =
        (e >> AST_TRIM_FIELD_OTP_WORD_SHIFT) & AST_TRIM_FIELD_OTP_WORD_MASK;
    uint32_t src_lsb =
        (e >> AST_TRIM_FIELD_SRC_LSB_SHIFT) & AST_TRIM_FIELD_BITS_MASK;
    uint32_t dst_lsb =
        (e >> AST_TRIM_FIELD_DST_LSB_SHIFT) & AST_TRIM_FIELD_BITS_MASK;
    uint32_t mask =
        UINT32_MAX >>
        (31 - ((e >> AST_TRIM_FIELD_WIDTH_SHIFT) & AST_TRIM_FIELD_BITS_MASK));
    uint32_t reg = abs_mmio_read32(kBaseAst + (reg_idx << 2));
    diff |= ((reg >> dst_lsb) ^ (otp[otp_word] >> src_lsb)) & mask;
  }
  HARDENED_CHECK_EQ(i, AST_TRIM_FIELD_COUNT);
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
static_assert(AST_TRIM_SKU_WORD >= kAstPatchWords &&
                  (AST_TRIM_SKU_WORD + 1) * sizeof(uint32_t) <=
                      OTP_CTRL_PARAM_CREATOR_SW_CFG_RESERVED_SIZE,
              "The SKU word must follow the patch table in "
              "CREATOR_SW_CFG_RESERVED");

rom_error_t ast_trim_apply(void) {
  // Read the whole CREATOR_SW_CFG_AST_CFG item once; kAstCfgWords tracks
  // whatever size is defined in the OTP map.
  uint32_t otp[kAstCfgWords];
  otp_read(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET, otp, kAstCfgWords);
  uint32_t valid_mask = otp[AST_TRIM_GROUP_VALID_WORD];

  // Compare every field that rom_start.S applied with OTP. This catches a
  // write that was skipped or glitched and a value that was computed wrongly.
  // It runs before the generic patch entries, which may change these fields
  // and are checked one by one below.
  uint32_t diff = ast_trim_fields_diff(otp, valid_mask);
  if (launder32(diff) != 0) {
    return kErrorAstTrimMismatch;
  }
  HARDENED_CHECK_EQ(diff, 0);

  // Register every REGAn written by rom_start.S with sec_mmio, so that
  // `sec_mmio_check_values()` checks them later in the ROM and in ROM_EXT.
  // `sec_mmio_read32()` counts no write, so the sec_mmio write count does not
  // depend on OTP. This needs every register in the map to keep the value
  // that was written and to have no hardware-written field.
  uint32_t idx = 0;
  for (; launder32(idx) < 2 * 32; ++idx) {
    if (bitfield_bit32_read(kAstTrimRegs[idx >> 5], idx & 31)) {
      OT_DISCARD(sec_mmio_read32(kBaseAst + (idx << 2)));
    }
  }
  HARDENED_CHECK_EQ(idx, 2 * 32);

  // Generic AST register patch, CREATOR_SW_CFG_RESERVED words 0~6: up to 4
  // independent (reg_idx, dst_lsb, width, value) entries, each a
  // read-modify-write into any AST REGAn. An entry is enabled if its width
  // is not 0, so the whole table, including which entries are used, comes
  // from the OTP image (one value per SKU, not per chip) and, unlike AST_CFG,
  // is part of the CREATOR_SW_CFG measurement. The table is kept out of
  // CREATOR_SW_CFG_AST_CFG so that item keeps its size. Applied after the
  // fields of the map so that a patch can override one of them if needed.
  //
  // The patch entries are applied after entropy_src is enabled, without the
  // phase order and settling waits of rom_start.S. They must only change
  // settings that do not affect the entropy source and need no settling
  // wait.
  //
  // Registers with write side effects (AST_TRIM_PATCH_DENY_LO/HI) are never
  // patched.
  //
  // A width of 0 disables an entry. An enabled entry that cannot be applied,
  // because it names a register that is not a REGAn or is denied, or a field
  // that does not fit in 32 bits, is a configuration error like a field
  // mismatch: it is returned before the register is read or written, and
  // before REGAL is written, so `ast_check()` decides by life cycle state
  // whether the boot stops. An OTP image that sets such an entry is wrong, and
  // skipping the entry would hide this.
  uint32_t patch[kAstPatchWords];
  otp_read(OTP_CTRL_PARAM_CREATOR_SW_CFG_RESERVED_OFFSET, patch,
           kAstPatchWords);
  uint32_t entry = 0;
  for (; launder32(entry) < kAstPatchEntries; ++entry) {
    uint8_t reg_idx = (uint8_t)(patch[kAstPatchRegIdxWord] >> (8 * entry));
    uint8_t dst_lsb = (uint8_t)(patch[kAstPatchDstLsbWord] >> (8 * entry));
    uint8_t width = (uint8_t)(patch[kAstPatchWidthWord] >> (8 * entry));
    uint32_t value = patch[kAstPatchValueWord + entry];
    if (width == 0) {
      continue;
    }
    // reg_idx must name a REGAn: REGAL would set AST_INIT_DONE early, and an
    // offset past it is not decoded and raises a bus error.
    if (reg_idx >= kAstRegaCount || width > 32 || dst_lsb > 32 - width) {
      return kErrorAstTrimMismatch;
    }
    uint32_t deny =
        reg_idx < 32 ? AST_TRIM_PATCH_DENY_LO : AST_TRIM_PATCH_DENY_HI;
    if (bitfield_bit32_read(deny, reg_idx & 31)) {
      return kErrorAstTrimMismatch;
    }
    uint32_t addr = kBaseAst + ((uint32_t)reg_idx << 2);
    uint32_t mask = UINT32_MAX >> (32 - width);
    uint32_t reg = abs_mmio_read32(addr);
    reg &= ~(mask << dst_lsb);
    reg |= (value & mask) << dst_lsb;
    abs_mmio_write32(addr, reg);
    // Every entry is read back, and the bits that it sets are compared. A
    // patch of a register written by rom_start.S changes a value that
    // sec_mmio already holds: the read-back updates sec_mmio with the new
    // value, so that `sec_mmio_check_values()` later compares the whole
    // register against the patched value. A patch of any other register is
    // not registered, because the register may have hardware-written fields.
    // No write is counted, so the sec_mmio write count does not depend on OTP.
    //
    // A field that does not read back, for example because the entry sets
    // bits that the register does not implement, is a configuration error
    // like a field mismatch: it is returned before REGAL is written, so
    // `ast_check()` decides by life cycle state whether the boot stops.
    uint32_t readback =
        bitfield_bit32_read(kAstTrimRegs[reg_idx >> 5], reg_idx & 31)
            ? sec_mmio_read32(addr)
            : abs_mmio_read32(addr);
    uint32_t diff = ((readback ^ reg) >> dst_lsb) & mask;
    if (launder32(diff) != 0) {
      return kErrorAstTrimMismatch;
    }
    HARDENED_CHECK_EQ(diff, 0);
  }
  HARDENED_CHECK_EQ(entry, kAstPatchEntries);

#ifdef AST_TRIM_THERMAL_EN_REG
  // Thermal sensor: it only measures once its enable bit is set, and every
  // reset clears the bit, also on wake-up from deep sleep. The ROM sets it on
  // every boot if the SKU word enables it, so that the sensor does not depend
  // on later firmware. The bit is set-only: firmware cannot clear it until
  // the next reset. It is set before REGAL, so that the final settling wait
  // of the map follows. The register is read back but not registered with
  // sec_mmio, because it may have hardware-written fields.
  //
  // kMultiBitBool4False and 0 (not programmed) leave the sensor off, so that
  // an OTP image without this setting boots; any other value is a
  // configuration error, returned before REGAL is written like a field
  // mismatch.
  uint32_t thermal_en = ast_sku_read(AST_TRIM_THERMAL_EN_SHIFT);
  if (launder32(thermal_en) == kMultiBitBool4True) {
    HARDENED_CHECK_EQ(thermal_en, kMultiBitBool4True);
    uint32_t addr = kBaseAst + AST_TRIM_THERMAL_EN_REG * sizeof(uint32_t);
    abs_mmio_write32(addr,
                     abs_mmio_read32(addr) | (1u << AST_TRIM_THERMAL_EN_BIT));
    uint32_t on = (abs_mmio_read32(addr) >> AST_TRIM_THERMAL_EN_BIT) & 1;
    if (launder32(on) != 1) {
      return kErrorAstTrimMismatch;
    }
    HARDENED_CHECK_EQ(on, 1);
  } else {
    if (thermal_en != kMultiBitBool4False && thermal_en != 0) {
      return kErrorAstTrimMismatch;
    }
    // Read the setting again, so that one fault on the OTP read or on this
    // decision does not leave the sensor off: both reads must agree, and
    // neither may be kMultiBitBool4True.
    uint32_t again = ast_sku_read(AST_TRIM_THERMAL_EN_SHIFT);
    HARDENED_CHECK_EQ(again, thermal_en);
    HARDENED_CHECK_NE(again, kMultiBitBool4True);
  }
#endif

  // Writing REGAL sets AST_INIT_DONE; per the AST's regal_we logic this is
  // triggered by the write itself (reg2hw.regal.qe), not by the written
  // value, so no OTP word needs to be reserved to source it.
  abs_mmio_write32(kBaseAst + AST_REGAL_REG_OFFSET, 0);
  ast_trim_settle(AST_TRIM_FINAL_SETTLE_CYCLES);

#if defined(AST_SEQ_ENABLED) && AST_SEQ_APPLY_COUNT > 0
  // Blocks behind a register bridge are configured once no supply or clock
  // setting above changes any more, and before the final write.
  HARDENED_RETURN_IF_ERROR(
      ast_seq_run(kAstSeqApplyOps, AST_SEQ_APPLY_COUNT, kAstSeqWindowBases));
#endif

#ifdef AST_TRIM_FINAL_WRITE_REG_OFFSET
  // The final write comes after every other write and wait above, as the
  // configuration map requires. The register is shadowed: it commits only
  // after two consecutive writes of the same value, and a read resets the
  // write phase. The first read puts the register in a known phase;
  // `abs_mmio_write32_shadowed()` then writes twice with no access in between.
  // `sec_mmio_read32()` keeps the committed value for
  // `sec_mmio_check_values()` without counting a write, so the sec_mmio write
  // count does not depend on whether this function gets here. `ast_check()`
  // reads the value back and fails in DEV, PROD and PROD_END if it was not
  // committed.
  // Done on every boot: a deep sleep resets the AST registers.
#ifdef AST_SEQ_ENABLED
  // With the bus windows, the final write is part of the configuration of
  // the blocks behind them, so it is only done if the sequences are enabled:
  // blocks that are not configured stay off. `ast_check()` expects that the
  // register does not hold the value otherwise, so a fault on this decision
  // stops the boot.
  bool final_write =
      launder32(ast_sku_read(AST_SEQ_ENABLE_SHIFT)) == kMultiBitBool4True;
#else
  bool final_write = true;
#endif
  if (final_write) {
    OT_DISCARD(abs_mmio_read32(kBaseAst + AST_TRIM_FINAL_WRITE_REG_OFFSET));
    abs_mmio_write32_shadowed(kBaseAst + AST_TRIM_FINAL_WRITE_REG_OFFSET,
                              AST_TRIM_FINAL_WRITE_VALUE);
    OT_DISCARD(sec_mmio_read32(kBaseAst + AST_TRIM_FINAL_WRITE_REG_OFFSET));
  }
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

/**
 * Issues one transaction through the register bridge of a bus window and
 * waits for it to complete.
 *
 * ADDR and WDATA are read back before CTRL is written. The bridge takes them
 * when it accepts the start, so this checks the values that it sends. Bits 1:0
 * of ADDR read as 0, and the generator only allows word aligned addresses, so
 * the whole value is compared.
 *
 * Completion is taken from the done event in INTR_STATE, cleared before the
 * transaction is started: a done flag in STATUS may stay set from an earlier
 * transaction, and a busy flag may only be set for a few cycles, so neither
 * tells when this transaction is done. STATUS then holds the result of this
 * transaction, which is not reported on the bus.
 *
 * The timeout reads `mcycle` without resetting it, so callers can keep their
 * own `mcycle` based timeout around this function. It only bounds a failure,
 * and any failure stops the boot.
 *
 * @param base Base address of the window.
 * @param ctrl `AST_SEQ_BRIDGE_CTRL_READ` or `AST_SEQ_BRIDGE_CTRL_WRITE`.
 * @param addr Register address behind the bridge.
 * @param wdata Data to write, ignored for a read.
 * @param[out] rdata Data read; unspecified for a write.
 * @return `kErrorOk`, or `kErrorAstSeqBridge`.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t ast_seq_bridge_xfer(uint32_t base, uint32_t ctrl,
                                       uint32_t addr, uint32_t wdata,
                                       uint32_t *rdata) {
  abs_mmio_write32(base + AST_SEQ_BRIDGE_INTR_STATE_OFFSET,
                   1u << AST_SEQ_BRIDGE_DONE_BIT);
  abs_mmio_write32(base + AST_SEQ_BRIDGE_ADDR_OFFSET, addr);
  abs_mmio_write32(base + AST_SEQ_BRIDGE_WDATA_OFFSET, wdata);
  uint32_t addr_rb = abs_mmio_read32(base + AST_SEQ_BRIDGE_ADDR_OFFSET);
  uint32_t wdata_rb = abs_mmio_read32(base + AST_SEQ_BRIDGE_WDATA_OFFSET);
  if (launder32(addr_rb) != addr || launder32(wdata_rb) != wdata) {
    return kErrorAstSeqBridge;
  }
  HARDENED_CHECK_EQ(addr_rb, addr);
  HARDENED_CHECK_EQ(wdata_rb, wdata);
  abs_mmio_write32(base + AST_SEQ_BRIDGE_CTRL_OFFSET, ctrl);

  uint32_t start;
  uint32_t now;
  CSR_READ(CSR_REG_MCYCLE, &start);
  do {
    uint32_t intr = abs_mmio_read32(base + AST_SEQ_BRIDGE_INTR_STATE_OFFSET);
    if (bitfield_bit32_read(intr, AST_SEQ_BRIDGE_DONE_BIT)) {
      uint32_t err = abs_mmio_read32(base + AST_SEQ_BRIDGE_STATUS_OFFSET) &
                     AST_SEQ_BRIDGE_STATUS_ERR_MASK;
      if (launder32(err) != 0) {
        return kErrorAstSeqBridge;
      }
      HARDENED_CHECK_EQ(err, 0);
      *rdata = abs_mmio_read32(base + AST_SEQ_BRIDGE_RDATA_OFFSET);
      return kErrorOk;
    }
    CSR_READ(CSR_REG_MCYCLE, &now);
  } while (now - start < AST_SEQ_BRIDGE_TIMEOUT_CYCLES);
  return kErrorAstSeqBridge;
}

/**
 * Runs a sequence op on its register `k`.
 *
 * @param op Sequence op, not a repeat op.
 * @param bases Base address of each bus window.
 * @param valid_mask Group valid word.
 * @param k Register index in the op, below `op->count`.
 * @param addr_off Address increment of the current repetition, in words.
 * @param bit_off OTP bit position increment of the current repetition.
 * @return `kErrorOk`, `kErrorAstSeqOtp`, `kErrorAstSeqBridge` or
 * `kErrorAstSeqCheck`.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t ast_seq_step(const ast_seq_op_t *op, const uint32_t *bases,
                                uint32_t valid_mask, uint32_t k,
                                uint32_t addr_off, uint32_t bit_off) {
  uint32_t kind = op->op & AST_SEQ_OP_MASK;
  uint32_t base = bases[op->op >> AST_SEQ_WINDOW_SHIFT];
  uint32_t addr = (op->addr + addr_off + k * op->arg) << 2;
  uint32_t mode = op->flags & AST_SEQ_GROUP_MODE_MASK;
  bool group_valid =
      bitfield_bit32_read(valid_mask, op->flags >> AST_SEQ_GROUP_SHIFT);

  // The bits that a read op compares: the upper half of `value` for a masked
  // op, else all 32 bits.
  uint32_t value = op->value;
  uint32_t mask = UINT32_MAX;
  if ((op->op & AST_SEQ_OP_MASKED) != 0) {
    mask = value >> 16;
    value &= 0xffff;
  }

  // The value: fixed, or from OTP as selected by the group mode.
  if (op->otp_width != 0 && (mode != AST_SEQ_GROUP_SELECT || group_valid)) {
    if (mode == AST_SEQ_GROUP_REQUIRE && !group_valid) {
      return kErrorAstSeqOtp;
    }
    // The generator checks that a value does not cross an OTP word.
    uint32_t bit = op->otp_bit + bit_off + k * op->otp_width;
    uint32_t word = otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET +
                               (bit / 32) * sizeof(uint32_t));
    value = (word >> (bit % 32)) & (UINT32_MAX >> (32 - op->otp_width));
  }
  if (kind == AST_SEQ_OP_BRIDGE_WRITE_RANDOM) {
    value = rnd_uint32();
  }
  if ((op->flags & AST_SEQ_NONZERO) != 0) {
    if (launder32(value) == 0) {
      return kErrorAstSeqOtp;
    }
    HARDENED_CHECK_NE(value, 0);
  }

  uint32_t got;
  if (kind >= AST_SEQ_OP_CSR_READ) {
    if (kind == AST_SEQ_OP_CSR_WRITE) {
      // Not read back: the register may be write-1-to-clear or have
      // hardware-written fields.
      abs_mmio_write32(base + addr, value);
      return kErrorOk;
    }
    if (kind == AST_SEQ_OP_CSR_WRITE_SHADOWED) {
      // A shadowed register commits after two equal writes with no access in
      // between, and a read resets the write phase: the first read puts it in
      // a known phase. The read-back below shows that the value was committed.
      OT_DISCARD(abs_mmio_read32(base + addr));
      abs_mmio_write32_shadowed(base + addr, value);
      // The read-back also registers the register with sec_mmio, so that
      // `sec_mmio_check_values()` checks it later in the ROM and in ROM_EXT,
      // for example that the blocks are still under hardware control.
      // `sec_mmio_read32()` counts no write, so the sec_mmio write count does
      // not depend on OTP. This needs the register to keep the committed
      // value and to have no hardware-written field.
      got = sec_mmio_read32(base + addr);
    } else {
      got = abs_mmio_read32(base + addr);
    }
  } else {
    bool write = kind <= AST_SEQ_OP_BRIDGE_WRITE;
    uint32_t ctrl =
        write ? AST_SEQ_BRIDGE_CTRL_WRITE : AST_SEQ_BRIDGE_CTRL_READ;
    // `arg` is the poll timeout of a read of one register.
    uint32_t poll = op->count == 1 ? op->arg : 0;
    uint32_t start;
    uint32_t now;
    CSR_READ(CSR_REG_MCYCLE, &start);
    while (true) {
      rom_error_t err = ast_seq_bridge_xfer(base, ctrl, addr, value, &got);
      if (err != kErrorOk || write) {
        return err;
      }
      if (((got ^ value) & mask) == 0) {
        break;
      }
      CSR_READ(CSR_REG_MCYCLE, &now);
      if (now - start >= poll * (uint32_t)AST_SEQ_POLL_UNIT_CYCLES) {
        break;
      }
    }
  }

  uint32_t diff = (got ^ value) & mask;
  if (launder32(diff) != 0) {
    return kErrorAstSeqCheck;
  }
  HARDENED_CHECK_EQ(diff, 0);
  return kErrorOk;
}

/**
 * Runs consecutive sequence ops that are not repeat ops.
 *
 * @param ops First op.
 * @param count Number of ops.
 * @param bases Base address of each bus window.
 * @param valid_mask Group valid word.
 * @param addr_off Address increment of the current repetition, in words.
 * @param bit_off OTP bit position increment of the current repetition.
 * @return `kErrorOk`, or the error of the first op that fails.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t ast_seq_run_ops(const ast_seq_op_t *ops, uint32_t count,
                                   const uint32_t *bases, uint32_t valid_mask,
                                   uint32_t addr_off, uint32_t bit_off) {
  uint32_t i = 0;
  for (; launder32(i) < count; ++i) {
    const ast_seq_op_t *op = &ops[i];
    if ((op->flags & AST_SEQ_GROUP_MODE_MASK) == AST_SEQ_GROUP_IF &&
        !bitfield_bit32_read(valid_mask, op->flags >> AST_SEQ_GROUP_SHIFT)) {
      continue;
    }
    uint32_t k = 0;
    for (; launder32(k) < op->count; ++k) {
      HARDENED_RETURN_IF_ERROR(
          ast_seq_step(op, bases, valid_mask, k, addr_off, bit_off));
    }
    HARDENED_CHECK_EQ(k, op->count);
  }
  HARDENED_CHECK_EQ(i, count);
  return kErrorOk;
}

rom_error_t ast_seq_run(const ast_seq_op_t *ops, size_t count,
                        const uint32_t *bases) {
  // The sequences only run if their enable field in the SKU word of
  // CREATOR_SW_CFG_RESERVED is kMultiBitBool4True; see
  // `ast_seq_skip_check()` for the other values.
  uint32_t enable = ast_sku_read(AST_SEQ_ENABLE_SHIFT);
  if (launder32(enable) != kMultiBitBool4True) {
    return ast_seq_skip_check(enable);
  }
  HARDENED_CHECK_EQ(enable, kMultiBitBool4True);

  uint32_t valid_mask =
      otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET +
                 AST_TRIM_GROUP_VALID_WORD * sizeof(uint32_t));

  uint32_t i = 0;
  while (launder32(i) < count) {
    const ast_seq_op_t *op = &ops[i];
    // A plain op runs once; a repeat op runs the `value` ops that follow it
    // `count` times.
    uint32_t body = 1;
    uint32_t reps = 1;
    uint32_t addr_step = 0;
    uint32_t bit_step = 0;
    if ((op->op & AST_SEQ_OP_MASK) == AST_SEQ_OP_REPEAT) {
      body = op->value;
      reps = op->count;
      addr_step = op->addr;
      bit_step = op->otp_bit;
      ++i;
      HARDENED_CHECK_LE(i + body, count);
    }
    uint32_t r = 0;
    for (; launder32(r) < reps; ++r) {
      HARDENED_RETURN_IF_ERROR(ast_seq_run_ops(&ops[i], body, bases, valid_mask,
                                               r * addr_step, r * bit_step));
    }
    HARDENED_CHECK_EQ(r, reps);
    i += body;
  }
  HARDENED_CHECK_EQ(i, count);
  return kErrorOk;
}
