// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

/**
 * Applies the phases of the AST configuration map (ast_trim.h).
 *
 * The ROM (rom_start.S) and the test ROM (test_rom_start.S) call this function
 * before `entropy_src` is enabled, once CREATOR_SW_CFG_AST_INIT_EN is
 * kMultiBitBool4True. `ast_trim_apply()` later compares every field with OTP,
 * registers the written registers with sec_mmio, applies the patch entries
 * and writes REGAL.
 *
 * This file is built separately for the ROM, with coverage, and for the test
 * ROM.
 */
#include "hw/top_earlgrey/ip/ast/data/ast_trim.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey_memory.h"
#include "sw/device/lib/base/multibits_asm.h"
#include "sw/device/lib/coverage/api_asm.h"
#include "clkmgr_regs.h"
#include "otp_ctrl_regs.h"

// Tops that split the AST into several bus windows name the register window
// TOP_EARLGREY_AST_CORE_BASE_ADDR; tops with a single window name it
// TOP_EARLGREY_AST_BASE_ADDR.
#ifndef TOP_EARLGREY_AST_CORE_BASE_ADDR
#define TOP_EARLGREY_AST_CORE_BASE_ADDR TOP_EARLGREY_AST_BASE_ADDR
#endif

// PRAGMA_COVERAGE: section(__llvm_prf_cnts)

  // The function is placed with the tables of the map, in the ROM region that
  // the ePMP allows at reset (rom.ld, test_rom.ld).
  .section .crt.ast_trim, "ax"

  /**
   * Applies the phases. For each phase, the fields of one register are merged
   * into its current value and the register is written once, even if no field
   * of it has a valid group, as `ast_trim_apply()` expects. A phase is
   * followed by its wait only if a field of it has a valid group: otherwise
   * the phase changed no register, as with an OTP image without AST_CFG
   * values. The jittery clock is enabled after the wait of the phase that has
   * the jitter bit, unless JITTER_EN is false.
   *
   * This function follows the standard ILP32 calling convention but does not
   * require a valid stack pointer, thread pointer or global pointer.
   *
   * Clobbers a0 to a7 and t0 to t6.
   */
  .balign 4
  .global ast_trim_phases_apply
  .type ast_trim_phases_apply, @function
ast_trim_phases_apply:
  // PRAGMA_COVERAGE: autogen start
  //
  //   a0: CREATOR_SW_CFG_AST_CFG in the OTP SW_CFG window
  //   a1: index of the current register
  //   a2: current field entry
  //   a3: current phase entry
  //   a4: group valid word
  //   a5: address of the current register
  //   a6: phase entry; bit 0 is set once a field of the phase is applied
  //   a7: end of the fields of the phase
  //   t5: start of the field table
  COVERAGE_ASM_AUTOGEN_MARK(t6,0)
  li   a0, (TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR + \
            OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET + \
            OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET)
  la   t5, kAstTrimFields
  mv   a2, t5
  la   a3, kAstTrimPhases
  lw   a4, (AST_TRIM_GROUP_VALID_WORD * 4)(a0)
.L_ast_phase:
  COVERAGE_ASM_AUTOGEN_MARK(t6,1)
  lw   a6, 0(a3)
  andi a7, a6, AST_TRIM_PHASE_END_MASK
  // Clear the end index in a6, so that bit 0 records an applied field.
  xor  a6, a6, a7
  slli a7, a7, 2
  add  a7, a7, t5
.L_ast_reg:
  COVERAGE_ASM_AUTOGEN_MARK(t6,2)
  lw   t0, 0(a2)
  andi a1, t0, AST_TRIM_FIELD_REG_MASK
  slli a5, a1, 2
  li   t1, TOP_EARLGREY_AST_CORE_BASE_ADDR
  add  a5, a5, t1
  lw   t2, 0(a5)
.L_ast_field:
  // Skip the field if its group is not valid.
  COVERAGE_ASM_AUTOGEN_MARK(t6,3)
  srli t1, t0, AST_TRIM_FIELD_GROUP_SHIFT
  srl  t1, a4, t1
  andi t1, t1, 1
  beqz t1, .L_ast_field_next
  // t1 = OTP word >> src_lsb.
  COVERAGE_ASM_AUTOGEN_MARK(t6,4)
  srli t1, t0, (AST_TRIM_FIELD_OTP_WORD_SHIFT - 2)
  andi t1, t1, (AST_TRIM_FIELD_OTP_WORD_MASK << 2)
  add  t1, t1, a0
  lw   t1, 0(t1)
  srli t3, t0, AST_TRIM_FIELD_SRC_LSB_SHIFT
  andi t3, t3, AST_TRIM_FIELD_BITS_MASK
  srl  t1, t1, t3
  // t4 = (2 << (width - 1)) - 1, also for a 32-bit field.
  srli t3, t0, AST_TRIM_FIELD_WIDTH_SHIFT
  andi t3, t3, AST_TRIM_FIELD_BITS_MASK
  li   t4, 2
  sll  t4, t4, t3
  addi t4, t4, -1
  and  t1, t1, t4
  // Move the field and its mask to dst_lsb and merge it.
  srli t3, t0, AST_TRIM_FIELD_DST_LSB_SHIFT
  andi t3, t3, AST_TRIM_FIELD_BITS_MASK
  sll  t1, t1, t3
  sll  t4, t4, t3
  not  t4, t4
  and  t2, t2, t4
  or   t2, t2, t1
  ori  a6, a6, 1
.L_ast_field_next:
  COVERAGE_ASM_AUTOGEN_MARK(t6,5)
  addi a2, a2, 4
  bgeu a2, a7, .L_ast_reg_write
  COVERAGE_ASM_AUTOGEN_MARK(t6,6)
  lw   t0, 0(a2)
  andi t1, t0, AST_TRIM_FIELD_REG_MASK
  beq  t1, a1, .L_ast_field
.L_ast_reg_write:
  COVERAGE_ASM_AUTOGEN_MARK(t6,7)
  sw   t2, 0(a5)
  bltu a2, a7, .L_ast_reg

  // Wait for the phase to settle. If no field of the phase was applied, the
  // wait is cleared and the loop ends at once; this needs no branch, so the
  // coverage marks are unchanged.
  COVERAGE_ASM_AUTOGEN_MARK(t6,8)
  srli t0, a6, AST_TRIM_PHASE_SETTLE_SHIFT
  andi t1, a6, 1
  neg  t1, t1
  and  t0, t0, t1
  csrw mcycle, zero
.L_ast_settle:
  COVERAGE_ASM_AUTOGEN_MARK(t6,9)
  csrr t1, mcycle
  bltu t1, t0, .L_ast_settle

  // Enable the jittery clock after this phase if required.
  COVERAGE_ASM_AUTOGEN_MARK(t6,10)
  andi t0, a6, (1 << AST_TRIM_PHASE_JITTER_BIT)
  beqz t0, .L_ast_phase_next
  COVERAGE_ASM_AUTOGEN_MARK(t6,11)
  lw   t0, (OTP_CTRL_PARAM_CREATOR_SW_CFG_JITTER_EN_OFFSET - \
            OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET)(a0)
  li   t1, MULTIBIT_ASM_BOOL4_FALSE
  beq  t0, t1, .L_ast_phase_next
  COVERAGE_ASM_AUTOGEN_MARK(t6,12)
  li   t0, TOP_EARLGREY_CLKMGR_AON_BASE_ADDR
  li   t1, MULTIBIT_ASM_BOOL4_TRUE
  sw   t1, CLKMGR_JITTER_ENABLE_REG_OFFSET(t0)
#ifdef CLKMGR_JITTER_REGWEN_REG_OFFSET
  sw   zero, CLKMGR_JITTER_REGWEN_REG_OFFSET(t0)
#endif
.L_ast_phase_next:
  COVERAGE_ASM_AUTOGEN_MARK(t6,13)
  addi a3, a3, 4
  la   t0, (kAstTrimPhases + AST_TRIM_PHASE_COUNT * 4)
  bltu a3, t0, .L_ast_phase
  COVERAGE_ASM_AUTOGEN_MARK(t6,14)
  ret
  .size ast_trim_phases_apply, .-ast_trim_phases_apply
