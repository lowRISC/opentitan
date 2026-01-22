// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

/**
 * This is the exception handler used by the ROM and ROM_EXT to deal with ECC
 * errors reported by the RRAM controller (the flash_ctrl equivalent for tops
 * that use RRAM instead of flash for their embedded non-volatile memory).
 * Exported as `nvm_exception_handler`/`nvm_ecc_exc_handler_en` since callers
 * (rom.c, rom_ext.c, rom_start.S, rom_ext_start.S) use the same names
 * regardless of which top/NVM technology is selected.
 *
 * This file is built separately for the ROM and ROM_EXT by the `rom{,_ext}_isrs`
 * rule in each of their respective subdirs.  Each of those rules builds this
 * file with the INTERRUPT_HANDLER preprocessor symbol defined to be the
 * name of the general interrupt handler for the respective target.
 */
#include "hw/top/top_memory.h"
#include "sw/device/lib/coverage/api_asm.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/hardened_asm.h"
#include "hw/top/rram_ctrl_regs.h"

// PRAGMA_COVERAGE: section(__llvm_prf_cnts)

.equ LOAD_ACCESS_FAULT, 5

// If we get an ECC error reading from RRAM, this bit will be set in the RRAM
// controller's FAULT_STATUS register.
//
// Unlike flash_ctrl's FAULT_STATUS (which has two clearable PHY error bits,
// PHY_STORAGE_ERR and PHY_RELBL_ERR), RRAM_CTRL's analogous integrity error
// bit (PHY_RD_INTG_ERR) is read-only/non-clearable (swaccess: ro), so it is
// intentionally not included here -- only PHY_RELBL_ERR is rw0c and can be
// cleared by firmware.
// TODO(https://github.com/lowRISC/opentitan/issues/31010)
.equ PHY_RELBL_ERROR, (1 << RRAM_CTRL_FAULT_STATUS_PHY_RELBL_ERR_BIT)

// NOTE: The "ax" flag below is necessary to ensure that this section
// is allocated executable space in ROM by the linker.
.section .isrs, "ax"

// -----------------------------------------------------------------------------

  /**
   * Exception handler.
   */
  .balign 4
  .global nvm_exception_handler
  .type nvm_exception_handler, @function
  .extern nvm_ecc_exc_handler_en
nvm_exception_handler:
  // Save all registers to the exception frame.  The ROM locates its initial
  // stack_end at `ram_end - 128` and the stack grows downwards from there.
  // Save `sp` into `mscratch` and use the 128 bytes reserved at the top of
  // RAM as the exception frame.
  csrw mscratch, sp

  COVERAGE_ASM_MANUAL_MARK(sp,0)

  // Before saving the stack frame, check if handling of RRAM exceptions is
  // enabled.  Determine this with just the stack pointer so that if not enabled,
  // we don't have to do any other register save/restore.
  la   sp, nvm_ecc_exc_handler_en
  lw   sp, 0(sp)
  xori sp, sp, HARDENED_BOOL_TRUE
  bnez sp, .L_no_rram_exceptions

  // Note: we save the exception frame in RISCV register number order so that
  // we can extract the destination register from the faulting instruction and
  // use it as an index into the exception frame.
  la   sp, _exception_frame_start
  sw   x1,  1 * OT_WORD_SIZE(sp)
  sw   x2,  2 * OT_WORD_SIZE(sp)
  sw   x3,  3 * OT_WORD_SIZE(sp)
  sw   x4,  4 * OT_WORD_SIZE(sp)
  sw   x5,  5 * OT_WORD_SIZE(sp)
  sw   x6,  6 * OT_WORD_SIZE(sp)
  sw   x7,  7 * OT_WORD_SIZE(sp)
  sw   x8,  8 * OT_WORD_SIZE(sp)
  sw   x9,  9 * OT_WORD_SIZE(sp)
  sw   x10,  10 * OT_WORD_SIZE(sp)
  sw   x11,  11 * OT_WORD_SIZE(sp)
  sw   x12,  12 * OT_WORD_SIZE(sp)
  sw   x13,  13 * OT_WORD_SIZE(sp)
  sw   x14,  14 * OT_WORD_SIZE(sp)
  sw   x15,  15 * OT_WORD_SIZE(sp)
  sw   x16,  16 * OT_WORD_SIZE(sp)
  sw   x17,  17 * OT_WORD_SIZE(sp)
  sw   x18,  18 * OT_WORD_SIZE(sp)
  sw   x19,  19 * OT_WORD_SIZE(sp)
  sw   x20,  20 * OT_WORD_SIZE(sp)
  sw   x21,  21 * OT_WORD_SIZE(sp)
  sw   x22,  22 * OT_WORD_SIZE(sp)
  sw   x23,  23 * OT_WORD_SIZE(sp)
  sw   x24,  24 * OT_WORD_SIZE(sp)
  sw   x25,  25 * OT_WORD_SIZE(sp)
  sw   x26,  26 * OT_WORD_SIZE(sp)
  sw   x27,  27 * OT_WORD_SIZE(sp)
  sw   x28,  28 * OT_WORD_SIZE(sp)
  sw   x29,  29 * OT_WORD_SIZE(sp)
  sw   x30,  30 * OT_WORD_SIZE(sp)
  sw   x31,  31 * OT_WORD_SIZE(sp)

  // PRAGMA_COVERAGE: autogen start

  // Get the mcause, mask the reason and check that it is LoadAccessFault.
  COVERAGE_ASM_AUTOGEN_MARK(t6,1)
  csrr a1, mcause
  andi a1, a1, 31
  li   a2, LOAD_ACCESS_FAULT
  bne  a1, a2, .L_not_a_rram_error

  // Check if there is an RRAM error.
  COVERAGE_ASM_AUTOGEN_MARK(t6,2)
  li   a3, TOP_RRAM_CTRL_CORE_BASE_ADDR
  lw   a1, RRAM_CTRL_FAULT_STATUS_REG_OFFSET(a3)
  andi a1, a1, PHY_RELBL_ERROR
  beqz a1, .L_not_a_rram_error

  // Check whether mtval points to flash memory
  COVERAGE_ASM_AUTOGEN_MARK(t6,3)
  csrr a1, mtval

  // Physical NVM
  li   t0, TOP_NVM_BASE_ADDR
  sub  a2, a1, t0
  li   t0, TOP_NVM_SIZE_BYTES
  bltu a2, t0, .L_is_valid_flash_addr

  // ROM_EXT virtual window
  COVERAGE_ASM_AUTOGEN_MARK(t6,4)
  lui  t0, %hi(_rom_ext_virtual_start_address)
  addi t0, t0, %lo(_rom_ext_virtual_start_address)
  sub  a2, a1, t0
  lui  t0, %hi(_rom_ext_virtual_size)
  addi t0, t0, %lo(_rom_ext_virtual_size)
  bltu a2, t0, .L_is_valid_flash_addr

  // Owner virtual window
  COVERAGE_ASM_AUTOGEN_MARK(t6,5)
  lui  t0, %hi(_owner_virtual_start_address)
  addi t0, t0, %lo(_owner_virtual_start_address)
  sub  a2, a1, t0
  lui  t0, %hi(_owner_virtual_size)
  addi t0, t0, %lo(_owner_virtual_size)
  bltu a2, t0, .L_is_valid_flash_addr

  COVERAGE_ASM_AUTOGEN_MARK(t6,6)
  j    .L_not_a_rram_error

.L_is_valid_flash_addr:
  // Clear the RRAM error.
  COVERAGE_ASM_AUTOGEN_MARK(t6,7)
  sw   x0, RRAM_CTRL_FAULT_STATUS_REG_OFFSET(a3)
  // Hardening: check that the error is cleared.
  lw   a1, RRAM_CTRL_FAULT_STATUS_REG_OFFSET(a3)
  beqz a1, .L_rram_fault_handled
  COVERAGE_ASM_AUTOGEN_MARK(t6,8)
  j    .L_not_a_rram_error
  unimp
  unimp

.L_rram_fault_handled:
  // Compute the MEPC of the instruction after the fault.
  //
  // Since we support the RISC-V compressed instructions extension, we need to
  // check if the two least significant bits of the instruction are
  // b11 (0x3), which means that the trapped instruction is not compressed,
  // i.e., the trapped instruction is 32bits = 4bytes. Otherwise, the trapped
  // instruction is 16bits = 2bytes.
  //
  // Instruction formats for loads:
  //
  //  LB, LH, LW, LBU, LHU:
  //  31                  20 19      15 14  12 11       7 6            0
  // +----------------------+----------+------+----------+--------------+
  // |      imm[11:0]       |    rs1   |funct3|    rd    |   0000011    |
  // +----------------------+----------+------+----------+--------------+
  //
  // C.LW:
  //  15  13 12  10 9    7 6  5 4    2 1  0
  // +------+------+------+----+------+----+
  // | 010  | imm  | rs1' | imm|  rd' | 00 |
  // +------+------+------+----+------+----+
  //
  // C.LBU (Zcb):
  //  15  13 12  10 9    7 6  5 4    2 1  0
  // +------+------+------+----+------+----+
  // | 100  | 000  | rs1' |uimm|  rd' | 00 |
  // +------+------+------+----+------+----+
  //
  // C.LHU / C.LH (Zcb):
  //  15  13 12  10 9    7 6  5 4    2 1  0
  // +------+------+------+----+------+----+
  // | 100  | 001  | rs1' |s|im|  rd' | 00 |
  // +------+------+------+----+------+----+
  // Where s=0 for C.LHU (zero-extended) and s=1 for C.LH (sign-extended).
  // Where rd' and rs1' are (register_num - 8, ie: rd' of 0 means reg x8).
  //

  COVERAGE_ASM_AUTOGEN_MARK(t6,9)
  li   t0, -1
  csrr a0, mepc
  lh   a2, 0(a0)
  addi a0, a0, OT_HALF_WORD_SIZE
  // Check if its a 16-bit compressed instruction.
  li   a1, 3
  and  a3, a2, a1
  bne  a3, a1, .L_compressed_trap_instr
  // Check if its an uncompressed load instruction by checking that the next
  // five bits are zero.
  COVERAGE_ASM_AUTOGEN_MARK(t6,10)
  srli a3, a2, 2
  andi a3, a3, 0x1f
  bnez a3, .L_not_a_rram_error
  // Mask t0 (0xFFFFFFFF) for zero-extended loads:
  //   funct3 == 0b100 (LBU): shift right by 24 -> 0x000000FF
  //   funct3 == 0b101 (LHU): shift right by 16 -> 0x0000FFFF
  //   funct3 == 0b0xx (LB/LH/LW): shift right by 0 -> 0xFFFFFFFF
  // Shift for funct3.
  COVERAGE_ASM_AUTOGEN_MARK(t6,11)
  srli t1, a2, 12
  // Get high bit of funct3.
  andi t2, t1, 4
  // Instruction is sign-extending so keep the full mask.
  beqz t2, .L_mask_computed
  // We are now handling an LBU/LHU instruction; shift the mask to its correct
  // value.
  // Get low two bits of funct3:
  //   LBU -> t1 = 0 -> 8 * t1 = 0
  //   LHU -> t1 = 1 -> 8 * t1 = 8
  COVERAGE_ASM_AUTOGEN_MARK(t6,12)
  andi t1, t1, 3
  slli t1, t1, 3
  // Shift t0 right by 24 - 8 * t1 (24 for LBU, 16 for LHU).
  li   t2, 24
  sub  t2, t2, t1
  srl  t0, t0, t2
.L_mask_computed:
  // Get the register number into a3 by masking off the rd field.
  COVERAGE_ASM_AUTOGEN_MARK(t6,13)
  srli a3, a2, 7
  andi a3, a3, 0x1f
  // We already added one half word, so for a 32-bit instruction, add another.
  addi a0, a0, OT_HALF_WORD_SIZE
  j    .L_hardened_mepc_check

.L_compressed_trap_instr:
  // Check if its a compressed load instruction (quadrant 00).
  COVERAGE_ASM_AUTOGEN_MARK(t6,14)
  bnez a3, .L_not_a_rram_error
  // Mask t0 (0xFFFFFFFF) for Zcb zero-extended compressed loads:
  //   instr[15:10] == 0b100000 (0x20): C.LBU -> 0x000000FF
  //   instr[15:10] == 0b100001 (0x21) && instr[6] == 0: C.LHU -> 0x0000FFFF
  //   instr[15:10] == 0b100001 (0x21) && instr[6] == 1: C.LH  -> 0xFFFFFFFF
  //   C.LW (instr[15:13] == 0b010): 0xFFFFFFFF
  COVERAGE_ASM_AUTOGEN_MARK(t6,15)
  srli t1, a2, 10
  andi t1, t1, 0x3f
  li   t2, 0x20
  beq  t1, t2, .L_compressed_lbu
  COVERAGE_ASM_AUTOGEN_MARK(t6,16)
  li   t2, 0x21
  bne  t1, t2, .L_compressed_rd
  // C.LHU (instr[6] == 0) vs C.LH (instr[6] == 1).
  COVERAGE_ASM_AUTOGEN_MARK(t6,17)
  andi t2, a2, (1 << 6)
  bnez t2, .L_compressed_rd
  COVERAGE_ASM_AUTOGEN_MARK(t6,18)
  srli t0, t0, 16
  j    .L_compressed_rd
.L_compressed_lbu:
  COVERAGE_ASM_AUTOGEN_MARK(t6,19)
  srli t0, t0, 24
.L_compressed_rd:
  // Get the register number into a3 by masking off the rd' field and adding 8.
  COVERAGE_ASM_AUTOGEN_MARK(t6,20)
  srli a3, a2, 2
  andi a3, a3, 7
  addi a3, a3, 8

.L_hardened_mepc_check:
  // Hardening: double-check that the retval calculation is 4 bytes or fewer
  // from the original value of MEPC.
  COVERAGE_ASM_AUTOGEN_MARK(t6,21)
  addi a1, a1, 1
  csrr a2, mepc
  sub  a2, a0, a2
  bgtu a2, a1, .L_not_a_rram_error

  // Now, using `rd` from the faulting instruction (in a3), load all ones into
  // that register.
  // RISCV register x0, aka zero.  This register is always const 0, so there
  // is nothing to do.
  COVERAGE_ASM_AUTOGEN_MARK(t6,22)
  beqz a3, .L_rram_fault_done

  // All other registers load the faulting value (0xFFFFFFFF for
  // LB/LH/LW/C.LW/C.LH, 0x000000FF for LBU/C.LBU, or 0x0000FFFF for LHU/C.LHU).
  COVERAGE_ASM_AUTOGEN_MARK(t6,23)
  slli a3, a3, 2
  add  a3, a3, sp
  sw   t0, 0(a3)

.L_rram_fault_done:
  // Exception handler exit and return to C:
  // Load the correct MEPC for the next instruction in the current task.
  COVERAGE_ASM_AUTOGEN_MARK(t6,24)
  csrw mepc, a0

  // Restore all registers from the stack and restore SP to its former value.
  lw   x1,  1 * OT_WORD_SIZE(sp)
  lw   x2,  2 * OT_WORD_SIZE(sp)
  lw   x3,  3 * OT_WORD_SIZE(sp)
  lw   x4,  4 * OT_WORD_SIZE(sp)
  lw   x5,  5 * OT_WORD_SIZE(sp)
  lw   x6,  6 * OT_WORD_SIZE(sp)
  lw   x7,  7 * OT_WORD_SIZE(sp)
  lw   x8,  8 * OT_WORD_SIZE(sp)
  lw   x9,  9 * OT_WORD_SIZE(sp)
  lw   x10,  10 * OT_WORD_SIZE(sp)
  lw   x11,  11 * OT_WORD_SIZE(sp)
  lw   x12,  12 * OT_WORD_SIZE(sp)
  lw   x13,  13 * OT_WORD_SIZE(sp)
  lw   x14,  14 * OT_WORD_SIZE(sp)
  lw   x15,  15 * OT_WORD_SIZE(sp)
  lw   x16,  16 * OT_WORD_SIZE(sp)
  lw   x17,  17 * OT_WORD_SIZE(sp)
  lw   x18,  18 * OT_WORD_SIZE(sp)
  lw   x19,  19 * OT_WORD_SIZE(sp)
  lw   x20,  20 * OT_WORD_SIZE(sp)
  lw   x21,  21 * OT_WORD_SIZE(sp)
  lw   x22,  22 * OT_WORD_SIZE(sp)
  lw   x23,  23 * OT_WORD_SIZE(sp)
  lw   x24,  24 * OT_WORD_SIZE(sp)
  lw   x25,  25 * OT_WORD_SIZE(sp)
  lw   x26,  26 * OT_WORD_SIZE(sp)
  lw   x27,  27 * OT_WORD_SIZE(sp)
  lw   x28,  28 * OT_WORD_SIZE(sp)
  lw   x29,  29 * OT_WORD_SIZE(sp)
  lw   x30,  30 * OT_WORD_SIZE(sp)
  lw   x31,  31 * OT_WORD_SIZE(sp)
  csrr sp, mscratch
  mret

.L_no_rram_exceptions:
  COVERAGE_ASM_MANUAL_MARK(sp,25)
  csrr sp, mscratch
.L_not_a_rram_error:
  // Since we aren't dealing with an RRAM error, we'll jump to the normal
  // handler for all other exceptiosn and interrupts.  That handler emits
  // the fault info to the UART and initiates shutdown.  No register state
  // preservation is necessary because we're not coming back.
  //
  // Note: we _also_ do not restore SP - we'll restart the stack at
  // `ram_end - 128`.  This allows us to report exceptions after jumping
  // to the next stage if the next stage has trashed its SP register.
  COVERAGE_ASM_AUTOGEN_MARK(t6,26)
  j INTERRUPT_HANDLER
  unimp
  .size nvm_exception_handler, .-nvm_exception_handler
