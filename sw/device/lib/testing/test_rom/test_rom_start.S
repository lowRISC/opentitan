// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "hw/top_earlgrey/ip/ast/data/ast_trim.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey_memory.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/multibits_asm.h"
#include "ast_regs.h"
#include "clkmgr_regs.h"
#include "csrng_regs.h"
#include "edn_regs.h"
#include "entropy_src_regs.h"
#include "otp_ctrl_regs.h"
#include "sensor_ctrl_regs.h"
#include "sram_ctrl_regs.h"

// Tops that split the AST into several bus windows name the register window
// TOP_EARLGREY_AST_CORE_BASE_ADDR; tops with a single window name it
// TOP_EARLGREY_AST_BASE_ADDR.
#ifndef TOP_EARLGREY_AST_CORE_BASE_ADDR
#define TOP_EARLGREY_AST_CORE_BASE_ADDR TOP_EARLGREY_AST_BASE_ADDR
#endif

/**
 * Test ROM interrupt vectors.
 *
 * After reset all interrupts are disabled. Only exceptions (interrupt 0) and
 * non-maskable interrupts (interrupt 31) are possible. For simplicity however
 * we just set all interrupt handlers in the Test ROM to use the same handler,
 * which loops forever.
 *
 * Interrupt vectors in Ibex have 32 entries for 32 possible interrupts. The
 * vector must be 256-byte aligned, as Ibex's vectoring mechanism requires that.
 *
 * Note that the Ibex reset handler (entry point) immediately follows this
 * interrupt vector and can be thought of as an extra entry.
 *
 * More information about Ibex's interrupts can be found here:
 *   https://ibex-core.readthedocs.io/en/latest/03_reference/exception_interrupts.html
 */

  // Push Test ROM interrupt vector options.
  .option push

  // Disable RISC-V instruction compression: we need all instructions to
  // be exactly word wide in the interrupt vector.
  .option norvc

  // Disable RISC-V linker relaxation, as it can compress instructions at
  // link-time, which we also really don't want.
  .option norelax

  // NOTE: The "ax" flag below is necessary to ensure that this section
  // is allocated executable space in ROM by the linker.
  .section .vectors, "ax"
  .balign 256
  .global _test_rom_interrupt_vector
  .type _test_rom_interrupt_vector, @function
_test_rom_interrupt_vector:

  // Each jump instruction must be exactly 4 bytes in order to ensure that the
  // entries are properly located.
  .rept 32
  j _test_rom_irq_handler
  .endr

  // Ibex reset vector, the initial entry point after reset. (This falls at IRQ
  // handler 0x80.)
  j _reset_start

  // Set size so this vector can be disassembled.
  .size _test_rom_interrupt_vector, .-_test_rom_interrupt_vector

  // Pop ROM interrupt vector options.
  //
  // Re-enable compressed instructions, linker relaxation.
  .option pop

// -----------------------------------------------------------------------------

/**
 * Test ROM runtime initialization code.
 */

  // NOTE: The "ax" flag below is necessary to ensure that this section
  // is allocated executable space in ROM by the linker.
  .section .crt, "ax"

  /**
   * Entry point after reset. This symbol is jumped to from the handler
   * for IRQ 0x80.
   */
  .balign 4
  .global _reset_start
  .type _reset_start, @function
_reset_start:

  // Set up the global pointer. This requires that we disable linker relaxations
  // (or it will be relaxed to `mv gp, gp`).
  .option push
  .option norelax
  la  gp, __global_pointer$
  .option pop

  // Clobber all writeable registers.
  li  x1, 0x0
  li  x2, 0x0
  li  x4, 0x0
  li  x5, 0x0
  li  x6, 0x0
  li  x7, 0x0
  li  x8, 0x0
  li  x9, 0x0
  li  x10, 0x0
  li  x11, 0x0
  li  x12, 0x0
  li  x13, 0x0
  li  x14, 0x0
  li  x15, 0x0
  li  x16, 0x0
  li  x17, 0x0
  li  x18, 0x0
  li  x19, 0x0
  li  x20, 0x0
  li  x21, 0x0
  li  x22, 0x0
  li  x23, 0x0
  li  x24, 0x0
  li  x25, 0x0
  li  x26, 0x0
  li  x27, 0x0
  li  x28, 0x0
  li  x29, 0x0
  li  x30, 0x0
  li  x31, 0x0

  // Set up the stack.
  la  sp, _stack_end


  // Explicit fall-through to `_start`.
  .size _reset_start, .-_reset_start

// -----------------------------------------------------------------------------

  /**
   * Callable entry point for the boot rom.
   *
   * Currently, this zeroes the `.bss` section, copies initial data to
   * `.data`, and then jumps to the program entry point.
   */
  .balign 4
  .global _start
  .type _start, @function
_start:
#if !OT_IS_ENGLISH_BREAKFAST
  // Check if AST initialization should be skipped.
  li   a0, (TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR + \
            OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET)
  lw   t0, OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_INIT_EN_OFFSET(a0)
  li   t1, MULTIBIT_ASM_BOOL4_TRUE
  bne  t0, t1, .L_ast_init_skip

  // As in the ROM, the phases of the AST configuration map (ast_trim.h) are
  // applied here, before `entropy_src` is enabled below, and
  // `ast_trim_apply()`, called from `rom_test_main()`, does the rest. See
  // rom_start.S.
  //
  // Apply the phases. For each phase, the fields of one register are merged
  // into its current value and the register is written once, even if no
  // field of it has a valid group, as `ast_trim_apply()` expects. Each phase
  // is followed by its wait; the jittery clock is enabled after the wait of
  // the phase that has the jitter bit, unless JITTER_EN is false.
  //
  //   a0: CREATOR_SW_CFG_AST_CFG in the OTP SW_CFG window
  //   a1: AST register window
  //   a2: current field entry
  //   a3: current phase entry
  //   a4: group valid word
  //   a5: end of the phase table
  //   a6: phase entry
  //   a7: end of the fields of the phase
  //   s0: index of the current register
  //   s1: address of the current register
  //   t5: start of the field table
  li   a0, (TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR + \
            OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET + \
            OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET)
  li   a1, TOP_EARLGREY_AST_CORE_BASE_ADDR
  la   t5, kAstTrimFields
  mv   a2, t5
  la   a3, kAstTrimPhases
  addi a5, a3, (AST_TRIM_PHASE_COUNT * 4)
  lw   a4, (AST_TRIM_GROUP_VALID_WORD * 4)(a0)
.L_ast_phase:
  lw   a6, 0(a3)
  andi a7, a6, AST_TRIM_PHASE_END_MASK
  slli a7, a7, 2
  add  a7, a7, t5
.L_ast_reg:
  lw   t0, 0(a2)
  andi s0, t0, AST_TRIM_FIELD_REG_MASK
  slli s1, s0, 2
  add  s1, s1, a1
  lw   t2, 0(s1)
.L_ast_field:
  // Skip the field if its group is not valid.
  srli t1, t0, AST_TRIM_FIELD_GROUP_SHIFT
  srl  t1, a4, t1
  andi t1, t1, 1
  beqz t1, .L_ast_field_next
  // t1 = OTP word >> src_lsb.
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
.L_ast_field_next:
  addi a2, a2, 4
  bgeu a2, a7, .L_ast_reg_write
  lw   t0, 0(a2)
  andi t1, t0, AST_TRIM_FIELD_REG_MASK
  beq  t1, s0, .L_ast_field
.L_ast_reg_write:
  sw   t2, 0(s1)
  bltu a2, a7, .L_ast_reg

  // Wait for the phase to settle.
  srli t0, a6, AST_TRIM_PHASE_SETTLE_SHIFT
  csrw mcycle, zero
.L_ast_settle:
  csrr t1, mcycle
  bltu t1, t0, .L_ast_settle

  // Enable the jittery clock after this phase if required.
  andi t0, a6, (1 << AST_TRIM_PHASE_JITTER_BIT)
  beqz t0, .L_ast_phase_next
  lw   t0, (OTP_CTRL_PARAM_CREATOR_SW_CFG_JITTER_EN_OFFSET - \
            OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET)(a0)
  li   t1, MULTIBIT_ASM_BOOL4_FALSE
  beq  t0, t1, .L_ast_phase_next
  li   t0, TOP_EARLGREY_CLKMGR_AON_BASE_ADDR
  li   t1, MULTIBIT_ASM_BOOL4_TRUE
  sw   t1, CLKMGR_JITTER_ENABLE_REG_OFFSET(t0)
#ifdef CLKMGR_JITTER_REGWEN_REG_OFFSET
  sw   zero, CLKMGR_JITTER_REGWEN_REG_OFFSET(t0)
#endif
.L_ast_phase_next:
  addi a3, a3, 4
  bltu a3, a5, .L_ast_phase

.L_ast_init_skip:
  // The following sequence enables the minimum level of entropy required to
  // initialize memory scrambling, as well as the entropy distribution network.
  li a0, TOP_EARLGREY_ENTROPY_SRC_BASE_ADDR
  // Note for BOOT_ROM initialization the FIPS_ENABLE bit is set to kMultiBitBool4False
  // to prevent the release of FIPS entropy until all the thresholds are set
  li t0, (MULTIBIT_ASM_BOOL4_FALSE << ENTROPY_SRC_CONF_FIPS_ENABLE_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_FALSE << ENTROPY_SRC_CONF_ENTROPY_DATA_REG_ENABLE_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_FALSE << ENTROPY_SRC_CONF_FIPS_FLAG_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_FALSE << ENTROPY_SRC_CONF_RNG_FIPS_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_FALSE << ENTROPY_SRC_CONF_THRESHOLD_SCOPE_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_FALSE << ENTROPY_SRC_CONF_RNG_BIT_ENABLE_OFFSET)
  sw t0, ENTROPY_SRC_CONF_REG_OFFSET(a0)

  li t0, (MULTIBIT_ASM_BOOL4_TRUE << ENTROPY_SRC_MODULE_ENABLE_MODULE_ENABLE_OFFSET)
  sw t0, ENTROPY_SRC_MODULE_ENABLE_REG_OFFSET(a0)

  li a0, TOP_EARLGREY_CSRNG_BASE_ADDR
  li t0, (MULTIBIT_ASM_BOOL4_TRUE << CSRNG_CTRL_ENABLE_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_TRUE << CSRNG_CTRL_SW_APP_ENABLE_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_TRUE << CSRNG_CTRL_READ_INT_STATE_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_FALSE << CSRNG_CTRL_FIPS_FORCE_ENABLE_OFFSET)
  sw t0, CSRNG_CTRL_REG_OFFSET(a0)

  li a0, TOP_EARLGREY_EDN0_BASE_ADDR
  li t0, (MULTIBIT_ASM_BOOL4_TRUE << EDN_CTRL_EDN_ENABLE_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_TRUE << EDN_CTRL_BOOT_REQ_MODE_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_FALSE << EDN_CTRL_AUTO_REQ_MODE_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_FALSE << EDN_CTRL_CMD_FIFO_RST_OFFSET)
  sw t0, EDN_CTRL_REG_OFFSET(a0)

  // Remove address space protections by configuring entry 15 as
  // read-write-execute for the entire address space and then clearing
  // all other entries.
  // NOTE: This should happen before attemting to access any address outside
  // the initial ePMP RX region at reset, e.g. `kDeviceType` which is in
  // .rodata.
  li   t0, (0x9f << 24) // Locked NAPOT read-write-execute.
  csrw pmpcfg3, t0
  li   t0, 0x7fffffff   // NAPOT encoded region covering entire 34-bit address space.
  csrw pmpaddr15, t0
  csrw pmpcfg0, zero
  csrw pmpcfg1, zero
  csrw pmpcfg2, zero
#endif
  // Scramble and initialize main memory (main SRAM).
  // Memory accesses will stall until initialization is complete.
  // Skip SRAM initialization for DV sim device type, as the testbench handles
  // this to optimize test run times.
  lw    t0, kDeviceType
  beqz  t0, .L_sram_init_skip
  li    a0, TOP_EARLGREY_SRAM_CTRL_MAIN_REGS_BASE_ADDR
  li    t0, (1 << SRAM_CTRL_CTRL_INIT_BIT)
  sw    t0, SRAM_CTRL_CTRL_REG_OFFSET(a0)

.L_sram_init_skip:
  // Zero out the `.bss` segment.
  la   a0, _bss_start
  la   a1, _bss_end
  call crt_section_clear

  // Initialize the `.data` segment from the `.idata` segment.
  la   a0, _data_start
  la   a1, _data_end
  la   a2, _data_init_start
  call crt_section_copy

  // Clobber all temporary registers.
  li t0, 0x0
  li t1, 0x0
  li t2, 0x0
  li t3, 0x0
  li t4, 0x0
  li t5, 0x0
  li t6, 0x0

  // Clobber all argument registers.
  li a0, 0x0
  li a1, 0x0
  li a2, 0x0
  li a3, 0x0
  li a4, 0x0
  li a5, 0x0
  li a6, 0x0
  li a7, 0x0

  // Jump into the C program entry point.
  call _boot_start

  // Enter a wait for interrupt loop, the device should reset shortly.
.L_wfi_loop:
  wfi
  j   .L_wfi_loop
  .size _start, .-_start

// -----------------------------------------------------------------------------

  /**
   * Test ROM IRQ/exception handler; loops forever.
   */
  .balign 4
  .section .text
  .global _test_rom_irq_handler
  .type _test_rom_irq_handler, @function
_test_rom_irq_handler:
  wfi
  j _test_rom_irq_handler
  .size _test_rom_irq_handler, .-_test_rom_irq_handler
