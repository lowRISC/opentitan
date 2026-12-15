// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "hw/top_earlgrey/ip/ast/data/ast_trim.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey_memory.h"
#include "sw/device/lib/base/hardened_asm.h"
#include "sw/device/lib/base/multibits_asm.h"
#include "sw/device/lib/coverage/api_asm.h"
#include "sw/device/silicon_creator/lib/base/chip.h"
#include "sw/device/silicon_creator/lib/stack_utilization_asm.h"
#include "aon_timer_regs.h"
#include "ast_regs.h"
#include "clkmgr_regs.h"
#include "csrng_regs.h"
#include "edn_regs.h"
#include "entropy_src_regs.h"
#include "gpio_regs.h"
#include "lc_ctrl_regs.h"
#include "otp_ctrl_regs.h"
#include "pinmux_regs.h"
#include "pwrmgr_regs.h"
#include "rstmgr_regs.h"
#include "rv_core_ibex_regs.h"
#include "sensor_ctrl_regs.h"
#include "sram_ctrl_regs.h"

// Tops that split the AST into several bus windows name the register window
// TOP_EARLGREY_AST_CORE_BASE_ADDR; tops with a single window name it
// TOP_EARLGREY_AST_BASE_ADDR.
#ifndef TOP_EARLGREY_AST_CORE_BASE_ADDR
#define TOP_EARLGREY_AST_CORE_BASE_ADDR TOP_EARLGREY_AST_BASE_ADDR
#endif

// PRAGMA_COVERAGE: section(__llvm_prf_cnts_head)

// This macro defines convenience labels for tests that use a debugger.
#define LABEL_FOR_TEST(kName_) .local kName_ ; kName_: ;

.equ UNIMP, 0xc0001073
// We will configure the watchdog timers to reset the chip in the event that the
// ROM stalls. The watchdog's bite and bark thresholds are set to 1 and 1.125
// seconds, respectively, assuming a clock frequency of 200 kHz.
.equ WDOG_BITE_THOLD, 0x30d40
.equ WDOG_BARK_THOLD, WDOG_BITE_THOLD * 9 / 8

/**
 * ROM interrupt vectors.
 */

  // Push ROM interrupt vector options.
  .option push

  // Disable RISC-V instruction compression: we need all instructions to
  // be exactly word wide in the interrupt vector.
  .option norvc

  // Disable RISC-V linker relaxation, as it can compress instructions at
  // link-time, which we also really don't want.
  .option norelax

  /**
   * Initial RISC-V vectored exception/interrupt handlers.
   *
   * After reset, all interrupts are disabled. Only exceptions (interrupt 0) and
   * non-maskable interrupts (interrupt 31) are possible. For simplicity,
   * however, we just set all interrupt handlers to the same exception handler.
   *
   * Since the C runtime is not initialized immediately after reset, the initial
   * interrupt vector must only call functions written in assembly. Once the C
   * runtime is intialized, the interrupt vector should be replaced.
   *
   * If the hardware is operating correctly, the assembly interrupt handlers
   * should never be called.
   *
   * Note that the Ibex reset handler (entry point) immediately follows this
   * interrupt vector and can be thought of as an extra entry.
   *
   * More information about Ibex's interrupts can be found here:
   *   https://ibex-core.readthedocs.io/en/latest/03_reference/exception_interrupts.html
   */
  .section .vectors, "ax"
  .balignl 256, UNIMP
  .global _rom_interrupt_vector_asm
  .type _rom_interrupt_vector_asm, @function
_rom_interrupt_vector_asm:
  // Each jump instruction must be exactly 4 bytes in order to ensure that the
  // entries are properly located.
  .rept 32
  j _asm_exception_handler
  .endr

  // Ibex Reset Handler:
  j _rom_start_boot
  .size _rom_interrupt_vector_asm, .-_rom_interrupt_vector_asm

// -----------------------------------------------------------------------------

  /**
   * Post C runtime initialization RISC-V vectored exception/interrupt handlers.
   */
  .balignl 256, UNIMP
  .global _rom_interrupt_vector_c
  .type _rom_interrupt_vector_c, @function
_rom_interrupt_vector_c:
  // Entry 0: exception handler.
  j flash_exception_handler

  // Entries 1-30: interrupt handlers.
  .rept 30
  j rom_interrupt_handler
  .endr

  // Entry 31: non-maskable interrupt handler.
  j rom_nmi_handler
  .size _rom_interrupt_vector_c, .-_rom_interrupt_vector_c

  // Pop ROM interrupt vector options.
  //
  // Re-enable compressed instructions, linker relaxation.
  .option pop

  /**
   * ROM shadow stack.
   */
  .section .bss
  .balignl 4
  .global _rom_shadow_stack
  .type _rom_shadow_stack, @object
_rom_shadow_stack:
  .zero 256 * 4
  .size _rom_shadow_stack, .-_rom_shadow_stack

// -----------------------------------------------------------------------------

/**
 * ROM runtime initialization code.
 */

  // NOTE: The "ax" flag below is necessary to ensure that this section
  // is allocated executable space in ROM by the linker.
  .section .crt, "ax"

  // Linker relaxations are disabled until `gp` is set below, because otherwise
  // some sequences may be turned into `gp`-relative sequences, which is
  // incorrect when `gp` is not initialized.
  .option push
  .option norelax

  /**
   * Entry point after reset.
   */
  .balignl 4, UNIMP
  .global _rom_start_boot
  .type _rom_start_boot, @function
_rom_start_boot:
  // Set up the global pointer and re-enable linker relaxations.
  la gp, __global_pointer$
  .option pop

  // Initialize the pre-C coverage counter.
  // It's no-op when coverage mode is not enabled.
  COVERAGE_ASM_INIT()
  COVERAGE_ASM_TRANSPORT_INIT()


  // PRAGMA_COVERAGE: autogen start

LABEL_FOR_TEST(kRomStartBootMaybeHalt)
  // Check if we should halt here.
  COVERAGE_ASM_AUTOGEN_MARK(t6,0)
  li   a0, (TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR + \
            OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET)
  lw   t0, OTP_CTRL_PARAM_CREATOR_SW_CFG_ROM_EXEC_EN_OFFSET(a0)
  bnez t0, .L_exec_en
LABEL_FOR_TEST(kRomStartBootHalted)
.L_halt_loop:
  COVERAGE_ASM_AUTOGEN_MARK(t6,1)
  wfi
  j .L_halt_loop

LABEL_FOR_TEST(kRomStartBootExecEn)
.L_exec_en:
  // Enable NMIs from the watchdog timer.
  COVERAGE_ASM_AUTOGEN_MARK(t6,2)
  li t0, TOP_EARLGREY_RV_CORE_IBEX_CFG_BASE_ADDR
  li t1, (1 << RV_CORE_IBEX_NMI_ENABLE_WDOG_EN_BIT)
  sw t1, RV_CORE_IBEX_NMI_ENABLE_REG_OFFSET(t0)

  // Configure the power manager to enable resets.
  // Note: this enables all types of reset request for simplicity.
  li t0, TOP_EARLGREY_PWRMGR_AON_BASE_ADDR
  li t1, -1
  sw t1, PWRMGR_RESET_EN_REG_OFFSET(t0)

  // Trigger a power manager configuration synchronization.
  li t1, (1 << PWRMGR_CFG_CDC_SYNC_SYNC_BIT)
  sw t1, PWRMGR_CFG_CDC_SYNC_REG_OFFSET(t0)

  // In case of waking from low power, with AON IP state intact,
  // skip watchdog configuration.
  li a0, TOP_EARLGREY_RSTMGR_AON_BASE_ADDR
  lw t0, RSTMGR_RESET_INFO_REG_OFFSET(a0)
  li t1, (1 << RSTMGR_RESET_INFO_LOW_POWER_EXIT_BIT)
  beq t0, t1, .L_skip_watchdog_init

  // Configure the watchdog's bark and bite thresholds.
  COVERAGE_ASM_AUTOGEN_MARK(t6,3)
  li t0, TOP_EARLGREY_AON_TIMER_AON_BASE_ADDR
  li t1, WDOG_BARK_THOLD
  sw t1, AON_TIMER_WDOG_BARK_THOLD_REG_OFFSET(t0)
  li t1, WDOG_BITE_THOLD
LABEL_FOR_TEST(kRomStartStoreT1ToBiteThold)
  sw t1, AON_TIMER_WDOG_BITE_THOLD_REG_OFFSET(t0)

  // Enable the watchdog timer.
  li t1, (1 << AON_TIMER_WDOG_CTRL_ENABLE_BIT)
  sw t1, AON_TIMER_WDOG_CTRL_REG_OFFSET(t0)
.L_skip_watchdog_init:

  // Configure rstmgr alert and cpu info collection.
  COVERAGE_ASM_AUTOGEN_MARK(t6,4)
  li   a0, (TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR + \
            OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET)
  lw   t0, OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_RSTMGR_INFO_EN_OFFSET(a0)
  li   t1, HARDENED_BYTE_BOOL_TRUE
  li   a0, TOP_EARLGREY_RSTMGR_AON_BASE_ADDR
  // Enable alert info collection if enabled in OTP.
  andi t2, t0, 0xff
  bne  t2, t1, .L_skip_rstmgr_alert_info_en
  COVERAGE_ASM_AUTOGEN_MARK(t6,5)
  li   t2, (1 << RSTMGR_ALERT_INFO_CTRL_EN_BIT)
  sw   t2,  RSTMGR_ALERT_INFO_CTRL_REG_OFFSET(a0)
.L_skip_rstmgr_alert_info_en:
  // Enable cpu info collection if enabled in OTP.
  COVERAGE_ASM_AUTOGEN_MARK(t6,6)
  srli t0, t0, 8
  andi t2, t0, 0xff
  bne  t2, t1, .L_skip_rstmgr_cpu_info_en
  COVERAGE_ASM_AUTOGEN_MARK(t6,7)
  li   t2, (1 << RSTMGR_CPU_INFO_CTRL_EN_BIT)
  sw   t2,  RSTMGR_CPU_INFO_CTRL_REG_OFFSET(a0)
.L_skip_rstmgr_cpu_info_en:

LABEL_FOR_TEST(kRomStartWatchdogEnabled)
  // Clear all the machine-defined interrupts, `MEIE`, `MTIE`, and `MSIE` fields
  // of `mie`.
  COVERAGE_ASM_AUTOGEN_MARK(t6,8)
  li   t0, 0x00000888
  csrc mie, t0

  // Check if AST initialization should be skipped.
  //
  // The phases of the AST configuration map (ast_trim.h) are applied here,
  // because they must be in place before `entropy_src` is enabled below.
  // `ast_trim_apply()` in `rom_init()` later compares every field with OTP,
  // registers the written registers with sec_mmio, applies the patch entries
  // and writes REGAL.
  li   a0, (TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR + \
            OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET)
  lw   t0, OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_INIT_EN_OFFSET(a0)
  li   t1, MULTIBIT_ASM_BOOL4_TRUE
  bne  t0, t1, .L_ast_init_end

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
  COVERAGE_ASM_AUTOGEN_MARK(t6,9)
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
  COVERAGE_ASM_AUTOGEN_MARK(t6,10)
  lw   a6, 0(a3)
  andi a7, a6, AST_TRIM_PHASE_END_MASK
  slli a7, a7, 2
  add  a7, a7, t5
.L_ast_reg:
  COVERAGE_ASM_AUTOGEN_MARK(t6,11)
  lw   t0, 0(a2)
  andi s0, t0, AST_TRIM_FIELD_REG_MASK
  slli s1, s0, 2
  add  s1, s1, a1
  lw   t2, 0(s1)
.L_ast_field:
  // Skip the field if its group is not valid.
  COVERAGE_ASM_AUTOGEN_MARK(t6,12)
  srli t1, t0, AST_TRIM_FIELD_GROUP_SHIFT
  srl  t1, a4, t1
  andi t1, t1, 1
  beqz t1, .L_ast_field_next
  // t1 = OTP word >> src_lsb.
  COVERAGE_ASM_AUTOGEN_MARK(t6,13)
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
  COVERAGE_ASM_AUTOGEN_MARK(t6,14)
  addi a2, a2, 4
  bgeu a2, a7, .L_ast_reg_write
  COVERAGE_ASM_AUTOGEN_MARK(t6,15)
  lw   t0, 0(a2)
  andi t1, t0, AST_TRIM_FIELD_REG_MASK
  beq  t1, s0, .L_ast_field
.L_ast_reg_write:
  COVERAGE_ASM_AUTOGEN_MARK(t6,16)
  sw   t2, 0(s1)
  bltu a2, a7, .L_ast_reg

  // Wait for the phase to settle.
  COVERAGE_ASM_AUTOGEN_MARK(t6,17)
  srli t0, a6, AST_TRIM_PHASE_SETTLE_SHIFT
  csrw mcycle, zero
.L_ast_settle:
  COVERAGE_ASM_AUTOGEN_MARK(t6,18)
  csrr t1, mcycle
  bltu t1, t0, .L_ast_settle

  // Enable the jittery clock after this phase if required.
  COVERAGE_ASM_AUTOGEN_MARK(t6,19)
  andi t0, a6, (1 << AST_TRIM_PHASE_JITTER_BIT)
  beqz t0, .L_ast_phase_next
  COVERAGE_ASM_AUTOGEN_MARK(t6,20)
  lw   t0, (OTP_CTRL_PARAM_CREATOR_SW_CFG_JITTER_EN_OFFSET - \
            OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET)(a0)
  li   t1, MULTIBIT_ASM_BOOL4_FALSE
  beq  t0, t1, .L_ast_phase_next
  COVERAGE_ASM_AUTOGEN_MARK(t6,21)
  li   t0, TOP_EARLGREY_CLKMGR_AON_BASE_ADDR
  li   t1, MULTIBIT_ASM_BOOL4_TRUE
  sw   t1, CLKMGR_JITTER_ENABLE_REG_OFFSET(t0)
#ifdef CLKMGR_JITTER_REGWEN_REG_OFFSET
  sw   zero, CLKMGR_JITTER_REGWEN_REG_OFFSET(t0)
#endif
.L_ast_phase_next:
  COVERAGE_ASM_AUTOGEN_MARK(t6,22)
  addi a3, a3, 4
  bltu a3, a5, .L_ast_phase

.L_ast_init_end:
  // Check if we are trying to transition to RMA. If so, busy loop for
  // CREATOR_SW_CFG_RMA_SPIN_CYCLES to let the transition start and continue
  // looping while lc_ctrl is not ready. Reset if the CPU is still executing at
  // the end.
  COVERAGE_ASM_AUTOGEN_MARK(t6,23)
  li   a0, (TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR + \
            OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET)
  lw   t0, OTP_CTRL_PARAM_CREATOR_SW_CFG_RMA_SPIN_EN_OFFSET(a0)
  li   t6, HARDENED_BOOL_TRUE
  bne  t0, t6, .L_rma_spin_skip

  COVERAGE_ASM_AUTOGEN_MARK(t6,24)
  li   a1, (TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR + \
            OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET)
  lw   t1, OTP_CTRL_PARAM_CREATOR_SW_CFG_RMA_SPIN_EN_OFFSET(a1)
  beq  t1, t6, .L_rma_spin_check_straps
  COVERAGE_ASM_AUTOGEN_MARK(t6,25)
  unimp
  unimp
  unimp
  unimp

.L_rma_spin_check_straps:
  // Configure strap pins.
  //
  // | GPIO Pin:        | 24             | 23             | 22               |
  // |                  | (SW_STRAP_2)   | (SW_STRAP_1)   | (SW_STRAP_0)     |
  // |------------------+----------------+----------------+------------------|
  // | RMA Entry Value: | Strong pull-up | Strong pull-up | Strong pull-down |
  // |------------------+----------------+----------------+------------------|
  // | Configuration:   | Input          | Input          | Input            |
  // |                  | Pull-down      | Pull-down      | Pull-up          |
  COVERAGE_ASM_AUTOGEN_MARK(t6,26)
  li   a0, (TOP_EARLGREY_PINMUX_AON_BASE_ADDR + \
            PINMUX_MIO_PAD_ATTR_0_REG_OFFSET)
  li   t0, (1 << PINMUX_MIO_PAD_ATTR_0_PULL_EN_0_BIT) | \
           (1 << PINMUX_MIO_PAD_ATTR_0_PULL_SELECT_0_BIT)
  sw   t0, (SW_STRAP_0_PAD * 4)(a0)
  li   t0, (1 << PINMUX_MIO_PAD_ATTR_0_PULL_EN_0_BIT)
  sw   t0, (SW_STRAP_1_PAD * 4)(a0)
  sw   t0, (SW_STRAP_2_PAD * 4)(a0)
  li   a0, (TOP_EARLGREY_PINMUX_AON_BASE_ADDR + \
            PINMUX_MIO_PERIPH_INSEL_0_REG_OFFSET)
  li   t0, SW_STRAP_0_INSEL
  sw   t0, (SW_STRAP_0_PERIPH * 4)(a0)
  li   t0, SW_STRAP_1_INSEL
  sw   t0, (SW_STRAP_1_PERIPH * 4)(a0)
  li   t0, SW_STRAP_2_INSEL
  sw   t0, (SW_STRAP_2_PERIPH * 4)(a0)

  // Spin for a minimum of 5us worth of cycles (assuming 100MHz clock), while we
  // wait for the RMA strap pull enables to propagate to the physical pads.
  // Since this is a wait loop, disable the watchdog.
  csrw mcycle, zero
  li   t0, PINMUX_PAD_ATTR_PROP_CYCLES
.L_rma_strap_pu_spin_cycles_loop:
  COVERAGE_ASM_AUTOGEN_MARK(t6,27)
  csrr t1, mcycle
  bltu t1, t0, .L_rma_strap_pu_spin_cycles_loop

  // Read the strap GPIOs and check their value.
  COVERAGE_ASM_AUTOGEN_MARK(t6,28)
  li   a0, TOP_EARLGREY_GPIO_BASE_ADDR
  lw   t0, GPIO_DATA_IN_REG_OFFSET(a0)
  li   t5, SW_STRAP_MASK
  and  t0, t0, t5
  li   t4, (HARDENED_BOOL_TRUE ^ SW_STRAP_RMA_ENTRY)
  xor  t0, t0, t4
  bne  t0, t6, .L_rma_spin_skip

  // Double-check the GPIO strap value.
  COVERAGE_ASM_AUTOGEN_MARK(t6,29)
  li   t6, HARDENED_BOOL_TRUE
  li   a1, TOP_EARLGREY_GPIO_BASE_ADDR
  lw   t1, GPIO_DATA_IN_REG_OFFSET(a1)
  and  t1, t1, t5
  xor  t1, t1, t4
  beq  t1, t6, .L_rma_spin_init
  COVERAGE_ASM_AUTOGEN_MARK(t6,30)
  unimp
  unimp
  unimp
  unimp

  // Spin for the OTP-specified number of cycles while we wait for
  // the lifecycle transition request on JTAG.  Since this is a wait
  // loop, disable the watchdog.
.L_rma_spin_init:
  COVERAGE_ASM_AUTOGEN_MARK(t6,31)
  csrw mcycle, zero
  li   a0, TOP_EARLGREY_AON_TIMER_AON_BASE_ADDR
  sw   zero, AON_TIMER_WDOG_CTRL_REG_OFFSET(a0)
.L_rma_spin_cycles_loop:
  COVERAGE_ASM_AUTOGEN_MARK(t6,32)
  li   a0, (TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR + \
            OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET)
  lw   t0, OTP_CTRL_PARAM_CREATOR_SW_CFG_RMA_SPIN_CYCLES_OFFSET(a0)
  csrr t1, mcycle
  bltu t1, t0, .L_rma_spin_cycles_loop
.L_rma_spin_lc_ctrl_loop:
  COVERAGE_ASM_AUTOGEN_MARK(t6,33)
  li   a0, TOP_EARLGREY_LC_CTRL_BASE_ADDR
  lw   t0, LC_CTRL_STATUS_REG_OFFSET(a0)
  andi t0, t0, (1 << LC_CTRL_STATUS_READY_BIT)
  beqz t0, .L_rma_spin_lc_ctrl_loop
  COVERAGE_ASM_AUTOGEN_MARK(t6,34)
  unimp
  unimp
  unimp
  unimp

.L_rma_spin_skip:
  // Label to jump to after the spin cycles
  LABEL_FOR_TEST(kRomStartRmaSpinSkip)
  // Skip the `entropy_src` health checks configuration if the
  // `RNG_HEALTH_CONFIG_DIGEST` is not programmed. The default digest value is
  // 0 given that it is stored in a software OTP partition.
  COVERAGE_ASM_AUTOGEN_MARK(t6,35)
  li   a0, (TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR + \
            OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET)
  lw t0, OTP_CTRL_PARAM_CREATOR_SW_CFG_RNG_HEALTH_CONFIG_DIGEST_OFFSET(a0)
  beqz t0, .L_entropy_enable

  // Copy the entropy source health checks configuration thresholds from OTP.
  COVERAGE_ASM_AUTOGEN_MARK(t6,36)
  li   a0, (TOP_EARLGREY_ENTROPY_SRC_BASE_ADDR + \
            ENTROPY_SRC_REPCNT_THRESHOLDS_REG_OFFSET)
  li   a1, (TOP_EARLGREY_ENTROPY_SRC_BASE_ADDR + \
            ENTROPY_SRC_EXTHT_LO_THRESHOLDS_REG_OFFSET + 4)
  li   a2, (TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR + \
            OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET + \
            OTP_CTRL_PARAM_CREATOR_SW_CFG_RNG_REPCNT_THRESHOLDS_OFFSET)
  call crt_section_copy

  // Configure the entropy source health alert threshold.
  COVERAGE_ASM_AUTOGEN_MARK(t6,37)
  li a0, TOP_EARLGREY_ENTROPY_SRC_BASE_ADDR
  li a1, (TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR + \
            OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET)
  lw t1, OTP_CTRL_PARAM_CREATOR_SW_CFG_RNG_ALERT_THRESHOLD_OFFSET(a1)
  sw t1, ENTROPY_SRC_ALERT_THRESHOLD_REG_OFFSET(a0)

.L_entropy_enable:
  // The following sequence enables the minimum level of entropy required to
  // initialize memory scrambling, as well as the entropy distribution network.
  COVERAGE_ASM_AUTOGEN_MARK(t6,38)
  li a0, TOP_EARLGREY_ENTROPY_SRC_BASE_ADDR

  // CONF.RNG_FIPS drives the noise source `rng_fips` input:
  // - AST_INIT_EN not kMultiBitBool4True: kMultiBitBool4False, as without the
  //   AST configuration.
  // - Otherwise, if group AST_TRIM_RNG_FIPS_GROUP is valid in the group valid
  //   word, the AST_TRIM_RNG_FIPS_* field of AST_CFG selects the value:
  //   kMultiBitBool4True selects kMultiBitBool4True, any other value
  //   kMultiBitBool4False.
  // - Otherwise AST_TRIM_RNG_FIPS_DEFAULT from the AST configuration map.
  // The selection is computed without branches so the coverage marks are
  // unchanged; t1 ends up as the mask that flips the RNG_FIPS field from
  // kMultiBitBool4False to the selected value.
#if ((MULTIBIT_ASM_BOOL4_TRUE ^ 0xf) != MULTIBIT_ASM_BOOL4_FALSE)
#error "kMultiBitBool4False must be the bitwise inverse of kMultiBitBool4True"
#endif
#if AST_TRIM_RNG_FIPS_DEFAULT != MULTIBIT_ASM_BOOL4_TRUE
#if AST_TRIM_RNG_FIPS_DEFAULT != MULTIBIT_ASM_BOOL4_FALSE
#error "AST_TRIM_RNG_FIPS_DEFAULT must be a valid multi-bit boolean"
#endif
#endif
  li   a1, (TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR + \
            OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET)
  lw   t1, OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_INIT_EN_OFFSET(a1)
  li   t2, MULTIBIT_ASM_BOOL4_TRUE
  xor  t1, t1, t2
  // t1: 1 if AST_INIT_EN is kMultiBitBool4True.
  seqz t1, t1
  li   a1, (TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR + \
            OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET + \
            OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET)
  // t2: bit 0 is the group valid bit; the other bits are cleared below.
  lw   t2, (AST_TRIM_GROUP_VALID_WORD * 4)(a1)
  srli t2, t2, AST_TRIM_RNG_FIPS_GROUP
  lw   t3, (AST_TRIM_RNG_FIPS_OTP_WORD * 4)(a1)
  srli t3, t3, AST_TRIM_RNG_FIPS_SRC_LSB
  andi t3, t3, AST_TRIM_RNG_FIPS_MASK
  xori t3, t3, MULTIBIT_ASM_BOOL4_TRUE
  seqz t3, t3
  // t3: 1 if the group is valid and the field is kMultiBitBool4True.
  and  t3, t3, t2
#if AST_TRIM_RNG_FIPS_DEFAULT == MULTIBIT_ASM_BOOL4_TRUE
  // Or the group is not valid and the default is kMultiBitBool4True.
  xori t2, t2, 1
  or   t3, t3, t2
#endif
  // t1: 1 if kMultiBitBool4True is selected (bit 0 only).
  and  t1, t1, t3
  neg  t1, t1
  andi t1, t1, 0xf
  slli t1, t1, ENTROPY_SRC_CONF_RNG_FIPS_OFFSET

  // Note for BOOT_ROM initialization the FIPS_ENABLE bit is set to kMultiBitBool4False
  // to prevent the release of FIPS entropy until all the thresholds are set.
  li t0, (MULTIBIT_ASM_BOOL4_FALSE << ENTROPY_SRC_CONF_FIPS_ENABLE_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_FALSE << ENTROPY_SRC_CONF_ENTROPY_DATA_REG_ENABLE_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_FALSE << ENTROPY_SRC_CONF_FIPS_FLAG_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_FALSE << ENTROPY_SRC_CONF_RNG_FIPS_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_FALSE << ENTROPY_SRC_CONF_THRESHOLD_SCOPE_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_FALSE << ENTROPY_SRC_CONF_RNG_BIT_ENABLE_OFFSET)
  xor t0, t0, t1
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

  // Scramble and initialize main memory (main SRAM).
  // Memory accesses will stall until initialization is complete.
  // Set `SRAM_KEY_RENEW_EN` OTP item to `HARDENED_BOOL_FALSE` to disable and
  // any other value to enable.
  COVERAGE_ASM_BACKUP_COUNTERS(s10, s11)
  li   a0, (TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR + \
            OTP_CTRL_SW_CFG_WINDOW_REG_OFFSET)
  lw   t2, OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_SRAM_READBACK_EN_OFFSET(a0)
  lw   t0, OTP_CTRL_PARAM_CREATOR_SW_CFG_SRAM_KEY_RENEW_EN_OFFSET(a0)
  li   t1, HARDENED_BOOL_FALSE
  beq t0, t1, .L_sram_key_renew_skip
  COVERAGE_ASM_AUTOGEN_MARK(t6,39)
  COVERAGE_ASM_BACKUP_COUNTERS(s10, s11)
  li a0, TOP_EARLGREY_SRAM_CTRL_MAIN_REGS_BASE_ADDR
  li a1, (1 << SRAM_CTRL_CTRL_RENEW_SCR_KEY_BIT) | (1 << SRAM_CTRL_CTRL_INIT_BIT)
  sw a1, SRAM_CTRL_CTRL_REG_OFFSET(a0)
.L_sram_key_renew_skip:
  // Depending on OTP, enable the SRAM readback feature.
  sw   t2, SRAM_CTRL_READBACK_REG_OFFSET(a0)

  // Re-initialize coverage counters after scramble
  COVERAGE_ASM_INIT()
  COVERAGE_ASM_RESTORE_COUNTERS(s10, s11)
  COVERAGE_ASM_MANUAL_MARK(t6,40)

  /**
   * Clean Device State Part 1 (Please refer to `boot.md` section "Cleaning Device
   * State").
   */

  // Zero all writable registers except for `gp` (`x3`) since it's already initialized.
  li x1,  0x0
  li x2,  0x0
  li x4,  0x0
  li x5,  0x0
  li x6,  0x0
  li x7,  0x0
  li x8,  0x0
  li x9,  0x0
  li x10, 0x0
  li x11, 0x0
  li x12, 0x0
  li x13, 0x0
  li x14, 0x0
  li x15, 0x0
  li x16, 0x0
  li x17, 0x0
  li x18, 0x0
  li x19, 0x0
  li x20, 0x0
  li x21, 0x0
  li x22, 0x0
  li x23, 0x0
  li x24, 0x0
  li x25, 0x0
  li x26, 0x0
  li x27, 0x0
  li x28, 0x0
  li x29, 0x0
  li x30, 0x0
  li x31, 0x0

  // Must be called prior to any Main RAM access.
  call rom_epmp_init

  /**
   * Setup C Runtime
   */

  // Initialize the `.bss` section.
  COVERAGE_ASM_AUTOGEN_MARK(t6,41)
  la   a0, _bss_start
  la   a1, _bss_end
  call crt_section_clear

  // Set up stack pointer.
  //
  // In RISC-V, the stack grows downwards, so we load the address of the highest
  // word in the stack into sp.
  //
  // If an exception fires, the handler is conventionally only allowed to clobber
  // memory at addresses below `sp`.
  COVERAGE_ASM_AUTOGEN_MARK(t6,42)
  la sp, _stack_end

  // PRAGMA_COVERAGE: skip start
#ifdef STACK_UTILIZATION_CHECK
  // Fill the stack with a known pattern
  // We configure a No-Access ePMP NA4 region at stack_start as a
  // stack guard.  We cannot access that word, so start filling
  // after the stack guard.
.L_stack_clear:
  la   a0, _stack_start + 4
  li   a1, STACK_UTILIZATION_FREE_PATTERN
.L_stack_clear_loop:
  sw   a1, 0(a0)
  addi a0, a0, 4
  bltu a0, sp, .L_stack_clear_loop
#endif
  // PRAGMA_COVERAGE: skip stop

  // Set up shadow stack pointer.
  //
  // The shadow stack, unlike the regular stack, grows upwards.
  la x18, _rom_shadow_stack


  // Set exception/interrupt handlers.
  //
  // Now that the C runtime is initialized it is safe to use C functions as
  // exception/interrupt handlers.
  //
  // Note: the increment just sets the low bits to 0b01 which is the vectored
  // mode setting.
  la   t0, (_rom_interrupt_vector_c + 1)
  csrw mtvec, t0

  /**
   * Jump to C Code
   */
  tail rom_main
  unimp
  unimp
  unimp
  unimp
  .size _rom_start_boot, .-_rom_start_boot
