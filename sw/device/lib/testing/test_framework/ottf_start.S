// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/coverage/api_asm.h"

#if defined(__CHERIOT__)
#include "sw/device/lib/base/multibits_asm.h"
#include "hw/top/rv_core_ibex_regs.h"  // Generated.
#include "hw/top/sram_ctrl_regs.h"     // Generated.
#include "hw/top/top_memory.h"         // Generated.
#endif  // defined(__CHERIOT__)

#if defined(__CHERIOT__)
.macro LA reg, symbol
    lui \reg, %hi(\symbol)
    addi \reg, \reg, %lo(\symbol)
.endm
#define CALL ccall
#define TAIL ctail
#else
#define LA   la
#define CALL call
#define TAIL tail
#endif  // defined(__CHERIOT__)

// -----------------------------------------------------------------------------

/**
 * OTTF runtime initialization code.
 */

  /**
   * NOTE: The "ax" flag below is necessary to ensure that this section
   * is allocated executable space in ROM by the linker.
   */
  .section .crt, "ax"

  /**
   * Entry point.
   *
   * This symbol is jumped to from the test ROM or ROM using the
   * `entry_point` field of the manifest.
   */
  .balign 4
  .global _ottf_start
  .type _ottf_start, @function
_ottf_start:

#if defined(__CHERIOT__)
  /**
   * Switch into CHERIoT mode, and initialise and scramble the meta SRAM,
   * which stores the tags of capabilities in SRAM.
   */
  li a0, TOP_RV_CORE_IBEX_CFG_BASE_ADDR
  li a1, MULTIBIT_ASM_BOOL4_TRUE
  sw a1, RV_CORE_IBEX_CHERIOT_ENA_REG_OFFSET(a0)
  li a1, MULTIBIT_ASM_BOOL4_FALSE
  sw a1, RV_CORE_IBEX_CHERIOT_ENA_BAR_REG_OFFSET(a0)
  li a1, MULTIBIT_ASM_BOOL4_TRUE
  sw a1, RV_CORE_IBEX_CHERIOT_LOCK_REG_OFFSET(a0)

  cspecialr cs0, mtdc

  li        a1, TOP_SRAM_CTRL_META_REGS_BASE_ADDR
  csetaddr  ca1, cs0, a1
  csetbounds ca1, ca1, TOP_SRAM_CTRL_META_REGS_SIZE_BYTES
  li        a2, ((1 << SRAM_CTRL_CTRL_RENEW_SCR_KEY_BIT) | (1 << SRAM_CTRL_CTRL_INIT_BIT))
  sw        a2, SRAM_CTRL_CTRL_REG_OFFSET(a1)
.L_meta_init_wait:
  lw        a2, SRAM_CTRL_STATUS_REG_OFFSET(a1)
  andi      a2, a2, (1 << SRAM_CTRL_STATUS_INIT_DONE_BIT)
  beqz      a2, .L_meta_init_wait
#endif  // defined(__CHERIOT__)

#if !defined(__CHERIOT__)
  /**
   * Set up the global pointer `gp`.
   *
   * Linker relaxations are disabled until the global pointer is setup below,
   * because otherwise some sequences may be turned into `gp`-relative
   * sequences, which is incorrect when `gp` is not initialized.
   */
  .option push
  .option norelax
  LA gp, __global_pointer$
  .option pop
#else
  /**
   * Set up the global capability `cgp`.
   *
   * This points to the middle of the combined `.data`+`.bss` section.
   */
  LA              a0, _data_start
  LA              a1, _globals_size
  li              t0, ~(__CHERI_CAP_PERMISSION_PERMIT_STORE_LOCAL__)
  candperm        cgp, cs0, t0
  csetaddr        cgp, cgp, a0
  csetboundsexact cgp, cgp, a1
  srli            a1, a1, 1
  cincoffset      cgp, cgp, a1
#endif  // !defined(__CHERIOT__)

  /**
   * Set up the stack pointer.
   *
   * In RISC-V, the stack grows downwards, so we load the address of the highest
   * word in the stack into `sp`.
   *
   * If an exception fires, the handler is conventionaly only allowed to clobber
   * memory at addresses below `sp`.
   */
#if !defined(__CHERIOT__)
  LA sp, _stack_end
#else
  /**
   * Set up the stack capability.
   *
   * The stack still grows downwards as in integer RISC-V, so `csp` is created
   * with bounds [`_stack_start`, `_stack_start`+`_stack_size`) and the address
   * is incremented by `_stack_size` to start from the top.
   */
  cspecialr  csp, mtdc
  LA         a0, _stack_start
  LA         a1, _stack_size
  csetaddr   csp, csp, a0
  li         t0, ~(__CHERI_CAP_PERMISSION_GLOBAL__)
  candperm   csp, csp, t0
  csetbounds csp, csp, a1
  cincoffset csp, csp, a1
#endif  // !defined(__CHERIOT__)

#if !defined(__CHERIOT__)
  /**
   * Set interrupt/exception handler.
   *
   * In RV32 mode, Ibex only supports vectored mode in `mtvec`.
   * `_ottf_interrupt_vector` is an interrupt vector table, and the lowest two
   * bits written to `mtvec` should be `0b01` to use vectored interrupts.
   */
  LA   t0, (_ottf_interrupt_vector + 1)
  csrw mtvec, t0
#else
  /**
   * CHERIoT only defines direct mode in `mtcc`.
   * `_ottf_interrupt_vector_cheriot` is the common entrypoint for
   * exceptions and interrupts.
   */
  cspecialr ct0, mtcc
  LA        t1, _ottf_interrupt_vector_cheriot
  csetaddr  ct0, ct0, t1
  cspecialw mtcc, ct0
#endif  // !defined(__CHERIOT__)

  /**
   * Setup C Runtime
   */

  /**
   * Initialize the `.data` section in RAM from Flash.
   */
  LA a0, _data_start
  LA a1, _data_end
  LA a2, _data_init_start
  CALL crt_section_copy

  /**
   * Initialize the `.bss` section.
   *
   * We do this despite zeroing all of SRAM above, so that we still zero `.bss`
   * once we've enabled SRAM scrambling.
   */
  LA a0, _bss_start
  LA a1, _bss_end
  CALL crt_section_clear

#if !defined(__CHERIOT__)
  /**
   * TODO: Coverage asm for CHERIoT.
   */
  COVERAGE_ASM_INIT()
#endif  // !defined(__CHERIOT__)

#if defined(__CHERIOT__)
  /**
   * In CHERIoT mode, perform capability relocation.
   * This is a CHERIoT/CHERI-only runtime step
   * which initialises global capabilities.
   */
  LA a0, __cap_relocs_start
  LA a1, __cap_relocs_end
  CALL crt_cap_relocs

  /**
   * In CHERIoT mode, save the root/infinite
   * memory capability for use by C code.
   */
  CALL crt_save_infinite_cap
#endif  // defined(__CHERIOT__)

 /**
  * Jump into the OTTF C entry point.
  */
  TAIL _ottf_main

  .size _ottf_start, .-_ottf_start
