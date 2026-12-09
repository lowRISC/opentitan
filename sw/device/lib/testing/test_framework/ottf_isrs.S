// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/testing/test_framework/ottf_macros.h"
#include "sw/device/lib/testing/test_framework/ottf_trapframe.h"

// -----------------------------------------------------------------------------

/**
 * OTTF Interrupt Vector.
 */
  .section .vectors, "ax"
  .option push
  .balign 256
  .global _ottf_interrupt_vector
  .type _ottf_interrupt_vector, @function

  // Disable RISC-V instruction compression: we need all instructions to
  // be exactly word wide in the interrupt vector.
  .option norvc

  // Disable RISC-V linker relaxation, as it can compress instructions at
  // link-time, which we also really don't want.
  .option norelax

_ottf_interrupt_vector:
  /**
   * `_ottf_interrupt_vector` is an ibex-compatible interrupt vector for RV32.
   *
   * Interrupt vectors in Ibex have 32 4-byte entries for 32 possible interrupts.
   * The vector must be 256-byte aligned, as Ibex's vectoring mechanism requires
   * that.
   *
   * Only the following will be used by Ibex:
   * - Exception Handler (Entry 0)
   * - Machine Software Interrupt Handler (Entry 3)
   * - Machine Timer Interrupt Handler (Entry 7)
   * - Machine External Interrupt Handler (Entry 11)
   * - Vendor Interrupt Handlers (Entries 16-31)
   *
   * More information about Ibex's interrupts can be found here:
   *   https://ibex-core.readthedocs.io/en/latest/03_reference/exception_interrupts.html
   */

  // RISC-V Standard (Vectored) Interrupt Handlers:

  // Exception and User Software Interrupt Handler.
  j handler_exception
  // Supervisor Software Interrupt Handler.
  unimp
  // Reserved.
  unimp
  // Machine Software Interrupt Handler.
  j handler_irq_software

  // User Timer Interrupt Handler.
  unimp
  // Supervisor Timer Interrupt Handler.
  unimp
  // Reserved.
  unimp
  // Machine Timer Interrupt Handler.
  j handler_irq_timer

  // User External Interrupt Handler.
  unimp
  // Supervisor External Interrupt Handler.
  unimp
  // Reserved.
  unimp
  // Machine External Interrupt Handler.
  j handler_irq_external

  // Reserved.
  unimp
  unimp
  unimp
  unimp

  // Vendor Interrupt Handlers:

  // On Ibex, interrupt IDs 16-30 are for "fast" interrupts.
  .rept 15
  unimp
  .endr

  // On Ibex, interrupt ID 31 is for non-maskable interrupts
  j handler_irq_internal

  // Set size so vector can be disassembled.
  .size _ottf_interrupt_vector, .-_ottf_interrupt_vector

  .option pop

// -----------------------------------------------------------------------------

  /**
   * Compute the MEPC that will be saved to the stack by the associated ISR
   * handler sub-routine below.
   *
   * This subroutine is only invoked for IRQs that are synchronous. Specifically,
   * this subroutine updates the ISR return address to point to the instruction
   * after the trapped instruction to prevent an endless interrupt cycle.
   *
   * Since we support the RISC-V compressed instructions extension, we need to
   * check if the two least significant bits of the instruction are
   * b11 (0x3), which means that the trapped instruction is not compressed,
   * i.e., the trapped instruction is 32bits = 4bytes. Otherwise, the trapped
   * instruction is 16bits = 2bytes.
   *
   * Before loading the instruction pointed to by the `mepc` we should check
   * whether the `mepc` address is invalid by checking the `mcause` register for
   * the `Instruction access fault` code (1u). If it is invalid, return the
   * unmodified `mpec`, as attempting to load an instruction at an invalid
   * address below will cause another exception.
   */
  .balign 4
  .type compute_mepc_on_synchronous_irq, @function
compute_mepc_on_synchronous_irq:
  csrr t0, mepc
  csrr t1, mcause
  li t2, 0x01
  bne t1, t2, .L_load_mepc
  ret
.L_load_mepc:
  lh t2, 0(t0)
  li t1, 0x3
  and t3, t2, t1
  beq t3, t1, .L_32bit_trap_instr
  addi t0, t0, OTTF_HALF_WORD_SIZE
  ret
.L_32bit_trap_instr:
  addi t0, t0, OTTF_WORD_SIZE
  ret
  .size compute_mepc_on_synchronous_irq, .-compute_mepc_on_synchronous_irq

// -----------------------------------------------------------------------------

  /**
   * Store stack pointer to current Task Control Block (TCB) ONLY if concurrency
   * is enabled for a given test, i.e., the test that triggers an IRQ is running
   * as a FreeRTOS task. This is because for bare-metal tests, the current
   * FreeRTOS TCB pointer (pxCurrentTCB) will be NULL, which will result in an
   * exception, if we attempt to perform a store to said address.
   */
  .balign 4
  .type save_current_sp_to_tcb, @function
save_current_sp_to_tcb:
  la t0, kOttfTestConfig
  lb t1, 0(t0)
  beqz t1, .L_skip_sp_save
  lw t2, pxCurrentTCB
  sw sp, 0(t2)
.L_skip_sp_save:
  ret
  .size save_current_sp_to_tcb, .-save_current_sp_to_tcb

// -----------------------------------------------------------------------------

  /**
   * Exception handler.
   */
  .balign 4
  .global handler_exception
  .type handler_exception, @function
handler_exception:
  // Save all registers to the stack.
  addi sp, sp, -OTTF_TRAPFRAME_SIZE
  sw   ra, OTTF_TRAPFRAME_OFFSET_RA(sp)
  sw   t0, OTTF_TRAPFRAME_OFFSET_T0(sp)
  sw   t1, OTTF_TRAPFRAME_OFFSET_T1(sp)
  sw   t2, OTTF_TRAPFRAME_OFFSET_T2(sp)
  sw   s0, OTTF_TRAPFRAME_OFFSET_S0(sp)
  sw   s1, OTTF_TRAPFRAME_OFFSET_S1(sp)
  sw   a0, OTTF_TRAPFRAME_OFFSET_A0(sp)
  sw   a1, OTTF_TRAPFRAME_OFFSET_A1(sp)
  sw   a2, OTTF_TRAPFRAME_OFFSET_A2(sp)
  sw   a3, OTTF_TRAPFRAME_OFFSET_A3(sp)
  sw   a4, OTTF_TRAPFRAME_OFFSET_A4(sp)
  sw   a5, OTTF_TRAPFRAME_OFFSET_A5(sp)
  sw   a6, OTTF_TRAPFRAME_OFFSET_A6(sp)
  sw   a7, OTTF_TRAPFRAME_OFFSET_A7(sp)
  sw   s2, OTTF_TRAPFRAME_OFFSET_S2(sp)
  sw   s3, OTTF_TRAPFRAME_OFFSET_S3(sp)
  sw   s4, OTTF_TRAPFRAME_OFFSET_S4(sp)
  sw   s5, OTTF_TRAPFRAME_OFFSET_S5(sp)
  sw   s6, OTTF_TRAPFRAME_OFFSET_S6(sp)
  sw   s7, OTTF_TRAPFRAME_OFFSET_S7(sp)
  sw   s8, OTTF_TRAPFRAME_OFFSET_S8(sp)
  sw   s9, OTTF_TRAPFRAME_OFFSET_S9(sp)
  sw  s10, OTTF_TRAPFRAME_OFFSET_S10(sp)
  sw  s11, OTTF_TRAPFRAME_OFFSET_S11(sp)
  sw   t3, OTTF_TRAPFRAME_OFFSET_T3(sp)
  sw   t4, OTTF_TRAPFRAME_OFFSET_T4(sp)
  sw   t5, OTTF_TRAPFRAME_OFFSET_T5(sp)
  sw   t6, OTTF_TRAPFRAME_OFFSET_T6(sp)

  // Save MSTATUS for the MPIE bit.
  csrr t0, mstatus
  sw t0, OTTF_TRAPFRAME_OFFSET_MSTATUS(sp)

  // Save MEPC to the stack after updating it to the next instruction (since
  // this is a synchronous IRQ).
  jal compute_mepc_on_synchronous_irq
  sw t0, OTTF_TRAPFRAME_OFFSET_MEPC(sp)

  // Store stack pointer to current TCB (only if concurrency is enabled, i.e.,
  // the test that triggers this is running as a FreeRTOS task).
  jal save_current_sp_to_tcb

  // Jump to the exception handler.
  mv a0, sp
  jal ottf_exception_handler

  // Return from ISR.
  j ottf_isr_exit
  .size handler_exception, .-handler_exception

// -----------------------------------------------------------------------------

  /**
   * Software IRQ handler.
   */
  .balign 4
  .global handler_irq_software
  .type handler_irq_software, @function
handler_irq_software:
  // Save all registers to the stack.
  addi sp, sp, -OTTF_TRAPFRAME_SIZE
  sw   ra, OTTF_TRAPFRAME_OFFSET_RA(sp)
  sw   t0, OTTF_TRAPFRAME_OFFSET_T0(sp)
  sw   t1, OTTF_TRAPFRAME_OFFSET_T1(sp)
  sw   t2, OTTF_TRAPFRAME_OFFSET_T2(sp)
  sw   s0, OTTF_TRAPFRAME_OFFSET_S0(sp)
  sw   s1, OTTF_TRAPFRAME_OFFSET_S1(sp)
  sw   a0, OTTF_TRAPFRAME_OFFSET_A0(sp)
  sw   a1, OTTF_TRAPFRAME_OFFSET_A1(sp)
  sw   a2, OTTF_TRAPFRAME_OFFSET_A2(sp)
  sw   a3, OTTF_TRAPFRAME_OFFSET_A3(sp)
  sw   a4, OTTF_TRAPFRAME_OFFSET_A4(sp)
  sw   a5, OTTF_TRAPFRAME_OFFSET_A5(sp)
  sw   a6, OTTF_TRAPFRAME_OFFSET_A6(sp)
  sw   a7, OTTF_TRAPFRAME_OFFSET_A7(sp)
  sw   s2, OTTF_TRAPFRAME_OFFSET_S2(sp)
  sw   s3, OTTF_TRAPFRAME_OFFSET_S3(sp)
  sw   s4, OTTF_TRAPFRAME_OFFSET_S4(sp)
  sw   s5, OTTF_TRAPFRAME_OFFSET_S5(sp)
  sw   s6, OTTF_TRAPFRAME_OFFSET_S6(sp)
  sw   s7, OTTF_TRAPFRAME_OFFSET_S7(sp)
  sw   s8, OTTF_TRAPFRAME_OFFSET_S8(sp)
  sw   s9, OTTF_TRAPFRAME_OFFSET_S9(sp)
  sw  s10, OTTF_TRAPFRAME_OFFSET_S10(sp)
  sw  s11, OTTF_TRAPFRAME_OFFSET_S11(sp)
  sw   t3, OTTF_TRAPFRAME_OFFSET_T3(sp)
  sw   t4, OTTF_TRAPFRAME_OFFSET_T4(sp)
  sw   t5, OTTF_TRAPFRAME_OFFSET_T5(sp)
  sw   t6, OTTF_TRAPFRAME_OFFSET_T6(sp)

  // Save MSTATUS for the MPIE bit.
  csrr t0, mstatus
  sw t0, OTTF_TRAPFRAME_OFFSET_MSTATUS(sp)

  // Save MEPC to the stack.
  // NOTE: this IRQ is asynchronous, therefore, we do not need to modify MEPC.
  csrr t0, mepc
  sw t0, OTTF_TRAPFRAME_OFFSET_MEPC(sp)

  // Store stack pointer to current TCB (only if concurrency is enabled, i.e.,
  // the test that triggers this is running as a FreeRTOS task).
  jal save_current_sp_to_tcb

  // Jump to the software ISR.
  mv a0, sp
  jal ottf_software_isr

  // Return from ISR.
  j ottf_isr_exit
  .size handler_irq_software, .-handler_irq_software

// -----------------------------------------------------------------------------

  /**
   * Timer IRQ handler.
   */
  .balign 4
  .global handler_irq_timer
  .type handler_irq_timer, @function
handler_irq_timer:
  // Save all registers to the stack.
  addi sp, sp, -OTTF_TRAPFRAME_SIZE
  sw   ra, OTTF_TRAPFRAME_OFFSET_RA(sp)
  sw   t0, OTTF_TRAPFRAME_OFFSET_T0(sp)
  sw   t1, OTTF_TRAPFRAME_OFFSET_T1(sp)
  sw   t2, OTTF_TRAPFRAME_OFFSET_T2(sp)
  sw   s0, OTTF_TRAPFRAME_OFFSET_S0(sp)
  sw   s1, OTTF_TRAPFRAME_OFFSET_S1(sp)
  sw   a0, OTTF_TRAPFRAME_OFFSET_A0(sp)
  sw   a1, OTTF_TRAPFRAME_OFFSET_A1(sp)
  sw   a2, OTTF_TRAPFRAME_OFFSET_A2(sp)
  sw   a3, OTTF_TRAPFRAME_OFFSET_A3(sp)
  sw   a4, OTTF_TRAPFRAME_OFFSET_A4(sp)
  sw   a5, OTTF_TRAPFRAME_OFFSET_A5(sp)
  sw   a6, OTTF_TRAPFRAME_OFFSET_A6(sp)
  sw   a7, OTTF_TRAPFRAME_OFFSET_A7(sp)
  sw   s2, OTTF_TRAPFRAME_OFFSET_S2(sp)
  sw   s3, OTTF_TRAPFRAME_OFFSET_S3(sp)
  sw   s4, OTTF_TRAPFRAME_OFFSET_S4(sp)
  sw   s5, OTTF_TRAPFRAME_OFFSET_S5(sp)
  sw   s6, OTTF_TRAPFRAME_OFFSET_S6(sp)
  sw   s7, OTTF_TRAPFRAME_OFFSET_S7(sp)
  sw   s8, OTTF_TRAPFRAME_OFFSET_S8(sp)
  sw   s9, OTTF_TRAPFRAME_OFFSET_S9(sp)
  sw  s10, OTTF_TRAPFRAME_OFFSET_S10(sp)
  sw  s11, OTTF_TRAPFRAME_OFFSET_S11(sp)
  sw   t3, OTTF_TRAPFRAME_OFFSET_T3(sp)
  sw   t4, OTTF_TRAPFRAME_OFFSET_T4(sp)
  sw   t5, OTTF_TRAPFRAME_OFFSET_T5(sp)
  sw   t6, OTTF_TRAPFRAME_OFFSET_T6(sp)

  // Save MSTATUS for the MPIE bit.
  csrr t0, mstatus
  sw t0, OTTF_TRAPFRAME_OFFSET_MSTATUS(sp)

  // Save MEPC to the stack.
  // NOTE: this IRQ is asynchronous, therefore, we do not need to modify MEPC.
  csrr t0, mepc
  sw t0, OTTF_TRAPFRAME_OFFSET_MEPC(sp)

  // Store stack pointer to current TCB (only if concurrency is enabled, i.e.,
  // the test that triggers this is running as a FreeRTOS task).
  jal save_current_sp_to_tcb

  // Jump to timer ISR.
  mv a0, sp
  jal ottf_timer_isr

  // Return from ISR.
  j ottf_isr_exit
  .size handler_irq_timer, .-handler_irq_timer

// -----------------------------------------------------------------------------

  /**
   * External IRQ handler.
   */
  .balign 4
  .global handler_irq_external
  .type handler_irq_external, @function
handler_irq_external:
  // Save all registers to the stack.
  addi sp, sp, -OTTF_TRAPFRAME_SIZE
  sw   ra, OTTF_TRAPFRAME_OFFSET_RA(sp)
  sw   t0, OTTF_TRAPFRAME_OFFSET_T0(sp)
  sw   t1, OTTF_TRAPFRAME_OFFSET_T1(sp)
  sw   t2, OTTF_TRAPFRAME_OFFSET_T2(sp)
  sw   s0, OTTF_TRAPFRAME_OFFSET_S0(sp)
  sw   s1, OTTF_TRAPFRAME_OFFSET_S1(sp)
  sw   a0, OTTF_TRAPFRAME_OFFSET_A0(sp)
  sw   a1, OTTF_TRAPFRAME_OFFSET_A1(sp)
  sw   a2, OTTF_TRAPFRAME_OFFSET_A2(sp)
  sw   a3, OTTF_TRAPFRAME_OFFSET_A3(sp)
  sw   a4, OTTF_TRAPFRAME_OFFSET_A4(sp)
  sw   a5, OTTF_TRAPFRAME_OFFSET_A5(sp)
  sw   a6, OTTF_TRAPFRAME_OFFSET_A6(sp)
  sw   a7, OTTF_TRAPFRAME_OFFSET_A7(sp)
  sw   s2, OTTF_TRAPFRAME_OFFSET_S2(sp)
  sw   s3, OTTF_TRAPFRAME_OFFSET_S3(sp)
  sw   s4, OTTF_TRAPFRAME_OFFSET_S4(sp)
  sw   s5, OTTF_TRAPFRAME_OFFSET_S5(sp)
  sw   s6, OTTF_TRAPFRAME_OFFSET_S6(sp)
  sw   s7, OTTF_TRAPFRAME_OFFSET_S7(sp)
  sw   s8, OTTF_TRAPFRAME_OFFSET_S8(sp)
  sw   s9, OTTF_TRAPFRAME_OFFSET_S9(sp)
  sw  s10, OTTF_TRAPFRAME_OFFSET_S10(sp)
  sw  s11, OTTF_TRAPFRAME_OFFSET_S11(sp)
  sw   t3, OTTF_TRAPFRAME_OFFSET_T3(sp)
  sw   t4, OTTF_TRAPFRAME_OFFSET_T4(sp)
  sw   t5, OTTF_TRAPFRAME_OFFSET_T5(sp)
  sw   t6, OTTF_TRAPFRAME_OFFSET_T6(sp)

  // Save MSTATUS for the MPIE bit.
  csrr t0, mstatus
  sw t0, OTTF_TRAPFRAME_OFFSET_MSTATUS(sp)

  // Save MEPC to the stack.
  // NOTE: this IRQ is asynchronous, therefore, we do not need to modify MEPC.
  csrr t0, mepc
  sw t0, OTTF_TRAPFRAME_OFFSET_MEPC(sp)

  // Store stack pointer to current TCB (only if concurrency is enabled, i.e.,
  // the test that triggers this is running as a FreeRTOS task).
  jal save_current_sp_to_tcb

  // Jump to external ISR.
  mv a0, sp
  jal ottf_external_isr

  // Return from ISR.
  j ottf_isr_exit
  .size handler_irq_external, .-handler_irq_external

// -----------------------------------------------------------------------------

  /**
   * Internal IRQ handler.
   */
  .balign 4
  .global handler_irq_internal
  .type handler_irq_internal, @function
handler_irq_internal:
  // Save all registers to the stack.
  addi sp, sp, -OTTF_TRAPFRAME_SIZE
  sw   ra, OTTF_TRAPFRAME_OFFSET_RA(sp)
  sw   t0, OTTF_TRAPFRAME_OFFSET_T0(sp)
  sw   t1, OTTF_TRAPFRAME_OFFSET_T1(sp)
  sw   t2, OTTF_TRAPFRAME_OFFSET_T2(sp)
  sw   s0, OTTF_TRAPFRAME_OFFSET_S0(sp)
  sw   s1, OTTF_TRAPFRAME_OFFSET_S1(sp)
  sw   a0, OTTF_TRAPFRAME_OFFSET_A0(sp)
  sw   a1, OTTF_TRAPFRAME_OFFSET_A1(sp)
  sw   a2, OTTF_TRAPFRAME_OFFSET_A2(sp)
  sw   a3, OTTF_TRAPFRAME_OFFSET_A3(sp)
  sw   a4, OTTF_TRAPFRAME_OFFSET_A4(sp)
  sw   a5, OTTF_TRAPFRAME_OFFSET_A5(sp)
  sw   a6, OTTF_TRAPFRAME_OFFSET_A6(sp)
  sw   a7, OTTF_TRAPFRAME_OFFSET_A7(sp)
  sw   s2, OTTF_TRAPFRAME_OFFSET_S2(sp)
  sw   s3, OTTF_TRAPFRAME_OFFSET_S3(sp)
  sw   s4, OTTF_TRAPFRAME_OFFSET_S4(sp)
  sw   s5, OTTF_TRAPFRAME_OFFSET_S5(sp)
  sw   s6, OTTF_TRAPFRAME_OFFSET_S6(sp)
  sw   s7, OTTF_TRAPFRAME_OFFSET_S7(sp)
  sw   s8, OTTF_TRAPFRAME_OFFSET_S8(sp)
  sw   s9, OTTF_TRAPFRAME_OFFSET_S9(sp)
  sw  s10, OTTF_TRAPFRAME_OFFSET_S10(sp)
  sw  s11, OTTF_TRAPFRAME_OFFSET_S11(sp)
  sw   t3, OTTF_TRAPFRAME_OFFSET_T3(sp)
  sw   t4, OTTF_TRAPFRAME_OFFSET_T4(sp)
  sw   t5, OTTF_TRAPFRAME_OFFSET_T5(sp)
  sw   t6, OTTF_TRAPFRAME_OFFSET_T6(sp)

  // Save MSTATUS for the MPIE bit.
  csrr t0, mstatus
  sw t0, OTTF_TRAPFRAME_OFFSET_MSTATUS(sp)

  // Save MEPC to the stack.
  // NOTE: this IRQ is asynchronous, therefore, we do not need to modify MEPC.
  csrr t0, mepc
  sw t0, OTTF_TRAPFRAME_OFFSET_MEPC(sp)

  // Store stack pointer to current TCB (only if concurrency is enabled, i.e.,
  // the test that triggers this is running as a FreeRTOS task).
  jal save_current_sp_to_tcb

  // Jump to the internal ISR.
  mv a0, sp
  jal ottf_internal_isr

  // Return from ISR.
  j ottf_isr_exit
  .size handler_irq_internal, .-handler_irq_internal

// -----------------------------------------------------------------------------

  /**
   * ISR exit sub-routine restores registers from the stack.
   */
  .balign 4
  .global ottf_isr_exit
  .type ottf_isr_exit, @function
ottf_isr_exit:
  // Load the stack pointer for the current task control block (TCB), only if
  // the `enable_concurrency` flag is set in the test configuration struct,
  // meaning a test is run as a FreeRTOS task, where each task maintains its own
  // stack. Otherwise, the test is run on bare-metal, and there is no TCB, and
  // only a single stack/stack pointer.
  la t0, kOttfTestConfig
  lb t1, 0(t0)
  beqz t1, .L_skip_sp_restore
  lw  t2, pxCurrentTCB
  lw  sp, 0(t2)
.L_skip_sp_restore:

  // Load the correct MEPC for the next instruction in the current task.
  lw t0, OTTF_TRAPFRAME_OFFSET_MEPC(sp)
  csrw mepc, t0

  // Load MSTATUS for the MPIE bit.
  lw  t0, OTTF_TRAPFRAME_OFFSET_MSTATUS(sp)
  csrw mstatus, t0

  // Restore all registers from the stack.
  lw   ra, OTTF_TRAPFRAME_OFFSET_RA(sp)
  lw   t0, OTTF_TRAPFRAME_OFFSET_T0(sp)
  lw   t1, OTTF_TRAPFRAME_OFFSET_T1(sp)
  lw   t2, OTTF_TRAPFRAME_OFFSET_T2(sp)
  lw   s0, OTTF_TRAPFRAME_OFFSET_S0(sp)
  lw   s1, OTTF_TRAPFRAME_OFFSET_S1(sp)
  lw   a0, OTTF_TRAPFRAME_OFFSET_A0(sp)
  lw   a1, OTTF_TRAPFRAME_OFFSET_A1(sp)
  lw   a2, OTTF_TRAPFRAME_OFFSET_A2(sp)
  lw   a3, OTTF_TRAPFRAME_OFFSET_A3(sp)
  lw   a4, OTTF_TRAPFRAME_OFFSET_A4(sp)
  lw   a5, OTTF_TRAPFRAME_OFFSET_A5(sp)
  lw   a6, OTTF_TRAPFRAME_OFFSET_A6(sp)
  lw   a7, OTTF_TRAPFRAME_OFFSET_A7(sp)
  lw   s2, OTTF_TRAPFRAME_OFFSET_S2(sp)
  lw   s3, OTTF_TRAPFRAME_OFFSET_S3(sp)
  lw   s4, OTTF_TRAPFRAME_OFFSET_S4(sp)
  lw   s5, OTTF_TRAPFRAME_OFFSET_S5(sp)
  lw   s6, OTTF_TRAPFRAME_OFFSET_S6(sp)
  lw   s7, OTTF_TRAPFRAME_OFFSET_S7(sp)
  lw   s8, OTTF_TRAPFRAME_OFFSET_S8(sp)
  lw   s9, OTTF_TRAPFRAME_OFFSET_S9(sp)
  lw  s10, OTTF_TRAPFRAME_OFFSET_S10(sp)
  lw  s11, OTTF_TRAPFRAME_OFFSET_S11(sp)
  lw   t3, OTTF_TRAPFRAME_OFFSET_T3(sp)
  lw   t4, OTTF_TRAPFRAME_OFFSET_T4(sp)
  lw   t5, OTTF_TRAPFRAME_OFFSET_T5(sp)
  lw   t6, OTTF_TRAPFRAME_OFFSET_T6(sp)
  addi sp, sp, OTTF_TRAPFRAME_SIZE

  // This exits the ISR completely, and does not return control flow to the ISR
  // that called this sub-routine.
  mret
  .size ottf_isr_exit, .-ottf_isr_exit
