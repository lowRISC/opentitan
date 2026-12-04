// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/testing/test_framework/ottf_macros.h"
#include "sw/device/lib/testing/test_framework/ottf_trapframe.h"

// -----------------------------------------------------------------------------

  /**
   * FreeRTOS, expects this function to exist and uses it to start the first task.
   */
  .balign 4
  .global xPortStartFirstTask
  .type xPortStartFirstTask, @function
xPortStartFirstTask:
  // Load the stack pointer for the current TCB (just going to clobber sp here
  // since we are setting it here anyway).
  lw  sp, pxCurrentTCB
  lw  sp, OTTF_TRAPFRAME_OFFSET_MEPC(sp)

  // NOTE: for starting the FreeRTOS scheduler, the exception return address is
  // used as the function return address. See pxPortInitialiseStack below.
  lw  ra, OTTF_TRAPFRAME_OFFSET_MEPC(sp)

  // Restore registers initialized on task start.
  lw   t1, OTTF_TRAPFRAME_OFFSET_T1(sp)
  lw   t2, OTTF_TRAPFRAME_OFFSET_T2(sp)
  lw   s0, OTTF_TRAPFRAME_OFFSET_S0(sp)
  lw   s1, OTTF_TRAPFRAME_OFFSET_S1(sp)
  lw   a0, OTTF_TRAPFRAME_OFFSET_A0(sp) // task parameters (pvParameters)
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

  // Initialize t0 to the value of MSTATUS with global interrupts enabled, which
  // is required because this returns with ret, not eret.
  // Load the MSTATUS state from the stack.
  lw t0, OTTF_TRAPFRAME_OFFSET_MSTATUS(sp)
  ori t0, t0, 1<<3               // Set MIE field.
  csrw mstatus, t0               // Ibex interrupts enabled from here!

  // Restore t0 register from the stack (after using it to manipulate MSTATUS).
  lw t0, OTTF_TRAPFRAME_OFFSET_T0(sp)

  // Update the stack pointer (shrinking the stack).
  addi sp, sp, OTTF_TRAPFRAME_SIZE

  ret
  .size xPortStartFirstTask, .-xPortStartFirstTask

// -----------------------------------------------------------------------------

  /**
   * The prototype for this function depends on configurations defined in
   * FreeRTOSConfig.h, and is defined in:
   * sw/vendor/freertos_freertos_kernel/include/portable.h
   *
   * The implementation of this assembly function assumes the prototype for this
   * function looks like:
   *
   * StackType_t *pxPortInitialiseStack(StackType_t *pxTopOfStack,
   *                                    TaskFunction_t pxCode,
   *                                    void *pvParameters);
   *
   * TODO: add some checks to verify this is the configured prototype.
   * TODO: configure to allow use of checking for stack overflows.
   * TODO: configure return address for first (main) task.
   *
   * As per the standard RISC-V ABI pxTopcOfStack is passed in in a0, pxCode in
   * a1, and pvParameters in a2. The new top of stack is passed out in a0.
   *
   * The RISC-V context is saved to FreeRTOS tasks in the following stack frame,
   * where the global and thread pointers are currently assumed to be constant,
   * and therefore are not saved:
   *
   * ---Stack Bottom---
   * ---............---
   * Offset - Reg/Value
   *     29 - mstatus
   *     28 - t6 (x31)
   *     27 - t5 (x30)
   *     26 - t4 (x29)
   *     25 - t3 (x28)
   *     24 - s11 (x27)
   *     23 - s10 (x26)
   *     22 - s9 (x25)
   *     21 - s8 (x24)
   *     20 - s7 (x23)
   *     19 - s6 (x22)
   *     18 - s5 (x21)
   *     17 - s4 (x20)
   *     16 - s3 (x19)
   *     15 - s2 (x18)
   *     14 - a7 (x17)
   *     13 - a6 (x16)
   *     12 - a5 (x15)
   *     11 - a4 (x14)
   *     10 - a3 (x13)
   *      9 - a2 (x12)
   *      8 - a1 (x11)
   *      7 - (pvParameters)
   *      6 - s1 (x9)
   *      5 - s0 (x8)
   *      4 - t2 (x7)
   *      3 - t1 (x6)
   *      2 - t0 (x5)
   *      1 - (return address for main task, 0 for now)
   *      0 - (pxCode)
   * -----Stack Top----
   */
  .balign 4
  .global pxPortInitialiseStack
  .type pxPortInitialiseStack, @function
pxPortInitialiseStack:
  // Setup the MSTATUS register.
  csrr t0, mstatus
  // Ensure interrupts are disabled when the stack is restored within an ISR.
  // Required when a task is created after the scheduler has been started,
  // otherwise interrupts would be disabled anyway.
  andi t0, t0, ~0x8
  // Generate the value 0x1880, to set the MPIE and MPP bits in MSTATUS.
  li t1, 0x188 << 4
  or t0, t0, t1

  // Setup the stack frame detailed above (a0 holds the task stack pointer).
  addi a0, a0, -OTTF_TRAPFRAME_SIZE
  // Push MSTATUS onto the stack.
  sw t0, OTTF_TRAPFRAME_OFFSET_MSTATUS(a0)

  // Push task parameters (pvParameters that is in x12/a2, on the stack.
  sw a2, OTTF_TRAPFRAME_OFFSET_A0(a0)
  // Push 0 for the portTASK_RETURN_ADDRESS for now.
  sw zero, OTTF_TRAPFRAME_OFFSET_RA(a0)
  // Push the pointer to the task's entry point (pxCode) onto the stack. This
  // will be loaded into either ra (in xPortStartFirstTask) or mepc (in
  // freertosIrqExit), so that when ret/mret is called control flow will be
  // transferred accordingly.
  sw a1, OTTF_TRAPFRAME_OFFSET_MEPC(a0)

  ret
  .size pxPortInitialiseStack, .-pxPortInitialiseStack
