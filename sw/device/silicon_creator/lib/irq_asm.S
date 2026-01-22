// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/coverage/api_asm.h"
#include "sw/device/lib/base/multibits_asm.h"
#include "hw/top/top_memory.h"
#include "hw/top/rram_ctrl_regs.h"
#include "hw/top/rstmgr_regs.h"

// PRAGMA_COVERAGE: section(__llvm_prf_cnts_head)

  // Place this code into the .crt section to be able to call it early in
  // the boot process before ePMP is reconfigured.
  //
  // NOTE: The "ax" flag below is necessary to ensure that this section
  // is allocated executable space in ROM by the linker.
  .section .crt, "ax"

  /**
   * Exception handler that is safe to call before the C runtime has been
   * initialized. It must not use the stack or global pointer.
   *
   * The exception handler will use the reset manager to trigger a reset.
   */
  .balign 4
  .global _asm_exception_handler
  .type _asm_exception_handler, @function
_asm_exception_handler:
  COVERAGE_ASM_MANUAL_MARK(t6,0)
  COVERAGE_ASM_REPORT()

.L_exception_loop:
  // Request a system reset.
  li t0, TOP_RSTMGR_BASE_ADDR
  li t1, MULTIBIT_ASM_BOOL4_TRUE
  sw t1, RSTMGR_RESET_REQ_REG_OFFSET(t0)

  // Disable access to RRAM.
  //
  // This is done after requesting a reset so that this function will
  // work even if it is executing from RRAM. DIS is rw1s with MuBi4 fields, so
  // write MuBi4True to SW_DIS and MuBi4False to LOCAL_ESC_RELBL_ERR to leave
  // the latter unchanged.
  li t0, TOP_RRAM_CTRL_CORE_BASE_ADDR
  li t1, (MULTIBIT_ASM_BOOL4_TRUE << RRAM_CTRL_DIS_SW_DIS_OFFSET) | \
         (MULTIBIT_ASM_BOOL4_FALSE << RRAM_CTRL_DIS_LOCAL_ESC_RELBL_ERR_OFFSET)
  sw t1, RRAM_CTRL_DIS_REG_OFFSET(t0)

  wfi
  j   .L_exception_loop
  .size _asm_exception_handler, .-_asm_exception_handler
