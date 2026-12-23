# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Resumable NMIs and debug: dcsr.nmip reports a pending NMI, and an NMI is
# taken neither in debug mode nor during a single step. The bench sends one
# halt request when the program reports INITIALIZED. After that it raises the
# NMI each time the core sleeps in WFI and drops it once the NMI is taken.

#include "riscv_test.h"
#include "test_macros.h"

# The bench reads core status at +signature_addr, 4 bytes above SIGNATURE_ADDR.
#define STATUS_ADDR (SIGNATURE_ADDR + 4)

# dcsr.cause values (ibex_pkg::dbg_cause_e). encoding.h uses older names.
#define DBG_CAUSE_EBREAK  1
#define DBG_CAUSE_HALTREQ 3
#define DBG_CAUSE_STEP    4

# Register use: t0 and t1 are scratch in the main code and the NMI handler,
# s0 and s1 in debug mode. a4 counts NMIs and a5 debug entries.

# Fails unless dcsr.cause is \cause and dcsr.nmip (bit 3) is \nmip.
.macro check_dcsr cause, nmip
  csrr s0, dcsr
  srli s1, s0, 6
  andi s1, s1, 7
  addi s1, s1, -\cause
  bnez s1, fail
  srli s0, s0, 3
  andi s0, s0, 1
  addi s0, s0, -\nmip
  bnez s0, fail
.endm

# Sets the debug handler for the next entry.
.macro set_debug_handler target
  la   s0, \target
  la   s1, debug_handler_ptr
  sw   s0, 0(s1)
.endm

# DmHaltAddr is the start of .text.init and DmExceptionAddr 8 bytes later. The
# reset code of RVTEST_CODE_BEGIN starts at offset 0x80.
  .section .text.init
  .option push
  .option norvc
  j    debug_entry
  nop
  j    fail
  .option pop

RVTEST_RV32M
RVTEST_CODE_BEGIN

  la   t0, vector_table
  csrw mtvec, t0
  li   a4, 0
  li   a5, 0
  la   t0, debug_halt
  la   t1, debug_handler_ptr
  sw   t0, 0(t1)

  # The bench answers with a halt request. No NMI is pending yet.
  li   t0, STATUS_ADDR
  li   t1, (INITIALIZED << 8) | CORE_STATUS
  sw   t1, 0(t0)
1:
  beqz a5, 1b

  # The NMI wakes the core, but stays pending as NMIE is still clear.
  wfi
  bnez a4, fail

  .option push
  .option norvc
  # Enters debug mode with the NMI pending. The handler starts a single step.
ebreak_pending:
  ebreak
  # The step sets NMIE. The NMI is now enabled, but is only taken once the
  # debug handler has cleared dcsr.step and resumed.
  csrsi CSR_MNSTATUS, MNSTATUS_NMIE
after_nmie:
  .option pop
  li   t0, 1
  bne  a4, t0, fail
  li   t0, 3
  bne  a5, t0, fail
  j    pass

  TEST_PASSFAIL

nmi_handler:
  # The step ended before the NMI, so mnepc is the instruction after it.
  csrr t0, CSR_MNEPC
  la   t1, after_nmie
  bne  t0, t1, fail
  csrr t0, CSR_MNCAUSE
  li   t1, 0x8000001f
  bne  t0, t1, fail
  addi a4, a4, 1
  MNRET

debug_entry:
  addi a5, a5, 1
  la   s0, debug_handler_ptr
  lw   s0, 0(s0)
  jr   s0

# Halt request with no NMI pending. Lets ebreak enter debug mode from now on.
debug_halt:
  check_dcsr DBG_CAUSE_HALTREQ, 0
  li   s0, DCSR_EBREAKM
  csrs dcsr, s0
  set_debug_handler debug_ebreak
  j    debug_return

# ebreak with the NMI pending and NMIE clear. Steps over the instruction that
# sets NMIE.
debug_ebreak:
  check_dcsr DBG_CAUSE_EBREAK, 1
  csrr s0, dpc
  la   s1, ebreak_pending
  bne  s0, s1, fail
  addi s0, s0, 4
  csrw dpc, s0
  csrsi dcsr, DCSR_STEP
  set_debug_handler debug_step
  j    debug_return

# End of the step. The NMI is pending and enabled now, but was not taken: dpc
# is the next instruction, not the NMI vector, and the NMI CSRs are untouched.
# It is not taken in debug mode either.
debug_step:
  check_dcsr DBG_CAUSE_STEP, 1
  csrr s0, dpc
  la   s1, after_nmie
  bne  s0, s1, fail
  csrr s0, CSR_MNSTATUS
  li   s1, MNSTATUS_NMIE
  bne  s0, s1, fail
  csrr s0, CSR_MNCAUSE
  bnez s0, fail
  bnez a4, fail
  csrci dcsr, DCSR_STEP
  set_debug_handler fail

debug_return:
  dret

# Exceptions (none are expected) at the base, the NMI in slot 31.
  .balign 256
vector_table:
  .option push
  .option norvc
  j    fail
  .rept 30
  j    fail
  .endr
  j    nmi_handler
  .option pop

RVTEST_CODE_END

  .data
RVTEST_DATA_BEGIN
  TEST_DATA
debug_handler_ptr:
  .word 0
RVTEST_DATA_END
