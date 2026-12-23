# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Loads from uninitialised memory see a data integrity error. Each such load
# must not write its destination register and must raise the internal NMI with
# mnval holding the address Ibex reports: the load address, or the word aligned
# address of the second half of a split load if only that half saw the error.
# The NMI handler reads mnval, so the cosim checks it too.
#
# The last split load fails PMP on its first half, so it also takes a load
# access fault while Ibex still issues the second half.

#include "riscv_test.h"
#include "test_macros.h"

#define BUF 0x80080000
#define MNCAUSE_NMI_INT_ECC 0xffffffe0

# Register use:
#   gp (TESTNUM) index of the check in progress, for the failure trace
#   s0           BUF
#   s9           number of load access faults taken
#   s10          number of internal NMIs taken
#   s11          mnval the NMI handler expects
#   t1, t2       scratch inside the exception handler
#   t5, t6       scratch inside the NMI handler

# \insn from BUF + \offset must take one internal NMI with mnval
# BUF + \mnval_offset and leave a0 unchanged.
.macro CHECK_INTG_NMI idx, insn, offset, mnval_offset
  li   gp, \idx
  li   s11, BUF + \mnval_offset
  li   a0, 0xa0a0a0a0
  mv   t3, s10
  \insn a0, \offset(s0)
  li   t4, 16
1:
  bne  t3, s10, 2f
  addi t4, t4, -1
  bnez t4, 1b
  j    fail
2:
  addi t3, t3, 1
  bne  t3, s10, fail
  li   t4, 0xa0a0a0a0
  bne  t4, a0, fail
.endm

RVTEST_RV32M
RVTEST_CODE_BEGIN

  la   t0, vector_table
  csrw mtvec, t0
  csrsi CSR_MNSTATUS, MNSTATUS_NMIE
  li   s0, BUF
  li   s9, 0
  li   s10, 0

  CHECK_INTG_NMI 1, lw, 0x00, 0x00
  CHECK_INTG_NMI 2, lh, 0x12, 0x12
  # Misaligned within a word
  CHECK_INTG_NMI 3, lh, 0x21, 0x21

  # Split loads, both halves see the error
  CHECK_INTG_NMI 4, lw, 0x31, 0x31
  CHECK_INTG_NMI 5, lh, 0x43, 0x43

  # Split loads, only the second half sees the error
  sw   zero, 0x50(s0)
  CHECK_INTG_NMI 6, lw, 0x51, 0x54
  sw   zero, 0x60(s0)
  CHECK_INTG_NMI 7, lh, 0x63, 0x64

  # Split loads, only the first half sees the error
  sw   zero, 0x74(s0)
  CHECK_INTG_NMI 8, lw, 0x71, 0x71
  sw   zero, 0x84(s0)
  CHECK_INTG_NMI 9, lh, 0x83, 0x83

  # Lock a no-access NA4 region on the first half, entry 1 allows the rest
  li   t0, -1
  csrw pmpaddr1, t0
  li   t0, (BUF + 0x90) >> 2
  csrw pmpaddr0, t0
  li   t0, ((PMP_NAPOT | PMP_R | PMP_W | PMP_X) << 8) | PMP_L | PMP_NA4
  csrw pmpcfg0, t0
  CHECK_INTG_NMI 10, lw, 0x91, 0x91
  li   t3, 1
  bne  t3, s9, fail

  j    pass

  TEST_PASSFAIL

  .option push
  .option norvc
  .balign 256
vector_table:
  j    exc_handler
  .rept 30
  j    fail
  .endr
  j    nmi_handler
  .option pop

exc_handler:
  csrr t1, mcause
  li   t2, CAUSE_LOAD_ACCESS
  bne  t1, t2, fail
  csrr t1, mepc
  addi t1, t1, 4
  csrw mepc, t1
  addi s9, s9, 1
  mret

nmi_handler:
  csrr t5, CSR_MNCAUSE
  li   t6, MNCAUSE_NMI_INT_ECC
  bne  t5, t6, fail
  csrr t5, CSR_MNVAL
  bne  t5, s11, fail
  addi s10, s10, 1
  MNRET

RVTEST_CODE_END

  .data
RVTEST_DATA_BEGIN
  TEST_DATA
RVTEST_DATA_END
