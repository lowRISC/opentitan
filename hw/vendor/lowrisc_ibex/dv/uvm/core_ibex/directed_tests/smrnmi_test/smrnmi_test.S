# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Resumable NMIs (Smrnmi). The bench raises the NMI each time the core sleeps
# in WFI and drops it once the NMI is taken, so every NMI arrives at a known
# instruction. The program reports mnepc and mnval on each NMI entry and mepc
# and mtval on each exception entry, which the bench compares with the crash
# dump.
#
# With INTERNAL_NMI defined, a load with bad integrity raises the internal
# NMI. This needs SecureIbex.

#include "riscv_test.h"
#include "test_macros.h"

# The bench reads core status at +signature_addr, 4 bytes above SIGNATURE_ADDR.
#define STATUS_ADDR (SIGNATURE_ADDR + 4)

#define MNCAUSE_NMI_EXT 0x8000001f
#define MNCAUSE_NMI_INT 0xffffffe0
# 32-bit illegal instruction (csrrw zero, cycle, zero)
#define ILLEGAL_32 .word 0xc0001073
# Never written, so the bench answers a load with bad integrity.
#define UNINIT_ADDR 0x90000000

# Register use: t0 to t2 are scratch everywhere and not kept across a trap.
# Every NMI and exception is expected, so the handlers save no registers.
# a4 counts NMIs and a5 exceptions. s0 and s1 are free in the main code.

# Each trap jumps to the handler these pointers name. A handler sets the next
# one where a phase takes several traps.
.macro set_nmi_handler target
  la   t0, \target
  la   t1, nmi_handler_ptr
  sw   t0, 0(t1)
.endm

.macro set_exc_handler target
  la   t0, \target
  la   t1, exc_handler_ptr
  sw   t0, 0(t1)
.endm

# Reports a CSR to the bench with the riscv-dv WRITE_CSR handshake.
.macro report_csr csr
  li   t0, STATUS_ADDR
  li   t1, (\csr << 8) | WRITE_CSR
  sw   t1, 0(t0)
  csrr t1, \csr
  sw   t1, 0(t0)
.endm

# Fails unless the CSR holds the immediate value.
.macro check_csr csr, value
  csrr t0, \csr
  li   t1, \value
  bne  t0, t1, fail
.endm

# Fails unless the CSR holds the address of the label.
.macro check_csr_addr csr, label
  csrr t0, \csr
  la   t1, \label
  bne  t0, t1, fail
.endm

RVTEST_RV32M
RVTEST_CODE_BEGIN

  la   t0, vector_table
  csrw mtvec, t0
  li   a4, 0
  li   a5, 0
  set_nmi_handler fail
  set_exc_handler fail

  ############################################################################
  # CSR reset values and access
  ############################################################################

  # NMIE is clear and MNPP is U after reset.
  check_csr CSR_MNSTATUS, 0
  check_csr CSR_MNSCRATCH, 0
  check_csr CSR_MNEPC, 0
  check_csr CSR_MNCAUSE, 0
  check_csr CSR_MNVAL, 0

  li   t0, 0xa5a5a5a5
  csrw CSR_MNSCRATCH, t0
  check_csr CSR_MNSCRATCH, 0xa5a5a5a5

  # Bit 0 of mnepc is always zero.
  li   t0, 0xffffffff
  csrw CSR_MNEPC, t0
  check_csr CSR_MNEPC, 0xfffffffe
  csrw CSR_MNEPC, zero

  li   t0, MNCAUSE_NMI_INT
  csrw CSR_MNCAUSE, t0
  check_csr CSR_MNCAUSE, MNCAUSE_NMI_INT
  csrw CSR_MNCAUSE, zero

  # MNPP only holds M and U. Clearing it does not set NMIE.
  li   t0, 0x0800
  csrw CSR_MNSTATUS, t0
  check_csr CSR_MNSTATUS, 0
  li   t0, MNSTATUS_MNPP
  csrw CSR_MNSTATUS, t0
  check_csr CSR_MNSTATUS, MNSTATUS_MNPP
  csrw CSR_MNSTATUS, zero

  # mnval is read-only.
  set_exc_handler exc_illegal
  la   s1, write_mnval
write_mnval:
  csrw CSR_MNVAL, t0
  li   t0, 1
  bne  a5, t0, fail
  set_exc_handler fail

  ############################################################################
  # No interrupt is taken while NMIE is clear
  ############################################################################

  # Known values in the regular trap CSRs. No NMI may change them.
  li   t0, 0x12340
  csrw mepc, t0
  li   t0, 5
  csrw mcause, t0
  li   t0, 0xcafe
  csrw mtval, t0
  li   t0, -1
  csrw mie, t0
  csrsi mstatus, MSTATUS_MIE
  csrr s0, mstatus

  # The NMI wakes the core, but stays pending.
  wfi
  nop
  nop
  bnez a4, fail
  check_csr CSR_MNCAUSE, 0

  # Setting NMIE lets the pending NMI in before the next instruction.
  set_nmi_handler nmi_first
  csrsi CSR_MNSTATUS, MNSTATUS_NMIE
after_nmie:
  li   t0, 1
  bne  a4, t0, fail
  check_csr mepc, 0x12340
  # After MNRET the crash dump shows the regular trap state again.
  report_csr CSR_MEPC
  check_csr mcause, 5
  check_csr mtval, 0xcafe
  csrr t0, mstatus
  bne  t0, s0, fail

  # Software cannot clear NMIE.
  csrci CSR_MNSTATUS, MNSTATUS_NMIE
  check_csr CSR_MNSTATUS, MNSTATUS_MNPP|MNSTATUS_NMIE

  # Only NMIE and MNPP are implemented.
  li   t0, -1
  csrw CSR_MNSTATUS, t0
  check_csr CSR_MNSTATUS, MNSTATUS_MNPP|MNSTATUS_NMIE

  # MNRET with NMIE set jumps to mnepc and leaves NMIE and MNPP alone.
  la   t0, after_mnret
  csrw CSR_MNEPC, t0
  MNRET
  j    fail
after_mnret:
  check_csr CSR_MNSTATUS, MNSTATUS_MNPP|MNSTATUS_NMIE
  csrw CSR_MNSTATUS, zero
  check_csr CSR_MNSTATUS, MNSTATUS_NMIE

  ############################################################################
  # NMI inside a trap handler
  ############################################################################

  set_nmi_handler nmi_in_trap
  set_exc_handler exc_with_nmi
illegal_outer:
  ILLEGAL_32
  li   t0, 2
  bne  a4, t0, fail
  bne  a5, t0, fail

  ############################################################################
  # Exception inside the NMI handler
  ############################################################################

  set_nmi_handler nmi_with_exc
  set_exc_handler exc_in_nmi
  wfi
after_wfi_exc:
  li   t0, 3
  bne  a4, t0, fail
  bne  a5, t0, fail
  # MNRET set NMIE again.
  check_csr CSR_MNSTATUS, MNSTATUS_MNPP|MNSTATUS_NMIE

  ############################################################################
  # MPRV and U mode
  ############################################################################

  # U mode may execute, but not read.
  li   t0, PMP_NAPOT | PMP_X
  csrw pmpcfg0, t0

  # With NMIE set, MPRV makes this load a U-mode access, which faults.
  set_exc_handler exc_load_fault
  li   t0, MSTATUS_MPP
  csrc mstatus, t0
  li   t0, MSTATUS_MPRV
  csrs mstatus, t0
  la   t0, test_word
  la   s1, load_mprv
load_mprv:
  lw   t1, 0(t0)
  li   t0, 4
  bne  a5, t0, fail

  # The handler's MRET left MPP at U.
  set_nmi_handler nmi_in_umode
  set_exc_handler exc_illegal
  la   t0, umode
  csrw mepc, t0
  mret

umode:
  # The Smrnmi CSRs and MNRET are illegal in U mode.
  la   s1, mnstatus_umode
mnstatus_umode:
  csrr t0, CSR_MNSTATUS
  la   s1, mnret_umode
mnret_umode:
  MNRET
  wfi
after_wfi_umode:
  # Back in U mode. The handler below continues in M mode.
  ecall

mmode_again:
  li   t0, 4
  bne  a4, t0, fail
  li   t0, 7
  bne  a5, t0, fail

  # 0x743 lies between mncause and mnstatus but is not implemented.
  set_exc_handler exc_illegal
  la   s1, read_0x743
read_0x743:
  csrr t0, 0x743
  li   t0, 8
  bne  a5, t0, fail

#ifdef INTERNAL_NMI
  ############################################################################
  # Internal NMI
  ############################################################################

  set_nmi_handler nmi_internal
  set_exc_handler fail
  li   s1, UNINIT_ADDR
  lw   t1, 0(s1)
  nop
  nop
  li   t0, 5
  bne  a4, t0, fail

  # An external NMI clears mnval again.
  set_nmi_handler nmi_external
  wfi
  li   t0, 6
  bne  a4, t0, fail

  # Two bad loads inside an NMI handler. The internal NMI stays pending until
  # MNRET and reports the first load.
  set_nmi_handler nmi_bad_loads
  wfi
after_wfi_loads:
  li   t0, 8
  bne  a4, t0, fail
#endif

  j    pass

  TEST_PASSFAIL

##############################################################################
# NMI handlers
##############################################################################

# First NMI, taken from M mode as soon as NMIE is set.
nmi_first:
  check_csr CSR_MNCAUSE, MNCAUSE_NMI_EXT
  check_csr_addr CSR_MNEPC, after_nmie
  check_csr CSR_MNSTATUS, MNSTATUS_MNPP
  check_csr CSR_MNVAL, 0
  j    nmi_return

# NMI that interrupts exc_with_nmi.
nmi_in_trap:
  check_csr_addr CSR_MNEPC, after_wfi_trap
  check_csr CSR_MNSTATUS, MNSTATUS_MNPP
  j    nmi_return

# NMI whose handler takes an exception.
nmi_with_exc:
illegal_inner:
  ILLEGAL_32
  # Back from the exception: NMIE is still clear and mnepc intact.
  check_csr CSR_MNSTATUS, MNSTATUS_MNPP
  check_csr_addr CSR_MNEPC, after_wfi_exc
  addi a4, a4, 1
  MNRET

# NMI taken from U mode.
nmi_in_umode:
  check_csr CSR_MNSTATUS, 0
  check_csr_addr CSR_MNEPC, after_wfi_umode
  # MPRV is ignored while NMIE is clear, so the load that faulted above works.
  set_exc_handler fail
  li   t0, MSTATUS_MPRV
  csrs mstatus, t0
  la   t0, test_word
  lw   t1, 0(t0)
  li   t0, 0x600dcafe
  bne  t1, t0, fail
  set_exc_handler exc_ecall_umode
  # MNRET to U mode clears MPRV.
  j    nmi_return

#ifdef INTERNAL_NMI
nmi_internal:
  check_csr CSR_MNCAUSE, MNCAUSE_NMI_INT
  csrr t0, CSR_MNVAL
  bne  t0, s1, fail
  j    nmi_return

nmi_external:
  check_csr CSR_MNCAUSE, MNCAUSE_NMI_EXT
  check_csr CSR_MNVAL, 0
  j    nmi_return

# External NMI whose handler raises the internal NMI twice. The bench only
# answers the first load from an address with bad integrity.
nmi_bad_loads:
  lw   t1, 4(s1)
  lw   t1, 8(s1)
  set_nmi_handler nmi_after_mnret
  j    nmi_return

# Internal NMI taken right after the MNRET of nmi_bad_loads.
nmi_after_mnret:
  check_csr CSR_MNCAUSE, MNCAUSE_NMI_INT
  check_csr_addr CSR_MNEPC, after_wfi_loads
  csrr t0, CSR_MNVAL
  addi t1, s1, 4
  bne  t0, t1, fail
  j    nmi_return
#endif

nmi_return:
  addi a4, a4, 1
  MNRET

##############################################################################
# Exception handlers
##############################################################################

# Illegal instruction at the address in s1: skip it.
exc_illegal:
  check_csr mcause, CAUSE_ILLEGAL_INSTRUCTION
  csrr t0, mepc
  bne  t0, s1, fail
  j    exc_return

# Illegal instruction whose handler takes an NMI.
exc_with_nmi:
  check_csr mcause, CAUSE_ILLEGAL_INSTRUCTION
  check_csr_addr mepc, illegal_outer
  csrr s0, mstatus
  csrr s1, mtval
  wfi
after_wfi_trap:
  # Back from the NMI: the trap state of this handler is intact.
  check_csr mcause, CAUSE_ILLEGAL_INSTRUCTION
  check_csr_addr mepc, illegal_outer
  csrr t0, mstatus
  bne  t0, s0, fail
  csrr t0, mtval
  bne  t0, s1, fail
  j    exc_return

# Illegal instruction inside the NMI handler: a regular trap with NMIE clear.
exc_in_nmi:
  check_csr mcause, CAUSE_ILLEGAL_INSTRUCTION
  check_csr_addr mepc, illegal_inner
  check_csr CSR_MNSTATUS, MNSTATUS_MNPP
  j    exc_return

# Load at the address in s1 that faults as a U-mode access.
exc_load_fault:
  check_csr mcause, CAUSE_LOAD_ACCESS
  csrr t0, mepc
  bne  t0, s1, fail
  li   t0, MSTATUS_MPRV
  csrc mstatus, t0
  j    exc_return

# ECALL from U mode after the NMI: continue in M mode.
exc_ecall_umode:
  check_csr mcause, CAUSE_USER_ECALL
  csrr t0, mstatus
  li   t1, MSTATUS_MPRV | MSTATUS_MPP
  and  t0, t0, t1
  bnez t0, fail
  li   t0, MSTATUS_MPP
  csrs mstatus, t0
  la   t0, mmode_again - 4
  csrw mepc, t0

exc_return:
  addi a5, a5, 1
  csrr t0, mepc
  addi t0, t0, 4
  csrw mepc, t0
  mret

##############################################################################
# Vector table: exceptions at the base, the NMI in slot 31
##############################################################################

exc_entry:
  report_csr CSR_MEPC
  report_csr CSR_MTVAL
  la   t2, exc_handler_ptr
  lw   t2, 0(t2)
  jr   t2

nmi_entry:
  report_csr CSR_MNEPC
  report_csr CSR_MNVAL
  la   t2, nmi_handler_ptr
  lw   t2, 0(t2)
  jr   t2

  .balign 256
vector_table:
  .option push
  .option norvc
  j    exc_entry
  .rept 30
  j    fail
  .endr
  j    nmi_entry
  .option pop

RVTEST_CODE_END

  .data
RVTEST_DATA_BEGIN
  TEST_DATA
nmi_handler_ptr:
  .word 0
exc_handler_ptr:
  .word 0
test_word:
  .word 0x600dcafe
RVTEST_DATA_END
