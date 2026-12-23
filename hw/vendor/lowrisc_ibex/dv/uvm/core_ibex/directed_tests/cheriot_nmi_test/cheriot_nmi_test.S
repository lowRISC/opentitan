# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# Resumable NMIs in CHERIoT mode. The bench raises the NMI each time the core
# sleeps in WFI and drops it once the NMI is taken, so every NMI arrives at a
# known instruction. The test checks itself: the cosim does not model CHERIoT
# yet.
#
# With UNTAGGED_MNTCC defined, an NMI is also taken with an untagged mntcc,
# which raises the fatal error of the core.

#include "cheriot_macros.h"

# Reserved SCR between mntcc and mnscratchc
#define SCR_NMI_RSVD 21
#define MSTATUS_MIE 0x8
#define MNCAUSE_NMI_EXT 0x8000001f
#define MCAUSE_ILLEGAL 2
#define MCAUSE_CHERI 28
# mtval of a CHERI fault on PCC (register 0x20): tag violation (2) and missing
# SR permission (0x18). The last one is a missing SR permission for SCR 20.
#define MTVAL_PCC_TAG 0x402
#define MTVAL_PCC_SR 0x418
#define MTVAL_MNTCC_SR 0x698
# All permissions but SR
#define PERMS_NO_SR 0xf7f

# Register use: c8 is the memory root and c9 the code root. The next NMI jumps
# to c13 and the next exception to c14. x10 counts NMIs and x11 exceptions.
# The main code uses x5 and x7, the exception handlers x1 to x4 and the NMI
# handlers x12 and x15, so that a handler keeps its values across a nested
# trap. c6 is the PCC the next NMI is expected to interrupt. x7 also carries
# the mstatus or mtval a handler expects.

  .option norvc

# \cd = executable capability to the label
.macro code_cap cd, label
  la   \cd, \label
  csetaddr \cd, x9, \cd
.endm

.macro set_nmi_handler label
  code_cap x13, \label
.endm

.macro set_exc_handler label
  code_cap x14, \label
.endm

# Fails unless the SCR is identical to the capability, including the tag.
.macro check_scr scr, cap, tmp
  cspecialr \tmp, \scr
  csetequalexact \tmp, \tmp, \cap
  beqz \tmp, fail
.endm

# Fails unless the CSR holds the immediate value.
.macro check_csr csr, value, tmp0, tmp1
  csrr \tmp0, \csr
  li   \tmp1, \value
  bne  \tmp0, \tmp1, fail
.endm

# Fails unless the trap is a CHERI fault with the mtval in x7.
.macro check_cheri_fault
  check_csr mcause, MCAUSE_CHERI, x3, x4
  csrr x3, mtval
  bne  x3, x7, fail
.endm

# Fails unless this many NMIs and exceptions were taken so far.
.macro check_counts nmis, excs
  li   x5, \nmis
  bne  x10, x5, fail
  li   x5, \excs
  bne  x11, x5, fail
.endm

# Sleeps until the bench raises the NMI, which then interrupts at the label.
.macro take_nmi label
  code_cap x6, \label
  wfi
\label:
.endm

# Fails unless a write to the SCR clears the tag of a capability that is not
# executable or has a misaligned address, and aligns the address.
.macro check_legalised scr, misalign
  cspecialw \scr, x8
  ccleartag x7, x8
  check_scr \scr, x7, x5
  code_cap x7, nmi_entry
  cincaddrimm x5, x7, \misalign
  cspecialw \scr, x5
  ccleartag x7, x7
  check_scr \scr, x7, x5
.endm

  .section .text.init
  .globl _start

# Exceptions enter at the boot address, as mtcc keeps the reset value of mtvec.
exc_entry:
  jr   x14

nmi_entry:
  jr   x13

  .org 0x80
_start:
  cspecialr x8, SCR_MTDC
  auipc x9, 0
  li   x10, 0
  li   x11, 0
  set_nmi_handler fail
  set_exc_handler exc_illegal

  ############################################################################
  # SCR reset values and access
  ############################################################################

  # mntcc resets to the code root at address 0, mnscratchc and mnepcc to null.
  csetaddr x7, x9, x0
  check_scr SCR_MNTCC, x7, x5
  check_scr SCR_MNSCRATCHC, x0, x5
  check_scr SCR_MNEPCC, x0, x5

  # SCR 21 is reserved and the integer mnepc CSR is illegal in CHERIoT mode.
  cspecialr x5, SCR_NMI_RSVD
  csrr x5, CSR_MNEPC
  check_counts 0, 2
  set_exc_handler fail

  # mnscratchc holds any capability.
  cspecialw SCR_MNSCRATCHC, x8
  check_scr SCR_MNSCRATCHC, x8, x5

  check_legalised SCR_MNTCC, 2
  check_legalised SCR_MNEPCC, 1

  ############################################################################
  # NMI in normal code: enters at mntcc, MNRET returns to mnepcc
  ############################################################################

  code_cap x5, nmi_entry
  cspecialw SCR_MNTCC, x5
  set_nmi_handler nmi_plain
  # Neither NMI entry nor MNRET changes mstatus. mie is 0, so MIE lets no
  # interrupt in.
  csrsi mstatus, MSTATUS_MIE
  csrr x7, mstatus
  csrsi CSR_MNSTATUS, MNSTATUS_NMIE
  take_nmi after_wfi_plain
  check_counts 1, 2
  csrr x5, mstatus
  bne  x5, x7, fail
  # MNRET set NMIE again.
  check_csr CSR_MNSTATUS, MNSTATUS_MNPP|MNSTATUS_NMIE, x5, x7

  ############################################################################
  # NMI inside a trap handler
  ############################################################################

  set_exc_handler exc_with_nmi
  csrr x5, CSR_MNEPC
  check_counts 2, 3

  ############################################################################
  # Exception inside the NMI handler
  ############################################################################

  set_nmi_handler nmi_with_exc
  set_exc_handler exc_in_nmi
  take_nmi after_wfi_exc
  check_counts 3, 4

  ############################################################################
  # MNRET with an untagged mnepcc
  ############################################################################

  set_nmi_handler nmi_untag_mnepcc
  set_exc_handler exc_mnepcc_untagged
  li   x7, MTVAL_PCC_TAG
  take_nmi after_wfi_untag
  check_counts 4, 5

  ############################################################################
  # MNRET and the NMI SCRs need the SR permission
  ############################################################################

  set_exc_handler exc_no_sr
  code_cap x5, no_sr
  li   x7, PERMS_NO_SR
  candperm x5, x5, x7
  jr   x5
no_sr:
  li   x7, MTVAL_PCC_SR
  MNRET
  li   x7, MTVAL_MNTCC_SR
  cspecialr x5, SCR_MNTCC
  # c9 still has SR.
  code_cap x5, with_sr
  jr   x5
with_sr:
  check_counts 4, 7

#ifdef UNTAGGED_MNTCC
  ############################################################################
  # NMI entry with an untagged mntcc
  ############################################################################

  cspecialr x5, SCR_MNTCC
  ccleartag x5, x5
  cspecialw SCR_MNTCC, x5
  set_exc_handler exc_mntcc_untagged
  li   x7, MTVAL_PCC_TAG
  take_nmi after_wfi_mntcc
  check_counts 5, 8
#endif

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

##############################################################################
# NMI handlers
##############################################################################

# NMI from M mode, with the expected mstatus in x7.
nmi_plain:
  csrr x12, mstatus
  bne  x12, x7, fail
nmi_checks:
  check_csr CSR_MNCAUSE, MNCAUSE_NMI_EXT, x12, x15
  check_csr CSR_MNSTATUS, MNSTATUS_MNPP, x12, x15
  # mnepcc is the interrupted PCC.
  check_scr SCR_MNEPCC, x6, x12
nmi_return:
  addi x10, x10, 1
  MNRET

# NMI whose handler takes an exception.
nmi_with_exc:
  csrr x12, CSR_MNEPC
  # Back from the exception: NMIE is still clear and mnepcc intact.
  j    nmi_checks

# NMI that returns with an untagged mnepcc.
nmi_untag_mnepcc:
  ccleartag x12, x6
  cspecialw SCR_MNEPCC, x12
  j    nmi_return

##############################################################################
# Exception handlers
##############################################################################

# Illegal instruction whose handler takes an NMI.
exc_with_nmi:
  cspecialr x3, SCR_MEPCC
  csrr x1, mtval
  csrr x7, mstatus
  take_nmi after_wfi_trap
  # Back from the NMI: the trap state of this handler is intact.
  csrr x2, mstatus
  bne  x2, x7, fail
  csrr x2, mtval
  bne  x2, x1, fail
  check_scr SCR_MEPCC, x3, x4
  j    exc_illegal

# Illegal instruction inside the NMI handler: taken through mtcc with NMIE
# clear.
exc_in_nmi:
  check_csr CSR_MNSTATUS, MNSTATUS_MNPP, x3, x4
exc_illegal:
  check_csr mcause, MCAUSE_ILLEGAL, x3, x4
  j    exc_skip

# Tag violation on PCC at the return address of MNRET. MNRET set NMIE, so
# this is a regular trap.
exc_mnepcc_untagged:
  check_cheri_fault
  check_csr CSR_MNSTATUS, MNSTATUS_MNPP|MNSTATUS_NMIE, x3, x4
  ccleartag x4, x6
  check_scr SCR_MEPCC, x4, x3
  # Resume there with a valid capability.
  cspecialw SCR_MEPCC, x6
  addi x11, x11, 1
  mret

#ifdef UNTAGGED_MNTCC
# Tag violation on PCC at the untagged mntcc, which c5 still holds. NMIE is
# clear and mnepcc is the interrupted PCC, so MNRET resumes the main code.
exc_mntcc_untagged:
  check_cheri_fault
  check_csr CSR_MNSTATUS, MNSTATUS_MNPP, x3, x4
  check_scr SCR_MEPCC, x5, x3
  check_scr SCR_MNEPCC, x6, x3
  addi x10, x10, 1
  addi x11, x11, 1
  MNRET
#endif

# SR violation: skip the instruction.
exc_no_sr:
  check_cheri_fault

# Returns behind the faulting instruction.
exc_skip:
  cspecialr x4, SCR_MEPCC
  cincaddrimm x4, x4, 4
  cspecialw SCR_MEPCC, x4
  addi x11, x11, 1
  mret
