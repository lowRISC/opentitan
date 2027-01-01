// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_CHERIOT_EG2_CHERIOT_SWITCH_H_
#define OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_CHERIOT_EG2_CHERIOT_SWITCH_H_

/**
 * The runtime switch from RISC-V (ePMP) mode to CHERIoT mode, as Ibex documents
 * it (cheriot.rst "Switching to CHERIoT Mode at Runtime", lowRISC/ibex#2558)
 * and as OpenTitan's cheriot_smoketest.S does it on Earl Grey
 * (lowRISC/opentitan#32192). Every EG2 image that switches uses these macros,
 * so the sequence is written once:
 *
 * 1. `eg2_cheriot_switch_prepare`: interrupts off (mstatus.MIE, mie), dummy
 *    instructions off (cpuctrlsts; the old value kept in a1), x16-x31 zeroed
 *    (they hold the capability metadata of x0-x15 in CHERIoT mode), and a3
 *    loaded with the poll limit.
 * 2. The writes to CHERIOT_ENA and CHERIOT_LOCK, then fence.i, by the image
 *    itself or by an external agent.
 * 3. `eg2_cheriot_switch_wait FAIL`: poll misa.E until the core runs in CHERIoT
 *    mode, with only csrr, andi, addi and branches (they behave the same in
 *    both modes); branch to FAIL after EG2_CHERIOT_SWITCH_POLL_LIMIT polls.
 * 4. `eg2_cheriot_switch_finish H`: dummy instructions back to their old
 *    value, then mtcc to H, the CHERIoT entry of the image's trap handler,
 *    before anything that can trap.
 *
 * Between the lock write and the end of the wait: no compressed instruction, no
 * load or store, no auipc/jal/jalr, no x16-x31, nothing that traps (the
 * callers' `.option norvc`). misa.E marks CHERIoT mode because ePMP mode runs
 * RV32I on Earl Grey (the upstream example polls it too; the Ibex documentation
 * polls marchid, 0xCE1 in CHERIoT mode). fence.i after the lock write discards
 * instructions fetched under the old mode.
 *
 * Until mtcc is set, a trap in CHERIoT mode enters at mtvec's base, and an NMI
 * in RISC-V mode at base + 0x7C (Ibex vectors in RISC-V mode): the trap handler
 * must start with a 32-entry jump table and work in both modes
 * (cheriot_smoketest.S `_trap_handler`).
 */

#ifdef __ASSEMBLER__

#include "sw/device/lib/base/csr_registers.h"

#define EG2_MSTATUS_MIE (1 << 3)
#define EG2_CPUCTRL_DUMMY_INSTR_EN (1 << 2)
#define EG2_MISA_E (1 << 4)
// Bounds the wait for CHERIoT mode, far above the switch latency (as
// cheriot_smoketest.S).
#define EG2_CHERIOT_SWITCH_POLL_LIMIT 0x1000

// clang-format off
.macro eg2_cheriot_switch_prepare
  csrci CSR_REG_MSTATUS, EG2_MSTATUS_MIE
  csrw  mie, x0
  csrr  a1, CSR_REG_CPUCTRL
  csrci CSR_REG_CPUCTRL, EG2_CPUCTRL_DUMMY_INSTR_EN
  .option push
  .option arch, rv32i_zicsr
  .irp reg, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31
  li    \reg, 0
  .endr
  .option pop
  li    a3, EG2_CHERIOT_SWITCH_POLL_LIMIT
.endm

.macro eg2_cheriot_switch_wait fail
8801:
  csrr  t2, misa
  andi  t2, t2, EG2_MISA_E
  bnez  t2, 8802f
  addi  a3, a3, -1
  bnez  a3, 8801b
  beq   x0, x0, \fail
8802:
.endm

.macro eg2_cheriot_switch_finish handler
  csrw      CSR_REG_CPUCTRL, a1
  cllc      ct0, \handler
  cspecialw mtcc, ct0
.endm
// clang-format on

#endif  // __ASSEMBLER__

#endif  // OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_CHERIOT_EG2_CHERIOT_SWITCH_H_
