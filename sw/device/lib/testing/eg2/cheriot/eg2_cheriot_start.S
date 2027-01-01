// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

/**
 * Start-up code of the EG2 framework's CHERIoT build: from reset to `eg2_cheriot_main` with
 * CHERIoT mode locked and purecap C ready to run.
 *
 *  0. Zero the meta SRAM (tags, revocation bitmap) through sram_ctrl_meta's hardware init, and
 *     initialise the sec SRAM through sram_ctrl_sec's; an init error or no completion within
 *     EG2_SRAM_INIT_POLLS polls fails the test.
 *  1. Switch to CHERIoT mode and lock it with the documented runtime sequence
 *     (eg2_cheriot_switch.h: interrupts and dummy instructions off, x16-x31 zeroed, CHERIOT_ENA
 *     read back before the once-only lock, misa.E polled, then mtcc set), the trap vector armed
 *     first. Any trap writes the failure word to the DV status window; one in CHERIoT mode,
 *     once the console is up, prints `CTRAP <mcause> <mtval> <mepc>` first.
 *  2. The stack: CSP derived from the memory root (MTDC), bounded to [_stack_start, _stack_end).
 *  3. The globals: CGP derived from the memory root, bounded to the one output section that
 *     holds data and BSS, with its address in the middle of it. That is where the linker
 *     resolves CGP-relative offsets from (the CHERIoT ABI's biased CGP; see ottf_common.ld).
 *     Its data is copied from NVM and its BSS zeroed (with no data the image has no bytes for it).
 *  4. The capability relocations the linker leaves in `__cap_relocs` (pointers held in globals),
 *     one 20-byte entry each: location, base, offset, length, flags. A function pointer is
 *     derived from PCC (bit 31 of the flags), a pointer to constant data from the memory root
 *     without store permission (bit 30), any other from the memory root; all but function
 *     pointers bounded to the object. Function pointers keep PCC's bounds, so the code they
 *     reach can still address its own constants PCC-relatively.
 *  5. Call `eg2_cheriot_main`, which never returns.
 *
 * MTDC keeps the memory root for the whole test: the device library derives its capabilities
 * from it. Only x0-x15 are used, as CHERIoT mode has no others.
 */

#include "hw/top/rv_core_ibex_regs.h"  // Generated.
#include "hw/top/sram_ctrl_regs.h"     // Generated.
#include "hw/top/top_memory.h"         // Generated.
#include "hw/top/uart_regs.h"          // Generated.
#include "sw/device/lib/base/multibits_asm.h"
#include "sw/device/lib/testing/eg2/cheriot/eg2_cheriot_switch.h"

#define DV_STATUS_FAILED 0xbaad
#define MISA_E (1 << 4)
// Polls of an SRAM init before start-up gives up; far more than the largest SRAM needs.
#define EG2_SRAM_INIT_POLLS 0x100000
// Architectural permission bits (CHERIoT ISA, getCapPerms): SD is bit 2.
#define PERM_SD (1 << 2)
#define CAP_RELOC_BYTES 20

// An absolute address into an integer register. Not `la`, which in CHERIoT mode is
// PCC-relative and yields a capability.
.macro la_abs rd, sym
  lui  \rd, %hi(\sym)
  addi \rd, \rd, %lo(\sym)
.endm

// Writes the byte in `reg` to the UART whose capability is `cap`, once its FIFO has room.
// Clobbers t2.
.macro uart_put cap, reg
1:
  lw   t2, UART_STATUS_REG_OFFSET(\cap)
  andi t2, t2, (1 << UART_STATUS_TXFULL_BIT)
  bnez t2, 1b
  sw   \reg, UART_WDATA_REG_OFFSET(\cap)
.endm

.macro uart_putc cap, char
  addi a2, x0, \char
  uart_put \cap, a2
.endm

// Writes `reg` as eight hex digits; `reg` is consumed. Clobbers a1, a2, t2.
// Its labels are 7 and 8: uart_put's own `1:` would capture a `1b` after it.
.macro uart_puthex cap, reg
  addi a1, x0, 8
7:
  srli a2, \reg, 28
  slli \reg, \reg, 4
  addi t2, x0, 10
  blt  a2, t2, 8f
  addi a2, a2, ('a' - 10 - '0')
8:
  addi a2, a2, '0'
  uart_put \cap, a2
  addi a1, a1, -1
  bnez a1, 7b
.endm

// -----------------------------------------------------------------------------

  .section .vectors, "ax", @progbits
  .option push
  .option norvc
  .option norelax

/**
 * Any trap ends the test with the failure word in the DV status window. In CHERIoT mode, once
 * the console has switched UART0's transmitter on, `CTRAP <mcause> <mtval> <mepc>` comes first.
 * Still in RISC-V mode (the switch failed): the failure word only.
 *
 * Until mtcc is set after the switch, RISC-V mode vectors (an NMI enters at base + 0x7C) and
 * CHERIoT mode enters every trap at the base, so the handler starts with a jump table and checks
 * the mode; mtcc then points at its CHERIoT part (eg2_cheriot_switch.h).
 */
  .balign 256
  .globl _eg2_cheriot_trap
  .type _eg2_cheriot_trap, @function
_eg2_cheriot_trap:
  .rept 32
  j    .L_trap_body
  .endr
.L_trap_body:
  csrr t0, misa
  andi t0, t0, MISA_E
  beqz t0, .L_trap_rv32

  .balign 4
  .globl _eg2_cheriot_trap_cheriot
_eg2_cheriot_trap_cheriot:
  cspecialr       ct0, mtdc
  li              t1, TOP_UART0_BASE_ADDR
  csetaddr        ct0, ct0, t1
  li              t1, TOP_UART0_SIZE_BYTES
  csetboundsexact ct0, ct0, t1
  // Before the console switches the transmitter on, the line would fill the FIFO and never drain.
  lw              t2, UART_CTRL_REG_OFFSET(ct0)
  andi            t2, t2, (1 << UART_CTRL_TX_BIT)
  beqz            t2, .L_trap_status
  uart_putc ct0, 'C'
  uart_putc ct0, 'T'
  uart_putc ct0, 'R'
  uart_putc ct0, 'A'
  uart_putc ct0, 'P'
  uart_putc ct0, ' '
  csrr      a0, mcause
  uart_puthex ct0, a0
  uart_putc ct0, ' '
  csrr      a0, mtval
  uart_puthex ct0, a0
  uart_putc ct0, ' '
  cspecialr ca0, mepcc
  uart_puthex ct0, a0
  uart_putc ct0, '\r'
  uart_putc ct0, '\n'
  // The line must be out before the status word ends the run.
1:
  lw   t2, UART_STATUS_REG_OFFSET(ct0)
  andi t2, t2, (1 << UART_STATUS_TXIDLE_BIT)
  beqz t2, 1b

.L_trap_status:
  cspecialr       ct0, mtdc
  li              t1, TOP_RV_CORE_IBEX_CFG_BASE_ADDR
  csetaddr        ct0, ct0, t1
  li              t1, TOP_RV_CORE_IBEX_CFG_SIZE_BYTES
  csetboundsexact ct0, ct0, t1
  li              t1, DV_STATUS_FAILED
  sw              t1, RV_CORE_IBEX_DV_SIM_WINDOW_REG_OFFSET(ct0)
  j               .L_trap_park

.L_trap_rv32:
  li   t0, TOP_RV_CORE_IBEX_CFG_BASE_ADDR
  li   t1, DV_STATUS_FAILED
  sw   t1, RV_CORE_IBEX_DV_SIM_WINDOW_REG_OFFSET(t0)
.L_trap_park:
  wfi
  j    .L_trap_park
  .size _eg2_cheriot_trap, . - _eg2_cheriot_trap

  .option pop

// -----------------------------------------------------------------------------

  .section .crt, "ax", @progbits
  .balign 4
  .globl _ottf_start
  .type _ottf_start, @function
_ottf_start:
  .option push
  .option norvc
  .option norelax

  la_abs t0, _eg2_cheriot_trap
  csrw   mtvec, t0
  li     s1, TOP_RV_CORE_IBEX_CFG_BASE_ADDR

  // 0. The meta SRAM (tags and revocation bitmap) to zero, before the first store in CHERIoT
  // mode: every data store to tagged memory first reads the meta word that holds its tag, and an
  // uninitialised word reads as X. `sram_ctrl_meta` is built with SecZeroInit, so CTRL.INIT
  // (after a new scrambling key) writes zeros, but only when boot code requests it. The test ROM
  // does (init_meta_sram, test_rom.c); other boot paths may not, so this start-up code does it
  // again.
  li     t0, TOP_SRAM_CTRL_META_REGS_BASE_ADDR
  addi   t1, x0, (1 << SRAM_CTRL_CTRL_RENEW_SCR_KEY_BIT) | (1 << SRAM_CTRL_CTRL_INIT_BIT)
  sw     t1, SRAM_CTRL_CTRL_REG_OFFSET(t0)
  li     a3, EG2_SRAM_INIT_POLLS
.L_meta_init_wait:
  addi   a3, a3, -1
  beqz   a3, .L_no_cheriot
  lw     t1, SRAM_CTRL_STATUS_REG_OFFSET(t0)
  andi   t2, t1, (1 << SRAM_CTRL_STATUS_INIT_ERROR_BIT)
  bnez   t2, .L_no_cheriot
  andi   t2, t1, (1 << SRAM_CTRL_STATUS_INIT_DONE_BIT)
  beqz   t2, .L_meta_init_wait
  // The sec SRAM too: no boot stage initialises it, and an unwritten word has bad integrity.
  li     t0, TOP_SRAM_CTRL_SEC_REGS_BASE_ADDR
  addi   t1, x0, (1 << SRAM_CTRL_CTRL_RENEW_SCR_KEY_BIT) | (1 << SRAM_CTRL_CTRL_INIT_BIT)
  sw     t1, SRAM_CTRL_CTRL_REG_OFFSET(t0)
  li     a3, EG2_SRAM_INIT_POLLS
.L_sec_init_wait:
  addi   a3, a3, -1
  beqz   a3, .L_no_cheriot
  lw     t1, SRAM_CTRL_STATUS_REG_OFFSET(t0)
  andi   t2, t1, (1 << SRAM_CTRL_STATUS_INIT_ERROR_BIT)
  bnez   t2, .L_no_cheriot
  andi   t2, t1, (1 << SRAM_CTRL_STATUS_INIT_DONE_BIT)
  beqz   t2, .L_sec_init_wait

  // A dedicated handover test can pend a normal peripheral interrupt before the lock.
  .weak eg2_before_mode_switch
  la_abs t0, eg2_before_mode_switch
  beqz t0, .L_switch_mode
  .word 0x000280e7  // RV32 jalr ra, 0(t0), before the CHERIoT switch.
.L_switch_mode:

  // 1. The mode switch, with integer addresses while still in RISC-V mode (eg2_cheriot_switch.h).
  eg2_cheriot_switch_prepare
  addi   t0, x0, MULTIBIT_ASM_BOOL4_TRUE
  sw     t0, RV_CORE_IBEX_CHERIOT_ENA_REG_OFFSET(s1)
  lw     t1, RV_CORE_IBEX_CHERIOT_ENA_REG_OFFSET(s1)
  bne    t0, t1, .L_no_cheriot
  // Its complement in CHERIOT_ENA_BAR, read back too: the lock samples both (rv_core_ibex.hjson).
  addi   t1, x0, MULTIBIT_ASM_BOOL4_FALSE
  sw     t1, RV_CORE_IBEX_CHERIOT_ENA_BAR_REG_OFFSET(s1)
  lw     t2, RV_CORE_IBEX_CHERIOT_ENA_BAR_REG_OFFSET(s1)
  bne    t1, t2, .L_no_cheriot
  sw     t0, RV_CORE_IBEX_CHERIOT_LOCK_REG_OFFSET(s1)
  fence.i
  eg2_cheriot_switch_wait .L_no_cheriot
  eg2_cheriot_switch_finish _eg2_cheriot_trap_cheriot

  // 2. The stack, from the memory root.
  cspecialr  cs0, mtdc
  la_abs     t0, _stack_start
  la_abs     t1, _stack_end
  csetaddr   csp, cs0, t0
  sub        t1, t1, t0
  csetbounds csp, csp, t1
  cincoffset csp, csp, t1

  // 3. The globals: CGP over [_data_start, _bss_end), the data copied from NVM and the BSS
  // zeroed, then CGP's address moved to the middle. t1 holds the size throughout.
  la_abs     t0, _data_start
  la_abs     t1, _bss_end
  csetaddr   cgp, cs0, t0
  sub        t1, t1, t0
  csetbounds cgp, cgp, t1
  la_abs     a0, _data_init_start
  la_abs     a1, _data_end
  sub        a1, a1, t0
  add        a1, a1, a0
  csetaddr   ca0, cs0, a0
  cmove      ca2, cgp
.L_copy:
  bgeu       a0, a1, .L_copy_done
  lw         t2, 0(ca0)
  sw         t2, 0(ca2)
  cincoffsetimm ca0, ca0, 4
  cincoffsetimm ca2, ca2, 4
  j          .L_copy
.L_copy_done:
  la_abs     a0, _bss_start
  la_abs     a1, _bss_end
  csetaddr   ca2, cgp, a0
.L_zero:
  bgeu       a0, a1, .L_zero_done
  sw         zero, 0(ca2)
  cincoffsetimm ca2, ca2, 4
  addi       a0, a0, 4
  j          .L_zero
.L_zero_done:
  srli       t1, t1, 1
  cincoffset cgp, cgp, t1

  // 4. The capability relocations. cs1 is PCC, the root of function pointers.
  la_abs     a0, __cap_relocs_start
  la_abs     a1, __cap_relocs_end
  csetaddr   ca0, cs0, a0
  auipcc     cs1, 0
.L_reloc:
  bgeu       a0, a1, .L_reloc_done
  lw         t0, 0(ca0)              // location
  lw         a2, 4(ca0)              // base
  lw         a3, 8(ca0)              // offset
  lw         a4, 12(ca0)             // length
  lw         a5, 16(ca0)             // flags
  bltz       a5, .L_reloc_function
  csetaddr   ct1, cs0, a2
  csetbounds ct1, ct1, a4
  cincoffset ct1, ct1, a3
  slli       a5, a5, 1
  bgez       a5, .L_reloc_store
  li         t2, ~PERM_SD
  candperm   ct1, ct1, t2
  j          .L_reloc_store
.L_reloc_function:
  csetaddr   ct1, cs1, a2
  cincoffset ct1, ct1, a3
.L_reloc_store:
  csetaddr   ct2, cs0, t0
  csc        ct1, 0(ct2)
  cincoffsetimm ca0, ca0, CAP_RELOC_BYTES
  j          .L_reloc
.L_reloc_done:

  // 5. C.
  ccall      eg2_cheriot_main

  // Still in RISC-V mode: the switch did not take. Fail in the DV status window and park.
.L_no_cheriot:
  li   t1, DV_STATUS_FAILED
  sw   t1, RV_CORE_IBEX_DV_SIM_WINDOW_REG_OFFSET(s1)
.L_park:
  wfi
  j    .L_park

  .option pop
  .size _ottf_start, . - _ottf_start
