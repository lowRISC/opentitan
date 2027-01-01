// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
#include "hw/top/lc_ctrl_regs.h"
#include "hw/top/otp_ctrl_regs.h"
#include "hw/top/rv_core_ibex_regs.h"
#include "hw/top/rv_timer_regs.h"
#include "hw/top/sram_ctrl_regs.h"
#include "hw/top/top_memory.h"

.section .text.eg2_handover_timer, "ax", @progbits
.option push
.option norvc
.globl eg2_before_mode_switch
.type eg2_before_mode_switch, @function
eg2_before_mode_switch:
  // Close the software write enables while still in RISC-V mode. Use
  // integer addresses here, before the capability switch.
  lui t0, %hi(.L_boot_locks)
  addi t0, t0, %lo(.L_boot_locks)
  lui t2, %hi(.L_boot_locks_end)
  addi t2, t2, %lo(.L_boot_locks_end)
.L_lock:
  lw t1, 0(t0)
  sw zero, 0(t1)
  addi t0, t0, 4
  bne t0, t2, .L_lock

  lui t0, %hi(kEg2HandoverInterrupt)
  lw t1, %lo(kEg2HandoverInterrupt)(t0)
  bnez t1, .L_request
  csrr t1, mip
  andi t1, t1, 128
  j 2f
.L_request:
  // Request a documented timer interrupt and keep trap delivery masked over
  // the switch. The CHERIoT handler checks both MIP and the peripheral cause.
  csrci mstatus, 8
  li t0, TOP_RV_TIMER_BASE_ADDR
  li t1, 1
  sw t1, RV_TIMER_INTR_ENABLE0_REG_OFFSET(t0)
  sw t1, RV_TIMER_INTR_TEST0_REG_OFFSET(t0)
  li t2, 512
.L_pending:
  csrr t1, mip
  andi t1, t1, 128
  bnez t1, 2f
  addi t2, t2, -1
  bnez t2, .L_pending
2:
  // A test-owned retention word records what was pending before the lock.
  li t0, TOP_SRAM_CTRL_RET_RAM_BASE_ADDR + 0xd00
  sw t1, 0(t0)
  .word 0x00008067  // RV32 jalr zero, 0(ra), before the CHERIoT switch.
.size eg2_before_mode_switch, .-eg2_before_mode_switch
.option pop

.section .rodata.eg2_handover, "a", @progbits
.balign 4
.globl kEg2HandoverInterrupt
.type kEg2HandoverInterrupt, @object
kEg2HandoverInterrupt:
  .word 0
.size kEg2HandoverInterrupt, 4

.L_boot_locks:
  .word TOP_OTP_CTRL_CORE_BASE_ADDR + OTP_CTRL_CHECK_TRIGGER_REGWEN_REG_OFFSET
  .word TOP_OTP_CTRL_CORE_BASE_ADDR + OTP_CTRL_CHECK_REGWEN_REG_OFFSET
  .word TOP_LC_CTRL_REGS_BASE_ADDR + LC_CTRL_CLAIM_TRANSITION_IF_REGWEN_REG_OFFSET
  .irp base, TOP_SRAM_CTRL_MAIN_REGS_BASE_ADDR, TOP_SRAM_CTRL_SEC_REGS_BASE_ADDR, \
             TOP_SRAM_CTRL_RET_REGS_BASE_ADDR, TOP_SRAM_CTRL_META_REGS_BASE_ADDR
  .word \base + SRAM_CTRL_EXEC_REGWEN_REG_OFFSET
  .word \base + SRAM_CTRL_CTRL_REGWEN_REG_OFFSET
  .endr
  .word TOP_RV_CORE_IBEX_CFG_BASE_ADDR + RV_CORE_IBEX_IBUS_REGWEN_0_REG_OFFSET
  .word TOP_RV_CORE_IBEX_CFG_BASE_ADDR + RV_CORE_IBEX_IBUS_REGWEN_1_REG_OFFSET
  .word TOP_RV_CORE_IBEX_CFG_BASE_ADDR + RV_CORE_IBEX_DBUS_REGWEN_0_REG_OFFSET
  .word TOP_RV_CORE_IBEX_CFG_BASE_ADDR + RV_CORE_IBEX_DBUS_REGWEN_1_REG_OFFSET
  .word TOP_RV_CORE_IBEX_CFG_BASE_ADDR + RV_CORE_IBEX_MCOUNTEREN_WRITABLE_REGWEN_REG_OFFSET
  .word TOP_RV_CORE_IBEX_CFG_BASE_ADDR + RV_CORE_IBEX_NMI_ENABLE_REGWEN_REG_OFFSET
.L_boot_locks_end:
