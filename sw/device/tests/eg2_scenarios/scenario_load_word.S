// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifdef __CHERIOT__
// The caller checks both mcause and the CHERIoT subcause. Any unexpected
// interrupt also reaches the handler and fails those checks.
.section .text.scenario_load_word, "ax", @progbits
.option push
.option norvc
.balign 256
.Lvector:
  .rept 32
  j .Ltrap
  .endr
.Ltrap:
  csrr a5, mcause
  csrr t1, mtval
  cllc ct2, .Lrestore
  cspecialw mepcc, ct2
  mret

.globl scenario_load_word
.type scenario_load_word, @function
scenario_load_word:
  cspecialr ct0, mtcc
  cllc ct1, .Lvector
  cspecialw mtcc, ct1
  li a5, 0
  li a4, 0
  li t1, 0
  lw a4, 0(ca0)
.Lrestore:
  cspecialw mtcc, ct0
  sw t1, 0(ca1)
  sw a4, 0(ca2)
  mv a0, a5
  cret
.size scenario_load_word, . - scenario_load_word
.option pop
#endif
