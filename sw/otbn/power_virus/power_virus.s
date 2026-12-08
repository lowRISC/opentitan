/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

/**
 * OTBN power virus test app.
 *
 * Exercises the the KMAC interface, MAI accelerator and SIMD instructions
 * concurrently. The main idea is the following: When configured in SHAKE256
 * mode, the KMAC block will re-permute its state whenever the entire rate
 * buffer (17 64-bit words) has been read out. Since this happens
 * asynchronously, it is possible to execute instructions in the OTBN. Hence at
 * the start of each loop, this test first reads out the rate buffer, then
 * triggers a MAI A2B conversion (which has a constant latency of 23 cycles).
 * Again, the A2B operation runs asynchronously whose latency can be filled
 * with SIMD instructions. Repeating this a few times will cover a good chunk
 * of the 96-cycle KMAC window where all three units are active at the same
 * time. In addition, each iteration empties the RND cache and requests a
 * refill via RND_PREFETCH, which keeps EDN1 and CSRNG busy.
 *
 * Cycle count distribution of one iteration:
 *
 *   RND read + RND_PREFETCH                          2
 *   read out the rate (poll + 17 x 2 WSR reads)     40
 *   loopi                                            1
 *   4 x (1 MAI start + 23 SIMD)                     96
 *   loop counter + branch                            2
 *   ---------------------------------------------------
 *   total                                          141
 *
 * The KMAC permutation runs for 96 cycles, starting right after the last
 * rate read. The first three slots lie fully within the permutation, the
 * fourth slot overlaps it for 22 cycles:
 *
 *   all three units active = 3 x 23 + 22 = 91 of 141 cycles (~64.5%)
 *
 * Note that because the latency the A2B conversion is constant there is no
 * need to poll for the READY bit. Further, data in the MAI input data CSRs
 * (MAI_IN0_S0, MAI_IN0_S1) persists across multiple invocations. The RND read
 * only stalls if the prefetch of the previous iteration has not completed yet.
 * Since it happens before the rate is read out, it does not shorten the window
 * where all three units are active.
 */

/* Number of main loop rounds. */
.set ROUNDS, 256

/* MAI_CTRL A2B start (see `mai_gadgets.s`). */
.set MAI_CTRL_A2B, 0x17

/* KMAC interface values (see `xof.s`). */
.set KMAC_CTRL_SEND, 0x2
.set KMAC_STATUS_READY_MASK, 0x1
.set KMAC_STATUS_RSP_VALID_MASK, 0x2

.section .text.start
.globl main
main:
  /* Load the modulus into the MOD WSR. */
  li x2, 0
  la x3, mod_q
  bn.lid x2, 0(x3)
  bn.wsrw MOD, w0

  /* Random vector operands (w0, w1, w2) and KMAC message (w3, w4). */
  bn.wsrr w0, URND
  bn.wsrr w1, URND
  bn.wsrr w2, URND
  bn.wsrr w3, URND
  bn.wsrr w4, URND

  /* MAI inputs < q. */
  bn.wsrr w5, URND
  bn.wsrr w6, URND
  bn.shv.8S w5, w5 >> 10
  bn.shv.8S w6, w6 >> 10
  bn.wsrw MAI_IN0_S0, w5
  bn.wsrw MAI_IN0_S1, w6

  /* Initialize the KMAC interface in SHAKE256 mode and process the message. */
  jal x1, xof_shake256_init
  jal x1, _kmac_wait_ready
  addi x2, x0, -1
  csrrw x0, KMAC_STRB, x2
  bn.wsrw KMAC_DATA_S0, w3
  bn.wsrw KMAC_DATA_S1, w4
  li x2, KMAC_CTRL_SEND
  csrrw x0, KMAC_CTRL, x2
  jal x1, xof_process

  /* x5: remaining rounds, x10: MAI_CTRL A2B start. */
  li x5, ROUNDS
  li x10, MAI_CTRL_A2B

  /* Fill the RND cache for the first iteration. */
  csrrw x0, RND_PREFETCH, x0

_power_virus_loop:
  /* Empty the RND cache and request a refill from EDN1. Prefetches are ignored
     when the cache is full. */
  csrrs x21, RND, x0
  csrrw x0, RND_PREFETCH, x0

  /* Read out the rate when it is ready. */
_kmac_poll_rate:
  csrrs x20, KMAC_STATUS, x0
  andi x20, x20, KMAC_STATUS_RSP_VALID_MASK
  beq x20, x0, _kmac_poll_rate
  loopi 17, 2
    bn.wsrr w7, KMAC_DATA_S0
    bn.wsrr w8, KMAC_DATA_S1

  /* Trigger the A2B conversion, followed by SIMD instructions. */
  loopi 4, 10
    csrrw x0, MAI_CTRL, x10
    bn.mulvm.8S w0, w0, w2
    bn.mulv.8S w9, w0, w1
    bn.addvm.8S w0, w0, w1
    bn.subvm.8S w1, w0, w1
    bn.trn1.8S w9, w0, w1
    bn.trn2.8S w10, w0, w1
    bn.trn1.8S w0, w9, w10
    bn.trn2.8S w1, w9, w10
    bn.addv.8S w10, w0, w1

  addi x5, x5, -1
  bne x5, x0, _power_virus_loop

  /* Let the last permutation finish, end the KMAC session and let the last
     A2B finish. */
  jal x1, _kmac_wait_rsp_valid
  jal x1, xof_finish
  jal x1, _mai_wait_idle

  ecall

/* Poll until the MAI is idle (MAI_STATUS.BUSY = 0). */
_mai_wait_idle:
  csrrs x20, MAI_STATUS, x0
  andi x20, x20, 0x1
  bne x20, x0, _mai_wait_idle
  ret

/* Poll until the KMAC interface is ready (KMAC_STATUS.READY = 1). */
_kmac_wait_ready:
  csrrs x20, KMAC_STATUS, x0
  andi x20, x20, KMAC_STATUS_READY_MASK
  beq x20, x0, _kmac_wait_ready
  ret

/* Poll until the KMAC interface responds (KMAC_STATUS.RSP_VALID = 1). */
_kmac_wait_rsp_valid:
  csrrs x20, KMAC_STATUS, x0
  andi x20, x20, KMAC_STATUS_RSP_VALID_MASK
  beq x20, x0, _kmac_wait_rsp_valid
  ret

.section .data

/* ML-DSA prime: q = 8380417 in MOD[31:0]. */
.balign 32
mod_q:
  .word 0x007fe001
  .zero 28
