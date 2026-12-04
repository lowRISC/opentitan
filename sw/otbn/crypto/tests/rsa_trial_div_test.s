/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

/**
 * Unit test for SPA- and template-protected constant-time trial division
 * (`rsa_trial_div.s`).
 *
 * Tests:
 *   1. True 1024-bit prime (`rsa_p`) passes `trial_div` (returns 1).
 *   2. Composites divisible by primes in Group 0 Qa (73), Group 0 Qb (31),
 *      Group 1 Qa (53), and Group 1 Qb (3) all fail `trial_div` (return 0).
 *   3. `gen_prime_candidate_trial_div` generates a valid candidate with
 *      low 3 bits == 7 and top 2 bits == 3, and we count failures in `ok`
 *      (`ok == 0` means all checks passed).
 */

.section .text.start

main:
  bn.xor  w31, w31, w31
  li      x30, 4

  /* Accumulate failures in x29 (must remain 0). */
  li      x29, 0

  /* 1. Test known 1024-bit prime in dmem[rsa_p]. */
  jal     x1, load_rsa_n_from_rsa_p
  jal     x1, trial_div
  xori    x2, x2, 1
  add     x29, x29, x2

  /* 2. Test composite divisible by 73 (Group 0, Qa): low word = 0x021fd4c3. */
  jal     x1, load_rsa_n_from_rsa_p
  la      x10, rsa_n
  lui     x12, 0x021fd
  addi    x12, x12, 0x4c3
  sw      x12, 0(x10)
  jal     x1, trial_div
  add     x29, x29, x2

  /* 3. Test composite divisible by 31 (Group 0, Qb): low word = 0x021fd519. */
  jal     x1, load_rsa_n_from_rsa_p
  la      x10, rsa_n
  lui     x12, 0x021fd
  addi    x12, x12, 0x519
  sw      x12, 0(x10)
  jal     x1, trial_div
  add     x29, x29, x2

  /* 4. Test composite divisible by 53 (Group 1, Qa): low word = 0x021fd521. */
  jal     x1, load_rsa_n_from_rsa_p
  la      x10, rsa_n
  lui     x12, 0x021fd
  addi    x12, x12, 0x521
  sw      x12, 0(x10)
  jal     x1, trial_div
  add     x29, x29, x2

  /* 5. Test composite divisible by 3 (Group 1, Qb): low word = 0x021fd537. */
  jal     x1, load_rsa_n_from_rsa_p
  la      x10, rsa_n
  lui     x12, 0x021fd
  addi    x12, x12, 0x537
  sw      x12, 0(x10)
  jal     x1, trial_div
  add     x29, x29, x2

  /* 6. Run gen_prime_candidate_trial_div up to 64 times until one passes. */
  li      x28, 64
  li      x27, 0
_gen_loop:
  beq     x28, x0, _gen_fail
  addi    x28, x28, -1
  jal     x1, gen_prime_candidate_trial_div
  beq     x2, x0, _gen_loop

  /* Verify rsa_n has low 3 bits == 7 and top 2 bits == 3. */
  la      x10, rsa_n
  lw      x11, 0(x10)
  andi    x11, x11, 7
  xori    x11, x11, 7
  add     x29, x29, x11
  lw      x11, 124(x10)
  srli    x11, x11, 30
  xori    x11, x11, 3
  add     x29, x29, x11
  li      x27, 1
_gen_fail:
  xori    x27, x27, 1
  add     x29, x29, x27

  /* Store failure count in dmem[ok] (expected 0). */
  la      x10, ok
  sw      x29, 0(x10)
  ecall

/**
 * Helper: copy dmem[rsa_p] (N=4 limbs) into dmem[rsa_n].
 */
load_rsa_n_from_rsa_p:
  li      x20, 20
  la      x2, rsa_p
  la      x5, rsa_n
  loop    x30, 2
    bn.lid  x20, 0(x2++)
    bn.sid  x20, 0(x5++)
  ret
