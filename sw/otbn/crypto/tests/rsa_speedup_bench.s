/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

/**
 * Benchmark harness for measuring OTBN instruction counts of RSA prime
 * candidate generation and primality filtering routines.
 *
 * Inputs:
 *   dmem[nlimbs_tmp] : number of 256-bit limbs (N = 2 for RSA-1024, 4 for RSA-2048)
 *   dmem[mode]       : operation mode:
 *                        1 = gen_prime_candidate (ok = 1)
 *                        2 = gen_prime_candidate_trial_div (ok = pass)
 *                        3 = trial_div on candidate in dmem[rsa_n] (ok = pass)
 *                        4 = fermat_test on dmem[rsa_n] (ok = pass)
 *                        5 = baseline step: gen_prime_candidate -> mod_f4 -> fermat_test
 *                        6 = trial-div step: gen_prime_candidate_trial_div -> mod_f4 -> fermat_test
 * Outputs:
 *   dmem[ok]         : 1 if candidate passed, 0 if rejected
 */

.section .text.start

main:
  bn.xor  w31, w31, w31

  la      x10, nlimbs_tmp
  lw      x30, 0(x10)

  la      x10, mode
  lw      x11, 0(x10)

  li      x12, 1
  beq     x11, x12, _mode_gen_cand
  li      x12, 2
  beq     x11, x12, _mode_gen_cand_td
  li      x12, 3
  beq     x11, x12, _mode_trial_div
  li      x12, 4
  beq     x11, x12, _mode_fermat
  li      x12, 5
  beq     x11, x12, _mode_baseline_step
  li      x12, 6
  beq     x11, x12, _mode_trial_div_step
  unimp

_mode_gen_cand:
  la      x16, rsa_n
  jal     x1, gen_prime_candidate
  li      x2, 1
  jal     x0, _done

_mode_gen_cand_td:
  jal     x1, gen_prime_candidate_trial_div
  jal     x0, _done

_mode_trial_div:
  jal     x1, trial_div
  jal     x0, _done

_mode_fermat:
  jal     x1, fermat_test
  jal     x0, _done

_mode_baseline_step:
  la      x16, rsa_n
  jal     x1, gen_prime_candidate
  jal     x1, _check_mod_f4_pminus1
  beq     x2, x0, _done
  jal     x1, fermat_test
  jal     x0, _done

_mode_trial_div_step:
  jal     x1, gen_prime_candidate_trial_div
  beq     x2, x0, _done
  jal     x1, _check_mod_f4_pminus1
  beq     x2, x0, _done
  jal     x1, fermat_test
  jal     x0, _done

_done:
  la      x10, ok
  sw      x2, 0(x10)
  ecall

/**
 * Helper: checks gcd(p - 1, F4) == 1 where p is in dmem[rsa_n] and p = 7 (mod 8).
 * Returns x2 = 1 if coprime to F4, else x2 = 0.
 */
_check_mod_f4_pminus1:
  la      x16, rsa_n
  li      x8, 2
  bn.lid  x8, 0(x16)
  bn.subi w2, w2, 1
  bn.sid  x8, 0(x16)
  addi    x31, x30, 0
  jal     x1, mod_f4
  la      x16, rsa_n
  li      x8, 2
  bn.lid  x8, 0(x16)
  bn.addi w2, w2, 1
  bn.sid  x8, 0(x16)
  bn.cmp  w22, w31, FG0
  csrrs   x16, FG0, x0
  andi    x16, x16, 0x8
  xori    x16, x16, 0x8
  srli    x2, x16, 3
  ret
