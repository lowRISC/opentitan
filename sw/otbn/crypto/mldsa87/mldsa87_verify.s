/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

.include "mldsa87.inc"

.globl mldsa87_verify

.text

/**
 * Verify a ML-DSA-87 signature.
 *
 * Returns `MLDSA87_VERIFY_OK` in `mldsa87_verify_res_ok` and the recomputed
 * challenge hash in `mldsa87_verify_res_c_tilde_prime` on a valid run, or
 * `MLDSA87_VERIFY_FAIL` on legitimate rejection of z-norm or hint validity.
 * Any detected fault traps via `fatal_error` (`unimp`).
 *
 * This routine implements the `ML-DSA.Verify_internal` function (Algorithm 8)
 * of FIPS-204.
 */
mldsa87_verify:
  /* Initialize stack + immutable SP anchor x27, and zeroize w31 twice. */
  la_fi x31, mldsa87_stack, _mldsa87_verify_fatal
  addi x27, x31, 0
  bn.xor w31, w31, w31
  bn.xor w31, w31, w31

  /* Initialize control-flow state accumulator in x19. */
  li x19, MLDSA87_VERIFY_STATE_INIT

  /* Load ML-DSA parameters into MOD and verify both via fresh readback and
     against the immediate modulus Q. */
  la x2, mldsa87_const_params
  la x3, mldsa87_const_params
  bne x2, x3, _mldsa87_verify_fatal
  bn.lid x0, 0(x2)
  bn.wsrw MOD, w0

  addi x20, x0, 25
  bn.lid x20, 0(x3)
  bn.wsrr w26, MOD
  jal x1, check_wdr_eq_w25_w26

  lw x20, 0(x3)
  li x21, MLDSA87_Q
  bne x20, x21, _mldsa87_verify_fatal

  xori x19, x19, MLDSA87_VERIFY_STEP_MOD

  /* Copy rho and verify stored copy against a fresh load from pk_rho. */
  la_fi x2, mldsa87_pk_rho, _mldsa87_verify_fatal
  la_fi x3, mldsa87_verify_var_rho, _mldsa87_verify_fatal
  bn.lid x0, 0(x2)
  bn.sid x0, 0(x3)
  addi x20, x0, 25
  bn.lid x20, 0(x3)
  addi x20, x0, 26
  bn.lid x20, 0(x2)
  jal x1, check_wdr_eq_w25_w26

  /* Decode the signature blob (protected by jal_fi + Part 1 readback). */
  la_fi x2, mldsa87_sig_h, _mldsa87_verify_fatal
  la_fi x3, mldsa87_verify_var_h, _mldsa87_verify_fatal
  la_fi x4, mldsa87_sig_z, _mldsa87_verify_fatal
  la_fi x5, mldsa87_vector_slot0, _mldsa87_verify_fatal
  jal_fi sig_decode, 15080

  /* Check the infinity norm of Z (two-pass hardened + bound check). */
  addi x15, x0, 0
  addi x16, x0, 0
  la_fi x2, mldsa87_vector_slot0, _mldsa87_verify_fatal
  la x3, mldsa87_const_gamma1_beta_bound
  lw x20, 0(x3)
  li x21, MLDSA87_GAMMA1_MINUS_BETA
  bne x20, x21, _mldsa87_verify_fatal
  jal_fi check_infinity_norm_z, 2861

  addi x2, x0, MLDSA87_CHECK_NORM_OK_1
  addi x3, x0, MLDSA87_CHECK_NORM_OK_2
  addi x4, x0, MLDSA87_CHECK_NORM_FAIL
  jal x24, _verify_check_dual_tokens

  /* Check the validity of the hint (two-pass hardened). */
  addi x15, x0, 0
  addi x16, x0, 0
  la_fi x2, mldsa87_verify_var_h, _mldsa87_verify_fatal
  jal x1, check_hint

  addi x2, x0, MLDSA87_CHECK_HINT_OK_1
  addi x3, x0, MLDSA87_CHECK_HINT_OK_2
  addi x4, x0, MLDSA87_CHECK_HINT_FAIL
  jal x24, _verify_check_dual_tokens

  /* Sample the challenge polynomial C (two-pass digest-verified). */
  la_fi x2, mldsa87_verify_var_c, _mldsa87_verify_fatal
  la_fi x3, mldsa87_sig_c_tilde, _mldsa87_verify_fatal
  jal x1, sample_in_ball

  /* Check the Hamming weight of c (tau = 60, two-pass trapping; x2 preserved
     across sample_in_ball and cross-checked here). */
  addi x15, x0, 0
  addi x16, x0, 0
  la x20, mldsa87_verify_var_c
  bne x2, x20, _mldsa87_verify_fatal
  jal x1, check_hw_c

  addi x2, x0, MLDSA87_CHECK_HWC_OK_1
  addi x3, x0, MLDSA87_CHECK_HWC_OK_2
  addi x4, x0, 0 /* Never matches valid fail token -> traps on any mismatch. */
  jal x24, _verify_check_dual_tokens

  /* Compute W_approx. */
  la_fi x2, mldsa87_verify_var_rho, _mldsa87_verify_fatal
  la_fi x3, mldsa87_vector_slot0, _mldsa87_verify_fatal
  la_fi x4, mldsa87_verify_var_c, _mldsa87_verify_fatal
  la_fi x5, mldsa87_pk_t1, _mldsa87_verify_fatal
  la_fi x6, mldsa87_vector_slot1, _mldsa87_verify_fatal
  la x7, mldsa87_poly_slot0
  jal x1, compute_w_approx

  /* Apply the hint to W_approx. */
  la_fi x2, mldsa87_vector_slot1, _mldsa87_verify_fatal
  la_fi x3, mldsa87_verify_var_h, _mldsa87_verify_fatal
  la x4, mldsa87_poly_slot0
  la x5, mldsa87_poly_slot1
  jal x1, use_hint

  /* Recompute the challenge hash (redundant double-pass). */
  la_fi x2, mldsa87_mu, _mldsa87_verify_fatal
  la_fi x3, mldsa87_vector_slot1, _mldsa87_verify_fatal
  la_fi x4, mldsa87_verify_res_c_tilde_prime, _mldsa87_verify_fatal
  jal x1, challenge_hash

/*
 * Hardened values to encode successful/unsuccessful run of the verification
 * routine. A positive run means that no error condition lead to an early exit.
 * Generated with:
 *   ./util/design/sparse-fsm-encode.py -d 21 -m 2 -n 32 -s 3404539173 \
 *    --language=c --avoid-zero
 */
_mldsa87_verify_success:
  bne x31, x27, _mldsa87_verify_fatal
  li x20, MLDSA87_VERIFY_STATE_EXPECTED
  check_eq_fi x19, x20, _mldsa87_verify_fatal
  li x2, MLDSA87_VERIFY_OK_MASK
  xor x2, x2, x19
  jal x0, _mldsa87_verify_store_res

_mldsa87_verify_failure:
  li x2, MLDSA87_VERIFY_FAIL
_mldsa87_verify_store_res:
  la_fi x3, mldsa87_verify_res_ok, _mldsa87_verify_fatal
  sw x2, 0(x3)
  lw x20, 0(x3)
  bne x20, x2, _mldsa87_verify_fatal
  ret
  unimp

/**
 * Validate two-pass check tokens `(x15, x16)` against expected `(x2, x3)` [OK]
 * or `(x4, x4)` [FAIL], folding `(x15, x16)` into `x19`.
 *
 * Called with `jal x24, _verify_check_dual_tokens` (leaving the OTBN hardware
 * call stack `x1` untouched so legitimate failure can jump directly to
 * `_mldsa87_verify_failure`). When `x4 == 0` (e.g. `check_hw_c`), legitimate
 * failure is impossible and any mismatch traps.
 */
_verify_check_dual_tokens:
  xor x19, x19, x15
  xor x19, x19, x16
  bne x15, x2, _verify_check_not_ok
  bne x16, x3, _verify_check_not_ok
  bne x15, x2, _mldsa87_verify_fatal
  bne x16, x3, _mldsa87_verify_fatal
  jalr x0, x24, 0
  unimp
_verify_check_not_ok:
  beq x4, x0, _mldsa87_verify_fatal
  check_eq_fi x15, x4, _mldsa87_verify_fatal
  check_eq_fi x16, x4, _mldsa87_verify_fatal
  jal x0, _mldsa87_verify_failure

_mldsa87_verify_fatal:
  jal x0, fatal_error
  unimp
