/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

.include "mldsa87.inc"

/*
 * ML-DSA-87 signature generation routine.
 *
 * Public entry point of the ML-DSA-87 library that can be called as a
 * subroutine from any OTBN app that links the library (see `run_mldsa87.s` for
 * the standalone app). The routine sets up the stack pointer x31, the all-zero
 * WDR w31 and the MOD WSR itself and returns with `ret`. Inputs and outputs are
 * exchanged through the DMEM buffers declared in `mldsa87_mem.s`.
 */

.globl mldsa87_sign

.text

/*
 * Direct implementation of the `ML-DSA.sign_internal` function (Algorithm 7)
 * of FIPS-204.
 *
 * The mode is selected through `mldsa87_mode` (MLDSA87_MODE_SIGN_ABRIDGED,
 * MLDSA87_MODE_SIGN_RND or MLDSA87_MODE_SIGN_DET).
 */
mldsa87_sign:
  /* Initialize stack and all-zero WDR. */
  la x31, mldsa87_stack
  bn.xor w31, w31, w31

  /* Load the ML-DSA parameters into the MOD register. */
  la x2, mldsa87_const_params
  bn.lid x0, 0(x2)
  bn.wsrw MOD, w0

  /* Copy RHO. */
  la x2, mldsa87_sk_rho
  la x3, mldsa87_sign_var_rho
  bn.lid x0, 0(x2)
  bn.sid x0, 0(x3)

  /*
   * The sign function can be run in three modes:
   *
   *  - Abridged mode: Skips the computation of the mask seed RHO_PRIME and
   *    does not set the randomness string RND. The current purpose of this
   *    mode is the recalculation of a prior last rejection loop. This mode
   *    assumes that the memory (specifically secret key, RND and KAPPA) are
   *    not cleared between invocations of the app.
   *
   *  - Random mode: Full execution of the sign function with a randomly
   *    sampled RND string from EDN1.
   *
   *  - Deterministic mode: Full execution of the sign function with RND set to
   *    0. This mode should only be used for testing purposes.
   */

  /* Mode identifiers, see `mldsa87.inc`, `include/mldsa.h` and
     `mldsa/mldsa.h`. */
  li x2, MLDSA87_MODE_SIGN_ABRIDGED
  li x3, MLDSA87_MODE_SIGN_RND
  li x4, MLDSA87_MODE_SIGN_DET

  /* Load the addresses of the mode and RND string. */
  la x5, mldsa87_mode
  la x6, mldsa87_sign_rnd_share0
  la x7, mldsa87_sign_rnd_share1

  /* Check if the abridged mode is selected and jump to its double-checked
     entry guard before `_rej_loop`. */
  lw x8, 0(x5)
  csrrs x9, INSN_CNT, x0             /* C      */
  addi x10, x0, 0                    /* C + 1  */
  beq x2, x8, _sign_abridged         /* C + 2  */

  /* Sample 32 bytes (two shares) of EDN1 randomness and store it to DMEM.
     Regardless of the selected mode (random or deterministic) this is always
     executed. */
  bn.wsrr w0, RND                    /* C + 3  */
  bn.sid x0, 0(x6)                   /* C + 4  */
  bn.xor w31, w31, w31 /* dummy */   /* C + 5  */
  bn.wsrr w0, RND                    /* C + 6  */
  bn.sid x0, 0(x7)                   /* C + 7  */

  /* Reload and verify the selected mode on each path before computing
     RHO_PRIME. */
  beq x3, x8, _sign_rnd              /* C + 8  */
  bne x4, x8, _mldsa87_sign_fault    /* C + 9  */
  lw x12, 0(x5)                      /* C + 10 */
  bne x4, x12, _mldsa87_sign_fault   /* C + 11 */

  /* Set RND to 0 in DMEM. */
  bn.xor w0, w0, w0                  /* C + 12 */
  bn.sid x0, 0(x6)                   /* C + 13 */
  bn.sid x0, 0(x7)                   /* C + 14 */
  addi x10, x0, 17                   /* C + 15 */
  jal x0, _compute_rho_prime         /* C + 16 */

_sign_rnd:
  lw x12, 0(x5)                      /* C + 9  */
  bne x3, x12, _mldsa87_sign_fault   /* C + 10 */
  addi x10, x0, 12                   /* C + 11 */

_compute_rho_prime:

  /* Verify that the random or deterministic branch has run for the correct
     number of instructions. */
  csrrs x2, INSN_CNT, x0             /* rnd: C + 12; det: C + 17 */
  sub x2, x2, x9
  bne x2, x10, _mldsa87_sign_fault

  /* Calculate RHO_PRIME = H(K || RND || MU). */
  la x2, mldsa87_sk_k_share0
  la x3, mldsa87_sk_k_share1
  la x4, mldsa87_sign_rnd_share0
  la x5, mldsa87_sign_rnd_share1
  la x6, mldsa87_mu
  la x7, mldsa87_sign_var_rho_prime_share0
  la x8, mldsa87_sign_var_rho_prime_share1
  jal x1, compute_rho_prime

  /* Verify `compute_rho_prime` squeezed all 64 bytes of both shares so a
     skipped call cannot reuse aliased `mldsa87_pk_t1` bytes as nonce seed. */
  la x2, mldsa87_sign_var_rho_prime_share0
  addi x2, x2, 64
  bne x7, x2, _mldsa87_sign_fault
  la x3, mldsa87_sign_var_rho_prime_share1
  addi x3, x3, 64
  bne x8, x3, _mldsa87_sign_fault

  /* Set KAPPA to 0. Fallthrough into `_sign_abridged` traps because `x2` holds
     `mldsa87_sign_kappa`, not `MLDSA87_MODE_SIGN_ABRIDGED`. */
  bn.xor w0, w0, w0
  la x2, mldsa87_sign_kappa
  bn.sid x0, 0(x2)
  jal x0, _rej_loop

_sign_abridged:
  lw x12, 0(x5)                      /* C + 3  */
  bne x2, x12, _mldsa87_sign_fault   /* C + 4  */
  addi x10, x0, 6                    /* C + 5  */
  csrrs x2, INSN_CNT, x0             /* C + 6  */
  sub x2, x2, x9
  bne x2, x10, _mldsa87_sign_fault

_rej_loop:

  /* Compute W and place in the vector slots. */
  la x2, mldsa87_vector_slot0
  la x3, mldsa87_vector_slot1
  la x4, mldsa87_sign_var_rho
  la x5, mldsa87_sign_var_rho_prime_share0
  la x6, mldsa87_sign_var_rho_prime_share1
  la x7, mldsa87_sign_kappa
  la x8, mldsa87_poly_slot0
  jal x1, compute_w

  /* Decompose W into W0 (Vector slots 0, 1) and W1. */
  la x2, mldsa87_vector_slot0
  la x3, mldsa87_vector_slot1
  la x4, mldsa87_sign_var_w1_enc
  la x5, mldsa87_poly_slot0
  jal x1, decompose_w

  /* Compute C_TILDE. */
  la x2, mldsa87_mu
  la x3, mldsa87_sign_var_w1_enc
  la x4, mldsa87_sig_c_tilde
  jal x1, challenge_hash

  /* Sample the challenge polynomial C and map it to the NTT domain. */
  la x2, mldsa87_sign_var_c
  la x3, mldsa87_sig_c_tilde
  jal x1, sample_in_ball

  la x2, mldsa87_sign_var_c
  la x3, mldsa87_sign_var_c
  jal x1, ntt

  /* Compute R0 and place in vector slot 0. */
  la x2, mldsa87_vector_slot0
  la x3, mldsa87_vector_slot1
  la x4, mldsa87_sign_var_c
  la x5, mldsa87_sk_s2_share0
  la x6, mldsa87_sk_s2_share1
  la x7, mldsa87_const_gamma2_beta_bound
  la x8, mldsa87_poly_slot0
  la x9, mldsa87_poly_slot1
  jal x1, compute_r0
  jal x1, _rejection_check

  /* Compute X0 and place in vector slot 0. */
  la x2, mldsa87_vector_slot0
  la x3, mldsa87_sign_var_c
  la x4, mldsa87_sk_t0
  la x5, mldsa87_poly_slot0
  jal x1, compute_x0

  /* Compute Z and place in vector slot 1. */
  la x2, mldsa87_sign_var_rho_prime_share0
  la x3, mldsa87_sign_var_rho_prime_share1
  la x4, mldsa87_sign_kappa
  la x5, mldsa87_sign_var_c
  la x6, mldsa87_sk_s1_share0
  la x7, mldsa87_sk_s1_share1
  la x8, mldsa87_const_gamma1_beta_bound
  la x9, mldsa87_vector_slot1
  la x10, mldsa87_poly_slot0
  jal x1, compute_z
  jal x1, _rejection_check

  /* Compute the hint H and place in vector slot 0. */
  la x2, mldsa87_vector_slot0
  la x3, mldsa87_sign_var_w1_enc
  la x4, mldsa87_poly_slot0
  jal x1, make_hint

  /* Make sure the Hamming weight of the hint is not too large. */
  la x2, mldsa87_vector_slot0
  jal x1, hw_check_hint
  jal x1, _rejection_check

  /* Compress the hint. */
  la x2, mldsa87_vector_slot0
  la x3, mldsa87_sig_h
  la x4, mldsa87_poly_slot0
  jal x1, compress_hint

  /* Encode the signature vector Z. */
  la x2, mldsa87_vector_slot1
  la x3, mldsa87_sig_z
  loopi MLDSA87_L, 3    /* SCA_TEST_REPLACE: loopi 1, 3 */
    jal x1, encode_z
    addi x2, x2, 1024
    addi x3, x3, 640
    /* End of loop */

  ret

/*
 * Check whether the value in w0 is not 0, if so return to the routine,
 * otherwise increment KAPPA and jump back to the beginning of the rejection
 * loop.
 */
_rejection_check:
  bn.cmp w0, w31, FG0
  csrrs x2, FG0, x0
  andi x2, x2, 8
  bne x2, x0, _rejection_check_increment_kappa
  ret
_rejection_check_increment_kappa:
  la x2, mldsa87_sign_kappa
  lw x3, 0(x2)
  addi x3, x3, 7
  sw x3, 0(x2)
  xor x0, x0, x1 /* Pop address from call stack */
  jal x0, _rej_loop
  unimp
_mldsa87_sign_fault:
  unimp
  unimp
  unimp
