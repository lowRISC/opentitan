/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

.include "mldsa87.inc"

/*
 * ML-DSA-87 key generation routine.
 *
 * Public entry point of the ML-DSA-87 library that can be called as a
 * subroutine from any OTBN app that links the library (see `run_mldsa87.s` for
 * the standalone app). The routine sets up the stack pointer x31, the all-zero
 * WDR w31 and the MOD WSR itself and returns with `ret`. Inputs and outputs are
 * exchanged through the DMEM buffers declared in `mldsa87_mem.s`.
 */

.globl mldsa87_keygen

.text

/*
 * Direct implementation of the `ML-DSA.KeyGen_internal` function (Algorithm 6)
 * of FIPS-204.
 *
 * The mode is selected through `mldsa87_mode` (MLDSA87_MODE_KEYGEN_RND,
 * MLDSA87_MODE_KEYGEN_DET, or MLDSA87_MODE_KEYGEN_SIDELOAD).
 */
mldsa87_keygen:
  /* Initialize stack and all-zero WDR. */
  la x31, mldsa87_stack
  bn.xor w31, w31, w31

  /* Load the ML-DSA parameters into the MOD register. */
  la x2, mldsa87_const_params
  bn.lid x0, 0(x2)
  bn.wsrw MOD, w0

  /*
   * The keygen function can be run in three modes:
   *
   *  - Random mode: Full execution of the keygen function with a randomly
   *    sampled RND string from EDN1.
   *
   *  - Deterministic mode: Full execution of the keygen function with XI set
   *    by the invoking program. This mode should only be used for testing
   *    purposes.
   *
   *  - Sideload mode: Derives XI as two Boolean shares from the keymgr
   *    hardware sideload WSRs (`KEY_S0_L ^ additional_seed` and `KEY_S1_L`).
   *    The caller must always initialize all 32 bytes of
   *    `mldsa87_keygen_xi_share0` (e.g., to all zeros when unused) because
   *    the buffer lives in `.bss` and is read unconditionally via `bn.lid`.
   *    Callers must also set `CTRL.SOFTWARE_ERRS_FATAL = 1` (or issue
   *    `SecWipeDmem` unconditionally on any non-zero `ERR_BITS`) so a
   *    recoverable trap before the post-`hash_seed` scrub cannot leave raw
   *    sideload shares in bus-accessible `.bss` DMEM.
   */

  /* Mode identifiers, see `mldsa87.inc` and `mldsa/mldsa.h`. */
  li x2, MLDSA87_MODE_KEYGEN_RND
  li x3, MLDSA87_MODE_KEYGEN_DET
  li x10, MLDSA87_MODE_KEYGEN_SIDELOAD

  /* Load the addresses of the mode and XI string. */
  la x4, mldsa87_mode
  la x5, mldsa87_keygen_xi_share0
  la x6, mldsa87_keygen_xi_share1

  /* Load the selected mode from DMEM. */
  lw x7, 0(x4)

  /* Save the instruction count and poison `x9` so jumping straight to
     `_hash_seed` cannot match any branch's expected count. */
  csrrs x8, INSN_CNT, x0
  addi x9, x0, 0

  /* Dispatch to deterministic, sideload, or random keygen. Each branch reloads
     and re-checks `mldsa87_mode` to defeat single-branch or single-load FI. */
  beq x3, x7, _keygen_det
  beq x10, x7, _keygen_sideload
  bne x2, x7, _mldsa87_keygen_fault

  lw x12, 0(x4)
  bne x2, x12, _mldsa87_keygen_fault

  /* Sample 32 bytes (two shares) of EDN1 randomness and store it to DMEM. */
  bn.wsrr w0, RND
  bn.sid x0, 0(x5)
  bn.xor w31, w31, w31 /* dummy */
  bn.wsrr w0, RND
  bn.sid x0, 0(x6)

  /* Set the expected number of instructions for the random branch. */
  addi x9, x0, 14
  jal x0, _hash_seed

_keygen_det:
  lw x12, 0(x4)
  bne x3, x12, _mldsa87_keygen_fault

  /* Set the expected number of instructions for the deterministic branch. */
  addi x9, x0, 7
  jal x0, _hash_seed

_keygen_sideload:
  lw x12, 0(x4)
  bne x10, x12, _mldsa87_keygen_fault

  /* Read `additional_seed` from `mldsa87_keygen_xi_share0` and XOR with
     `KEY_S0_L` to form `share0`, then store back into
     `mldsa87_keygen_xi_share0`. */
  li x11, 1
  bn.lid x0, 0(x5)
  bn.wsrr w1, KEY_S0_L
  bn.xor w0, w0, w1
  bn.sid x0, 0(x5)

  /* Clear every WDR touching `KEY_S0_L`/`share0` with URND and perform a dummy
     URND DMEM bus transition before touching `KEY_S1_L`. */
  bn.wsrr w0, URND
  bn.wsrr w1, URND
  bn.sid x11, 0(x6)

  /* Read `KEY_S1_L` into `w0`, store `share1` to `mldsa87_keygen_xi_share1`,
     and clear `w0` immediately with URND before the `INSN_CNT` check. */
  bn.wsrr w0, KEY_S1_L
  bn.sid x0, 0(x6)
  bn.wsrr w0, URND

  /* Set the expected number of instructions for the sideload branch. */
  addi x9, x0, 18

_hash_seed:

  /* Verify that the selected branch has run for the correct number of
     instructions. */
  csrrs x2, INSN_CNT, x0
  sub x2, x2, x8
  bne x2, x9, _mldsa87_keygen_fault

  /* Copy XI with URND WDR, write-register (`wdata_q`), and SRAM macro read
     latch (`prim_ram_1p.rdata_o`) barriers so none transition directly between
     the two Boolean shares. Leave one non-load cycle before the dummy `bn.lid`
     so `prim_ram_1p_scr` commits the URND store instead of colliding. */
  la x2, mldsa87_keygen_xi_share0
  la x3, mldsa87_keygen_xi_share1
  la x4, mldsa87_keygen_var_xi_share0
  la x5, mldsa87_keygen_var_xi_share1
  bn.wsrr w0, URND
  bn.sid x0, 0(x4)
  bn.lid x0, 0(x2)
  bn.sid x0, 0(x4)
  bn.wsrr w0, URND
  bn.sid x0, 0(x5)
  bn.wsrr w0, URND
  bn.lid x0, 0(x5)
  bn.lid x0, 0(x3)
  bn.sid x0, 0(x5)

  /* Zero the tail words of the .bss XI buffers. Overwrite w0 and flush
     `wdata_q` with URND first so that neither a faulted WDR index nor a
     write-register transition exposes the seed share. */
  bn.wsrr w0, URND
  bn.sid x0, 32(x4)
  li x20, 31
  bn.sid x20, 32(x4)
  bn.sid x20, 32(x5)

  /* Append the K and L bytes to XI (zero for the second share), see
     `H(xi || IntegerToBytes(K, 1) || IntegerToBytes(L, 1))` in Algorithm 6. */
  li x2, 0x00000708
  sw x2, 32(x4)
  sw x0, 32(x5)

  /* RHO, RHO_PRIME, K = Shake256(Xi). */
  la x2, mldsa87_keygen_var_xi_share0
  la x3, mldsa87_keygen_var_xi_share1
  la x4, mldsa87_keygen_var_rho
  la x5, mldsa87_keygen_var_rho_prime_share0
  la x6, mldsa87_keygen_var_rho_prime_share1
  la x7, mldsa87_sk_k_share0
  la x8, mldsa87_sk_k_share1
  jal x1, hash_seed

  /* Scrub raw XI seed shares from bus-accessible `.bss` DMEM with fresh URND
     words so sideloaded keymgr shares do not outlive `hash_seed`. */
  la x2, mldsa87_keygen_xi_share0
  la x3, mldsa87_keygen_xi_share1
  la x4, mldsa87_keygen_var_xi_share0
  la x5, mldsa87_keygen_var_xi_share1
  bn.wsrr w0, URND
  bn.sid x0, 0(x2)
  bn.wsrr w0, URND
  bn.sid x0, 0(x3)
  bn.wsrr w0, URND
  bn.sid x0, 0(x4)
  bn.wsrr w0, URND
  bn.sid x0, 32(x4)
  bn.wsrr w0, URND
  bn.sid x0, 0(x5)
  bn.wsrr w0, URND
  bn.sid x0, 32(x5)

  /* Copy RHO. */
  la x2, mldsa87_keygen_var_rho
  la x3, mldsa87_pk_rho
  la x4, mldsa87_sk_rho
  bn.lid x0, 0(x2)
  bn.sid x0, 0(x3)
  bn.sid x0, 0(x4)

  /* Sample and encode the S1 and S2 vectors. */
  la x2, mldsa87_keygen_var_rho_prime_share0
  la x3, mldsa87_keygen_var_rho_prime_share1
  la x4, mldsa87_sk_s1_share0
  la x5, mldsa87_sk_s1_share1
  la x6, mldsa87_sk_s2_share0
  la x7, mldsa87_sk_s2_share1
  la x8, mldsa87_poly_slot0
  la x9, mldsa87_poly_slot1
  jal x1, sample_s

  /* Scrub secret `rho_prime` shares from `.bss` DMEM once `s1`/`s2` have been
     sampled. */
  la x2, mldsa87_keygen_var_rho_prime_share0
  la x3, mldsa87_keygen_var_rho_prime_share1
  bn.wsrr w0, URND
  bn.sid x0, 0(x2)
  bn.wsrr w0, URND
  bn.sid x0, 32(x2)
  bn.wsrr w0, URND
  bn.sid x0, 64(x2)
  bn.wsrr w0, URND
  bn.sid x0, 0(x3)
  bn.wsrr w0, URND
  bn.sid x0, 32(x3)
  bn.wsrr w0, URND
  bn.sid x0, 64(x3)

  /* T = A * S1 + S2. */
  la x2, mldsa87_keygen_var_rho
  la x3, mldsa87_sk_s1_share0
  la x4, mldsa87_sk_s1_share1
  la x5, mldsa87_sk_s2_share0
  la x6, mldsa87_sk_s2_share1
  la x7, mldsa87_vector_slot0
  la x8, mldsa87_vector_slot1
  la x9, mldsa87_poly_slot0
  la x10, mldsa87_poly_slot1
  la x11, mldsa87_poly_slot2
  jal x1, compute_t

  /* T0, T1 = Encode(Power2Round(T)). */
  la x2, mldsa87_vector_slot0
  la x3, mldsa87_vector_slot1
  la x4, mldsa87_sk_t0
  la x5, mldsa87_pk_t1
  la x6, mldsa87_poly_slot0
  la x7, mldsa87_poly_slot1
  jal x1, encode_t

  /* TR = Shake256(PK). */
  la x2, mldsa87_pk_rho
  la x3, mldsa87_sk_tr
  jal x1, hash_pk

  ret

  unimp
_mldsa87_keygen_fault:
  unimp
  unimp
  unimp
