/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

/* ML-DSA-87 memory file. */

.include "mldsa87.inc"

/*
 * All DMEM buffers live at fixed offsets in block. The layout is identical for
 * the `run_mldsa87` app and for usage as a library via `:mldsa87`. There are
 * three static regions `Secret Key`, `Public Key` and `Signature` shared
 * between the keygen, sign and verify operations. In addition, each operation
 * has a private scratch and overlays it onto the region it does not use.
 * This organisation results in the following layout matrix.
 *
 *          +------------+---------+---------+---------+
 *          | Region     | Keygen  | Sign    | Verify  |
 *          +============+=========+=========+=========+
 *          | Secret Key | Output  | Input   | Scratch |
 *          | Public Key | Output  | Scratch | Input   |
 *          | Signature  | Scratch | Output  | Input   |
 *          +------------+---------+---------+---------+
 *
 * DMEM constants (.data)
 * ======================
 *
 *  Offset   Buffer
 *          +-------------------------+
 *  0x0000  | const_params            |
 *  0x0020  | const_gamma1_beta_bound |
 *  0x0040  | const_gamma2_beta_bound |
 *  0x0060  +-------------------------+
 *
 * DMEM static block (.bss)
 * ========================
 *
 *  Offset   Buffer                     Overlays
 *          +-------------------------+
 *  0x0000  | mode                    |
 *  0x0020  | mu                      |
 *  0x0060  | stack                   |
 *          +=========================+  Secret Key / verify scratch
 *  0x0160  | sk_rho                  |
 *  0x0180  | sk_k_share0             |
 *  0x01a0  | sk_k_share1             |
 *  0x01c0  | sk_tr                   |
 *  0x01e0  |                         |  +- verify_res_ok
 *  0x0200  | sk_s1_share0            |  |
 *  0x0220  |                         |  +- verify_res_c_tilde_prime
 *  0x0260  |                         |  +- verify_var_rho
 *  0x02a0  |                         |  +- verify_var_c
 *  0x04a0  | sk_s1_share1            |  |
 *  0x06a0  |                         |  +- verify_var_h
 *  0x0740  | sk_s2_share0            |  |
 *  0x0800  |                         |  +- (end)
 *  0x0a40  | sk_s2_share1            |
 *  0x0d40  | sk_t0                   |
 *          +=========================+  Public Key / sign scratch
 *  0x1a40  | pk_rho                  |
 *  0x1a60  | pk_t1                   |
 *  0x1a80  |                         |  +- sign_rnd_share0
 *  0x1aa0  |                         |  +- sign_rnd_share1
 *  0x1ac0  |                         |  +- sign_kappa
 *  0x1ae0  |                         |  +- sign_var_rho_prime_share0
 *  0x1b40  |                         |  +- sign_var_rho_prime_share1
 *  0x1ba0  |                         |  +- sign_var_rho
 *  0x1be0  |                         |  +- sign_var_w1_enc
 *  0x1fe0  |                         |  +- sign_var_c
 *  0x23e0  |                         |  +- (end)
 *          +=========================+  Signature / poly slots / keygen scratch
 *  0x2460  | sig_c_tilde             |
 *  0x24a0  | sig_z                   |
 *  0x24c0  |                         |  +- poly_slot0
 *  0x28c0  |                         |  +- poly_slot1
 *  0x2cc0  |                         |  +- poly_slot2
 *  0x30c0  |                         |  +- poly_slot3
 *  0x30e0  |                         |  |  +- keygen_xi_share0
 *  0x3100  |                         |  |  +- keygen_xi_share1
 *  0x3120  |                         |  |  +- keygen_var_xi_share0
 *  0x3160  |                         |  |  +- keygen_var_xi_share1
 *  0x31a0  |                         |  |  +- keygen_var_rho
 *  0x31e0  |                         |  |  +- keygen_var_rho_prime_share0
 *  0x3240  |                         |  |  +- keygen_var_rho_prime_share1
 *  0x32a0  |                         |  |  +- (end)
 *  0x34c0  |                         |  +- (end)
 *  0x3620  | sig_h                   |
 *  0x3680  +-------------------------+
 *
 *  - Keygen uses poly slots 0-2 only. Its scratch lives in slot 3.
 *  - Sign generates Z last, after the last use of the poly slots. Its scratch
 *    lies outside `Signature` so that RND, KAPPA and RHO_PRIME survive the
 *    zeroing of Z between the throughout a double-sign invocation.
 *  - Verify decodes Z and H before touching any poly slot.
 *
 * DMEM (locally defined, shadowed by .weak declarations)
 * ======================================================
 *
 *          +---------------------------------+  Size  Defined in
 *          | const_zeta                      |  1024  mldsa87_ntt.s
 *          | const_zeta_inv                  |  1024  mldsa87_ntt.s
 *          | sample_in_ball_scratch          |    32  mldsa87_sample.s
 *          | const_sec_decompose_gamma2      |    32  mldsa87_gadgets.s
 *          | const_sec_decompose_alphas      |    32  mldsa87_gadgets.s
 *          | const_decompose_alphas          |    32  mldsa87_rounding.s
 *          | const_decompose_gamma2          |    32  mldsa87_rounding.s
 *          | const_decompose_q               |    32  mldsa87_rounding.s
 *          +---------------------------------+  2240
 *
 * Scratchpad
 * ==========
 *
 *          +-------------------------+
 *  0x0000  | vector_slot0            |  8 polynomials
 *  0x2000  | vector_slot1            |  8 polynomials
 *  0x4000  +-------------------------+
 */

/**
 * Declare a global DMEM buffer at a fixed offset.
 *
 * @param name Symbol name of the buffer.
 * @param off Byte offset of the buffer relative to `_mldsa87_dmem`.
 */
.macro mldsa87_buf name, off
  .globl \name
  .set \name, _mldsa87_dmem + \off
.endm

.data
.balign 32

/*
 * Constants.
 */

.globl mldsa87_const_params
.globl mldsa87_const_gamma1_beta_bound
.globl mldsa87_const_gamma2_beta_bound

/*
 * q  = 8380417 = 2^23 - 2^13 + 1 (ML-DSA modulus)
 * mu = -q^-1 mod R (Montgomery constant)
 * f  = 256^-1 * R^2 mod q (INTT divisor time R in Montgomery domain)
 */
mldsa87_const_params:
.word MLDSA87_Q /* q */
.word 0xfc7fdfff /* mu */
.word 0x0000a3fa /* f */
.word 0x00000000
.word 0x00000000
.word 0x00000000
.word 0x00000000
.word 0x00000000

/* GAMMA1 - BETA = 2^19 - 120. */
mldsa87_const_gamma1_beta_bound:
.word MLDSA87_GAMMA1 - MLDSA87_BETA
.word MLDSA87_GAMMA1 - MLDSA87_BETA
.word MLDSA87_GAMMA1 - MLDSA87_BETA
.word MLDSA87_GAMMA1 - MLDSA87_BETA
.word MLDSA87_GAMMA1 - MLDSA87_BETA
.word MLDSA87_GAMMA1 - MLDSA87_BETA
.word MLDSA87_GAMMA1 - MLDSA87_BETA
.word MLDSA87_GAMMA1 - MLDSA87_BETA

/* GAMMA2 - BETA = ((Q - 1) / 32) - 120. */
mldsa87_const_gamma2_beta_bound:
.word MLDSA87_GAMMA2 - MLDSA87_BETA
.word MLDSA87_GAMMA2 - MLDSA87_BETA
.word MLDSA87_GAMMA2 - MLDSA87_BETA
.word MLDSA87_GAMMA2 - MLDSA87_BETA
.word MLDSA87_GAMMA2 - MLDSA87_BETA
.word MLDSA87_GAMMA2 - MLDSA87_BETA
.word MLDSA87_GAMMA2 - MLDSA87_BETA
.word MLDSA87_GAMMA2 - MLDSA87_BETA

.bss
.balign 32

_mldsa87_dmem:
.zero 0x3680

/*
 * Shared (352 bytes).
 */

mldsa87_buf mldsa87_mode,                    0x0000 /* 4 + 28 padding */
mldsa87_buf mldsa87_mu,                      0x0020 /* 64 */
mldsa87_buf mldsa87_stack,                   0x0060 /* 256 */

/* Secret key (6368 bytes). */
mldsa87_buf mldsa87_sk_rho,                  0x0160 /* 32 */
mldsa87_buf mldsa87_sk_k_share0,             0x0180 /* 32 */
mldsa87_buf mldsa87_sk_k_share1,             0x01a0 /* 32 */
mldsa87_buf mldsa87_sk_tr,                   0x01c0 /* 64 */
mldsa87_buf mldsa87_sk_s1_share0,            0x0200 /* 672 */
mldsa87_buf mldsa87_sk_s1_share1,            0x04a0 /* 672 */
mldsa87_buf mldsa87_sk_s2_share0,            0x0740 /* 768 */
mldsa87_buf mldsa87_sk_s2_share1,            0x0a40 /* 768 */
mldsa87_buf mldsa87_sk_t0,                   0x0d40 /* 3328 */

/* Public key (2592 bytes). */
mldsa87_buf mldsa87_pk_rho,                  0x1a40 /* 32 */
mldsa87_buf mldsa87_pk_t1,                   0x1a60 /* 2560 */

/* Signature (4640 bytes). */
mldsa87_buf mldsa87_sig_c_tilde,             0x2460 /* 64 */
mldsa87_buf mldsa87_sig_z,                   0x24a0 /* 4480 */
mldsa87_buf mldsa87_sig_h,                   0x3620 /* 83 + 13 padding */

/* Polynomial slots (inside SIG_Z). */
mldsa87_buf mldsa87_poly_slot0,              0x24c0 /* 1024 */
mldsa87_buf mldsa87_poly_slot1,              0x28c0 /* 1024 */
mldsa87_buf mldsa87_poly_slot2,              0x2cc0 /* 1024 */
mldsa87_buf mldsa87_poly_slot3,              0x30c0 /* 1024 */

/*
 * Keygen scratch (inside POLY_SLOT3).
 */

mldsa87_buf mldsa87_keygen_xi_share0,            0x30e0 /* 32 */
mldsa87_buf mldsa87_keygen_xi_share1,            0x3100 /* 32 */
mldsa87_buf mldsa87_keygen_var_xi_share0,        0x3120 /* 34 + 30 padding */
mldsa87_buf mldsa87_keygen_var_xi_share1,        0x3160 /* 34 + 30 padding */
mldsa87_buf mldsa87_keygen_var_rho,              0x31a0 /* 34 + 30 padding */
mldsa87_buf mldsa87_keygen_var_rho_prime_share0, 0x31e0 /* 66 + 30 padding */
mldsa87_buf mldsa87_keygen_var_rho_prime_share1, 0x3240 /* 66 + 30 padding */

/*
 * Sign scratch (inside `Public Key`).
 */

mldsa87_buf mldsa87_sign_rnd_share0,             0x1a80 /* 32 */
mldsa87_buf mldsa87_sign_rnd_share1,             0x1aa0 /* 32 */
mldsa87_buf mldsa87_sign_kappa,                  0x1ac0 /* 2 + 30 padding */
mldsa87_buf mldsa87_sign_var_rho_prime_share0,   0x1ae0 /* 66 + 30 padding */
mldsa87_buf mldsa87_sign_var_rho_prime_share1,   0x1b40 /* 66 + 30 padding */
mldsa87_buf mldsa87_sign_var_rho,                0x1ba0 /* 34 + 30 padding */
mldsa87_buf mldsa87_sign_var_w1_enc,             0x1be0 /* 1024 */
mldsa87_buf mldsa87_sign_var_c,                  0x1fe0 /* 1024 */

/*
 * Verify scratch (inside `Secret Key`).
 */

mldsa87_buf mldsa87_verify_res_ok,               0x01e0 /* 4 + 28 padding */
mldsa87_buf mldsa87_verify_res_c_tilde_prime,    0x0220 /* 64 */
mldsa87_buf mldsa87_verify_var_rho,              0x0260 /* 34 + 30 padding */
mldsa87_buf mldsa87_verify_var_c,                0x02a0 /* 1024 */
mldsa87_buf mldsa87_verify_var_h,                0x06a0 /* 336 + 16 padding */

/*
 * Constants defined in source files.
 */

.weak mldsa87_const_zeta
.weak mldsa87_const_zeta_inv
.weak mldsa87_sample_in_ball_scratch
.weak mldsa87_const_sec_decompose_gamma2
.weak mldsa87_const_sec_decompose_alphas
.weak mldsa87_const_decompose_alphas
.weak mldsa87_const_decompose_gamma2
.weak mldsa87_const_decompose_q

.section .scratchpad
.balign 32

/*
 * Vector slots
 */

.globl mldsa87_vector_slot0
.globl mldsa87_vector_slot1

mldsa87_vector_slot0:
.zero 8192
mldsa87_vector_slot1:
.zero 8192
