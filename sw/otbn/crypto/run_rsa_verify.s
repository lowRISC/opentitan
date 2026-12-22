/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

/**
 * Verify-only RSA OTBN binary for SKUs without RSA signing/keygen/decryption.
 *
 * Supports only fixed-exponent F4 = 65537 public modular exponentiation and
 * NIST SP 800-89 public modulus composite validation for 2048-, 3072-, and
 * 4096-bit moduli.
 */

# Mode magic values match `run_rsa.s`.
.equ MODE_RSA_2048_MODEXP_F4, 0x095
.equ MODE_RSA_3072_MODEXP_F4, 0x1be
.equ MODE_RSA_4096_MODEXP_F4, 0x3d4
.equ MODE_RSA_2048_CHECK_N,   0x232
.equ MODE_RSA_3072_CHECK_N,   0x5fd
.equ MODE_RSA_4096_CHECK_N,   0x6aa

/**
 * Hardened boolean values (must match `hardened_asm.h`).
 */
.equ HARDENED_BOOL_TRUE,  0x739
.equ HARDENED_BOOL_FALSE, 0x1d4

.globl MODE_RSA_2048_MODEXP_F4
.globl MODE_RSA_3072_MODEXP_F4
.globl MODE_RSA_4096_MODEXP_F4
.globl MODE_RSA_2048_CHECK_N
.globl MODE_RSA_3072_CHECK_N
.globl MODE_RSA_4096_CHECK_N

.section .text.start
start:
  /* Init all-zero register. */
  bn.xor  w31, w31, w31

  /* Initialize the 'ok' flag to FALSE. */
  la      x2, ok
  addi    x3, x0, HARDENED_BOOL_FALSE
  sw      x3, 0(x2)

  /* Read the mode (ignoring any upper 16-bit key_mode tag) and tail-call. */
  la      x2, mode
  lw      x2, 0(x2)
  slli    x2, x2, 16
  srli    x2, x2, 16

  addi    x3, x0, MODE_RSA_2048_MODEXP_F4
  beq     x2, x3, rsa_2048_modexp_f4

  addi    x3, x0, MODE_RSA_3072_MODEXP_F4
  beq     x2, x3, rsa_3072_modexp_f4

  addi    x3, x0, MODE_RSA_4096_MODEXP_F4
  beq     x2, x3, rsa_4096_modexp_f4

  addi    x3, x0, MODE_RSA_2048_CHECK_N
  beq     x2, x3, rsa_2048_check_n

  addi    x3, x0, MODE_RSA_3072_CHECK_N
  beq     x2, x3, rsa_3072_check_n

  addi    x3, x0, MODE_RSA_4096_CHECK_N
  beq     x2, x3, rsa_4096_check_n

  /* Unsupported mode; fail. */
  unimp
  unimp
  unimp

rsa_2048_modexp_f4:
  li      x30, 8
  jal     x0, do_modexp_f4

rsa_3072_modexp_f4:
  li      x30, 12
  jal     x0, do_modexp_f4

rsa_4096_modexp_f4:
  li      x30, 16
  jal     x0, do_modexp_f4

rsa_2048_check_n:
  li      x30, 8
  jal     x0, do_check_n

rsa_3072_check_n:
  li      x30, 12
  jal     x0, do_check_n

rsa_4096_check_n:
  li      x30, 16
  jal     x0, do_check_n

/**
 * Check that the RSA modulus is composite and not a prime power.
 */
do_check_n:
  jal     x1, rsa_check_modulus
  addi    x5, x2, 0

  # Restore the mode indicator based on the limb count x30.
  li      x16, 8
  addi    x17, x0, MODE_RSA_2048_CHECK_N
  beq     x30, x16, _do_check_n_done
  li      x16, 12
  addi    x17, x0, MODE_RSA_3072_CHECK_N
  beq     x30, x16, _do_check_n_done
  addi    x17, x0, MODE_RSA_4096_CHECK_N

_do_check_n_done:
  la      x16, mode
  sw      x17, 0(x16)

  # Write the hardened result.
  la      x2, ok
  sw      x5, 0(x2)

  ecall

/**
 * Precompute Montgomery constants and compute inout^65537 mod rsa_n.
 */
do_modexp_f4:
  la      x16, rsa_n
  la      x17, RR
  jal     x1, modload

  la      x14, inout
  la      x2, work_buf
  jal     x1, modexp_65537

  la      x3, work_buf
  la      x4, inout
  loop    x30, 2
    bn.lid  x0, 0(x3++)
    bn.sid  x0, 0(x4++)

  la      x2, ok
  addi    x3, x0, HARDENED_BOOL_TRUE
  sw      x3, 0(x2)

  ecall
