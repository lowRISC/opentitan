/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

/**
 * Embeddable binary that runs RSA key generation (and deterministic prime
 * checking / modulus creation) for RSA-1024, RSA-2048, RSA-3072, and RSA-4096.
 */

.equ MODE_RSA_1024_KEYGEN, 0x528
.equ MODE_RSA_2048_KEYGEN, 0x799
.equ MODE_RSA_3072_KEYGEN, 0x4e0
.equ MODE_RSA_4096_KEYGEN, 0x3ca

.equ HARDENED_BOOL_TRUE, 0x739
.equ HARDENED_BOOL_FALSE, 0x1d4

.globl MODE_RSA_1024_KEYGEN
.globl MODE_RSA_2048_KEYGEN
.globl MODE_RSA_3072_KEYGEN
.globl MODE_RSA_4096_KEYGEN

.section .text.start
start:
  /* Init all-zero register. */
  bn.xor  w31, w31, w31

  /* Initialize the 'ok' flag to FALSE. */
  la      x2, ok
  addi    x3, x0, HARDENED_BOOL_FALSE
  sw      x3, 0(x2)

  /* Read the mode (ignoring any upper 16-bit tag) and tail-call. */
  la      x2, mode
  lw      x2, 0(x2)
  slli    x2, x2, 16
  srli    x2, x2, 16

  addi    x3, x0, MODE_RSA_1024_KEYGEN
  beq     x2, x3, rsa_1024_keygen

  addi    x3, x0, MODE_RSA_2048_KEYGEN
  beq     x2, x3, rsa_2048_keygen

  addi    x3, x0, MODE_RSA_3072_KEYGEN
  beq     x2, x3, rsa_3072_keygen

  addi    x3, x0, MODE_RSA_4096_KEYGEN
  beq     x2, x3, rsa_4096_keygen

  /* Unsupported mode; fail. */
  unimp
  unimp
  unimp

rsa_1024_keygen:
  li      x30, 4
  jal     x0, do_keygen

rsa_2048_keygen:
  li      x30, 8
  jal     x0, do_keygen

rsa_3072_keygen:
  li      x30, 12
  jal     x0, do_keygen

rsa_4096_keygen:
  li      x30, 16
  jal     x0, do_keygen

/**
 * Invoke the RSA key generation algorithm.
 */
do_keygen:
  la x16, mode
  la x17, mode_tmp
  lw x18, 0(x16)
  sw x18, 0(x17)

  jal x1, rsa_keygen

  la x16, mode
  la x17, mode_tmp
  lw x18, 0(x17)
  sw x18, 0(x16)

  la x16, mr_iter_p
  la x17, mr_iter_p_tmp
  lw x18, 0(x17)
  sw x18, 0(x16)

  la x16, mr_iter_q
  la x17, mr_iter_q_tmp
  lw x18, 0(x17)
  sw x18, 0(x16)

  la   x2, ok
  addi x3, x0, HARDENED_BOOL_TRUE
  sw   x3, 0(x2)

  ecall
