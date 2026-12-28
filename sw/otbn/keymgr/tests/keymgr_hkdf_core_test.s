/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

/**
 * OTBN simulation test harness for `keymgr_hkdf_sha384`.
 *
 * Testcases populate `keymgr_msg`, `keymgr_msg_len`, `ikm_s0`, and `ikm_s1`
 * via HJSON input expectations and verify unmasked PRK in (w2, w3) and
 * unmasked 64-byte OKM in (w4, w5).
 */

.section .text.start
main:
  jal      x1, keymgr_hkdf_sha384

  /* Unmask PRK (48B + 16B zero) into w2 (0..31) and w3 (32..63). */
  la       x2, prk_s0
  la       x3, prk_s1
  li       x4, 0
  li       x5, 1
  bn.lid   x4, 0(x2)
  bn.lid   x5, 0(x3)
  bn.xor   w2, w0, w1
  bn.lid   x4, 32(x2)
  bn.lid   x5, 32(x3)
  bn.xor   w3, w0, w1

  /* Unmask 64-byte (512-bit) OKM into w4 (0..31) and w5 (32..63). */
  la       x2, okm_s0
  la       x3, okm_s1
  bn.lid   x4, 0(x2)
  bn.lid   x5, 0(x3)
  bn.xor   w4, w0, w1
  bn.lid   x4, 32(x2)
  bn.lid   x5, 32(x3)
  bn.xor   w5, w0, w1

  ecall

.bss

.balign 32
.globl keymgr_msg
keymgr_msg:
  .zero 256

.balign 32
.globl salt
salt:
  .zero 128

.balign 32
.globl ikm_s0
ikm_s0:
  .zero 128

.balign 32
.globl ikm_s1
ikm_s1:
  .zero 128

.balign 32
.globl info
info:
  .zero 96

.balign 32
.globl prk_s0
prk_s0:
  .zero 64

.balign 32
.globl prk_s1
prk_s1:
  .zero 64

.balign 32
.globl okm_s0
okm_s0:
  .zero 288

.balign 32
.globl okm_s1
okm_s1:
  .zero 288

.balign 32
.globl msg_s0
msg_s0:
  .zero 384

.balign 32
.globl msg_s1
msg_s1:
  .zero 384

.balign 32
.globl state_s0
state_s0:
  .zero 64

.balign 32
.globl state_s1
state_s1:
  .zero 64

.balign 4
.globl keymgr_msg_len
keymgr_msg_len:
  .zero 4

.balign 4
.globl ikm_len
ikm_len:
  .zero 4

.balign 4
.globl info_len
info_len:
  .zero 4

.balign 4
.globl num_okm_blocks
num_okm_blocks:
  .zero 4
