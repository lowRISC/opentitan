/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

/**
 * OTBN HKDF-SHA-384 application for keymgr_dpe.
 *
 * Receives the unmasked KDF message beats over the OTBN-keymgr app interface,
 * reads the 384-bit boolean-shared key from the KEY_S0_{L,H}/KEY_S1_{L,H}
 * sideload WSRs, computes full RFC 5869 masked HKDF-SHA-384 with:
 *   - salt = message M (pre-hashed with SHA-384 when len(M) > 128 bytes)
 *   - IKM  = 48-byte (384-bit) sideloaded key
 *   - info = empty ("")
 *   - L    = 64 bytes (512 bits)
 * and sends the 512-bit boolean-shared OKM back over the keymgr interface.
 *
 * Security invariants for ROM execution with sensitive keys:
 *   - Strictly URND-only: never reads RND or writes RND_PREFETCH.
 *   - Never executes WFI (DMEM is wiped automatically on completion).
 *   - Keeps Share 0 and Share 1 isolated in separate WDRs with URND wiping
 *     and BN ALU datapath clearing between shares.
 */

.globl main

/* Maximum number of 64-bit message beats accepted (31 * 8 = 248 bytes). */
.equ KEYMGR_MAX_BEATS, 31

.section .text.start

main:
  bn.xor   w31, w31, w31

  /* Start keymgr receive session and save keymgr.s polling timeout (x27),
   * because hkdf_sha384_masked clobbers x27. */
  jal      x1, keymgr_init
  la       x2, keymgr_poll_timeout
  sw       x27, 0(x2)

  /* Zero out keymgr_msg buffer (256B = 8 WDRs). */
  la       x10, keymgr_msg
  li       x3, 31
  loopi    8, 1
    bn.sid   x3, 0(x10++)  /* End of loop */

  /* Receive all 64-bit message beats into keymgr_msg[0..247]. */
  la       x10, keymgr_msg
  li       x11, 0                 /* accumulated message length in bytes */
  li       x12, KEYMGR_MAX_BEATS  /* remaining beat budget */

_rcv_loop:
  beq      x12, x0, _rcv_overflow
  jal      x1, keymgr_rcv

  /* Spill received 64-bit beat (w0[63:0]) via 32-byte-aligned scratch buffer. */
  la       x13, rcv_scratch
  li       x14, 0
  bn.sid   x14, 0(x13)
  lw       x15, 0(x13)
  lw       x16, 4(x13)

  /* Non-final beats are guaranteed to be full 8-byte beats. */
  bne      x20, x0, _rcv_last_beat
  sw       x15, 0(x10)
  sw       x16, 4(x10)
  addi     x10, x10, 8
  addi     x11, x11, 8
  addi     x12, x12, -1
  jal      x0, _rcv_loop

_rcv_last_beat:
  /* Validate contiguous strobe in x21, mask (x15, x16), get byte count in x19. */
  jal      x1, keymgr_apply_last_strobe
  sw       x15, 0(x10)
  sw       x16, 4(x10)
  add      x11, x11, x19
  la       x2, keymgr_msg_len
  sw       x11, 0(x2)

  /* Clear scratch buffer. */
  la       x13, rcv_scratch
  li       x3, 31
  bn.sid   x3, 0(x13)

  /* Read 384-bit boolean-shared key from sideload WSRs into ikm_s0 / ikm_s1.
   * Bytes 48..63 are populated with a fresh URND zero-share; bytes 64..127 are
   * populated by keymgr_hkdf_sha384. */
  la       x10, ikm_s0
  la       x11, ikm_s1

  /* Fresh mask w4 for upper 128 bits (bytes 48..63) of ikm_s0 / ikm_s1. */
  bn.wsrr  w4, URND

  /* Share 0 -> ikm_s0[0..63] using w0/w5 only (no w31 zero-shift). */
  li       x3, 0
  bn.wsrr  w0, KEY_S0_L
  bn.sid   x3, 0(x10)
  bn.wsrr  w0, URND
  bn.xor   w31, w31, w31 /* dummy */

  bn.wsrr  w5, URND
  bn.wsrr  w0, KEY_S0_H
  bn.rshi  w5, w0, w5 >> 128    /* w5 = (KEY_S0_H[127:0] << 128) | URND[255:128] */
  bn.wsrr  w0, URND
  bn.rshi  w0, w4, w5 >> 128    /* w0 = (w4[127:0] << 128) | KEY_S0_H[127:0] */
  bn.sid   x3, 32(x10)
  bn.wsrr  w0, URND
  bn.wsrr  w5, URND
  bn.xor   w31, w31, w31 /* dummy */

  /* Share 1 -> ikm_s1[0..63] using w1/w6 only (no w31 zero-shift). */
  li       x3, 1
  bn.wsrr  w1, KEY_S1_L
  bn.sid   x3, 0(x11)
  bn.wsrr  w1, URND
  bn.xor   w31, w31, w31 /* dummy */

  bn.wsrr  w6, URND
  bn.wsrr  w1, KEY_S1_H
  bn.rshi  w6, w1, w6 >> 128    /* w6 = (KEY_S1_H[127:0] << 128) | URND[255:128] */
  bn.wsrr  w1, URND
  bn.rshi  w1, w4, w6 >> 128    /* w1 = (w4[127:0] << 128) | KEY_S1_H[127:0] */
  bn.sid   x3, 32(x11)
  bn.wsrr  w1, URND
  bn.wsrr  w4, URND
  bn.wsrr  w6, URND
  bn.xor   w31, w31, w31 /* dummy */

  /* Compute masked HKDF-SHA-384 -> okm_s0 / okm_s1 (first 64 bytes = OKM). */
  jal      x1, keymgr_hkdf_sha384

  /* Load 512-bit masked OKM: (w0, w1) = Share 0, (w2, w3) = Share 1. */
  la       x10, okm_s0
  li       x3, 0
  bn.lid   x3, 0(x10++)
  li       x3, 1
  bn.lid   x3, 0(x10)

  bn.xor   w31, w31, w31 /* dummy */

  la       x11, okm_s1
  li       x3, 2
  bn.lid   x3, 0(x11++)
  li       x3, 3
  bn.lid   x3, 0(x11)

  /* Restore polling timeout for keymgr_rsp and send 512-bit masked response. */
  la       x2, keymgr_poll_timeout
  lw       x27, 0(x2)
  jal      x1, keymgr_rsp

  /* Clear response WSRs and WDRs with URND before exiting. */
  bn.wsrr  w0, URND
  bn.wsrw  KEYMGR_MSG_S0_L, w0
  bn.wsrr  w1, URND
  bn.wsrw  KEYMGR_MSG_S0_H, w1
  bn.xor   w31, w31, w31 /* dummy */
  bn.wsrr  w2, URND
  bn.wsrw  KEYMGR_MSG_S1_L, w2
  bn.wsrr  w3, URND
  bn.wsrw  KEYMGR_MSG_S1_H, w3

  ecall

_rcv_overflow:
  unimp

.bss

/* Unmasked keymgr_dpe message buffer (up to 248 bytes, 256B aligned). */
.balign 32
.globl keymgr_msg
keymgr_msg:
  .zero 256

/* 32-byte-aligned scratch WDR for spilling received 64-bit beats. */
.balign 32
rcv_scratch:
  .zero 32

/* Unmasked salt buffer for hkdf_sha384_masked (128B, zero-padded). */
.balign 32
.globl salt
salt:
  .zero 128

/* Boolean-shared 48-byte IKM buffers (128B each for hkdf_sha384_masked). */
.balign 32
.globl ikm_s0
ikm_s0:
  .zero 128

.balign 32
.globl ikm_s1
ikm_s1:
  .zero 128

/* Unused empty info buffer required by hkdf_sha384_masked (96B). */
.balign 32
.globl info
info:
  .zero 96

/* Extracted PRK shares (48B + 16B zero each). */
.balign 32
.globl prk_s0
prk_s0:
  .zero 64

.balign 32
.globl prk_s1
prk_s1:
  .zero 64

/* Expanded OKM shares (2 blocks = 96B each; buffer matches hkdf_sha384_masked). */
.balign 32
.globl okm_s0
okm_s0:
  .zero 288

.balign 32
.globl okm_s1
okm_s1:
  .zero 288

/* Scratch message buffers for SHA-384 (3 blocks = 384B each). */
.balign 32
.globl msg_s0
msg_s0:
  .zero 384

.balign 32
.globl msg_s1
msg_s1:
  .zero 384

/* SHA-384 hash state shares (64B each). */
.balign 32
.globl state_s0
state_s0:
  .zero 64

.balign 32
.globl state_s1
state_s1:
  .zero 64

/* Exact received keymgr message length in bytes (0..248). */
.balign 4
.globl keymgr_msg_len
keymgr_msg_len:
  .zero 4

/* Saved keymgr.s polling timeout (x27). */
.balign 4
keymgr_poll_timeout:
  .zero 4

/* HKDF-SHA-384 scalar parameters. */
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
