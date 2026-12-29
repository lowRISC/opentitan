/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

.globl keymgr_hkdf_sha384

.text

/* Maximum message length accepted from keymgr_dpe (KDFMaxWidth = 1984 bits). */
.equ KEYMGR_MAX_MSG_BYTES, 248
.equ KEYMGR_NEG_MAX_MSG_PLUS1, -249
/* SHA-384 block size in bytes. */
.equ SHA384_BLOCK_BYTES, 128
.equ SHA384_NEG_BLOCK_PLUS1, -129
/* Threshold above which SHA-384(M) needs 3 blocks instead of 2 (256 - 17 + 1). */
.equ SHA384_3BLOCK_THRESHOLD, 240
.equ SHA384_NEG_3BLOCK_THRESHOLD, -240
/* keymgr_dpe internal slot key size in bytes (384 bits). */
.equ KEYMGR_IKM_BYTES, 48
/* Number of 48-byte HKDF-SHA-384 Expand blocks needed for 64-byte (512-bit) OKM. */
.equ KEYMGR_OKM_BLOCKS, 2

/**
 * Masked HKDF-SHA-384 (RFC 5869) core for keymgr_dpe.
 *
 * Computes full RFC 5869 HKDF-SHA-384 with:
 *   - salt = keymgr_msg[0..keymgr_msg_len-1]
 *            (hashed with SHA-384 when keymgr_msg_len > 128 per RFC 2104)
 *   - IKM  = 48-byte (384-bit) boolean-shared key in (ikm_s0, ikm_s1)
 *   - info = empty ("")
 *   - L    = 64 bytes (512 bits; 2 Expand blocks -> 96 bytes in okm_s0/okm_s1,
 *            caller returns the first 64 bytes)
 *
 * Strictly URND-only (never reads RND or writes RND_PREFETCH) and never uses
 * WFI, as required for ROM execution with sensitive keys.
 *
 * Expected DMEM symbols provided by caller / application:
 *   - keymgr_msg     (256B, aligned 32): Unmasked message M from keymgr_dpe
 *   - keymgr_msg_len (4B,   aligned 4) : Byte length of M (0 <= len <= 248)
 *   - ikm_s0         (128B, aligned 32): Share 0 of 48-byte IKM
 *   - ikm_s1         (128B, aligned 32): Share 1 of 48-byte IKM
 *   - Plus all DMEM buffers required by `hkdf_sha384_masked`:
 *     salt, ikm_len, info, info_len, num_okm_blocks, prk_s0, prk_s1,
 *     okm_s0, okm_s1, msg_s0, msg_s1, state_s0, state_s1.
 *
 * @param[in] w31: all-zero (also re-initialized on entry).
 *
 * Clobbered registers: x2 to x30, w0 to w30
 * Clobbered flag groups: FG0, FG1
 */
keymgr_hkdf_sha384:
  bn.xor   w31, w31, w31

  /* Load and range-check keymgr_msg_len (must satisfy 0 <= len <= 248). */
  la       x2, keymgr_msg_len
  lw       x14, 0(x2)
  srli     x3, x14, 8
  beq      x3, x0, _keymgr_hkdf_len_hi_ok
  unimp

_keymgr_hkdf_len_hi_ok:
  addi     x3, x14, KEYMGR_NEG_MAX_MSG_PLUS1
  srli     x3, x3, 31
  bne      x3, x0, _keymgr_hkdf_len_ok
  unimp

_keymgr_hkdf_len_ok:
  /* Zero out salt (128B = 4 WDRs). */
  la       x10, salt
  li       x3, 31
  loopi    4, 1
    bn.sid   x3, 0(x10++)  /* End of loop */

  /* If keymgr_msg_len <= 128, copy M directly into salt (zero-padded). */
  addi     x3, x14, SHA384_NEG_BLOCK_PLUS1
  srli     x3, x3, 31
  beq      x3, x0, _keymgr_hkdf_hash_salt

  la       x12, keymgr_msg
  la       x13, salt
  li       x15, 0
  jal      x1, _copy_bytes_append_opt
  jal      x0, _keymgr_hkdf_run

_keymgr_hkdf_hash_salt:
  /* RFC 2104 / RFC 5869: when len(salt) > 128 bytes, use SHA-384(salt) as key.
   * Zero msg_s0 (384B = 12 WDRs = 3 SHA-384 blocks). */
  la       x10, msg_s0
  li       x3, 31
  loopi    12, 1
    bn.sid   x3, 0(x10++)  /* End of loop */

  /* Copy M[0..len-1] into msg_s0 and append 0x80 padding byte at offset len. */
  la       x12, keymgr_msg
  la       x13, msg_s0
  li       x15, 0x80
  jal      x1, _copy_bytes_append_opt

  /* Reload keymgr_msg_len and append big-endian bit length = len * 8.
   * Since len <= 248, total_bits <= 1984 (fits in 16 bits). */
  la       x2, keymgr_msg_len
  lw       x14, 0(x2)
  slli     x7, x14, 3
  slli     x8, x7, 24
  srli     x9, x7, 8
  andi     x9, x9, 0xff
  slli     x9, x9, 16
  or       x8, x8, x9

  /* Select 2 blocks (len < 240) or 3 blocks (240 <= len <= 248). */
  addi     x3, x14, SHA384_NEG_3BLOCK_THRESHOLD
  srli     x3, x3, 31
  beq      x3, x0, _keymgr_hkdf_salt_3blocks

  li       x30, 2
  la       x10, msg_s0
  sw       x8, 252(x10)
  jal      x0, _keymgr_hkdf_salt_mask

_keymgr_hkdf_salt_3blocks:
  li       x30, 3
  la       x10, msg_s0
  sw       x8, 380(x10)

_keymgr_hkdf_salt_mask:
  /* Mask all 12 WDRs (384B) of msg_s0 into (msg_s0, msg_s1) with fresh URND.
   * Note: x30 (block count) is preserved across mask_unmasked_wdr_384 and
   * sha384_init_state_masked. */
  la       x2, msg_s0
  la       x10, msg_s0
  la       x11, msg_s1
  loopi    12, 2
    jal      x1, mask_unmasked_wdr_384
    nop  /* End of loop */

  /* Run SHA-384 over the padded message using the existing sha384_masked. */
  jal      x1, sha384_init_state_masked
  la       x10, msg_s0
  la       x11, msg_s1
  jal      x1, sha384_masked

  /* Convert final SHA-384 state to 48-byte BE digest + 16B zero in prk_s0/s1. */
  la       x12, prk_s0
  la       x13, prk_s1
  jal      x1, state_to_be_masked_sha384

  /* Unmask the public SHA-384(M) digest (48B + 16B zero) into salt[0..63].
   * salt[64..127] is already zero. */
  la       x10, prk_s0
  la       x11, prk_s1
  la       x12, salt
  li       x3, 0
  li       x4, 1
  loopi    2, 4
    bn.lid   x3, 0(x10++)
    bn.lid   x4, 0(x11++)
    bn.xor   w0, w0, w1
    bn.sid   x3, 0(x12++)  /* End of loop */
  bn.wsrr  w0, URND
  bn.wsrr  w1, URND
  bn.xor   w31, w31, w31 /* dummy */

_keymgr_hkdf_run:
  /* Populate bytes 64..127 of ikm_s0 / ikm_s1 with fresh URND zero-shares
   * so all 128 bytes read by hkdf_extract_sha384_masked have valid DMEM ECC. */
  la       x10, ikm_s0
  la       x11, ikm_s1
  li       x3, 2
  bn.wsrr  w2, URND
  bn.sid   x3, 64(x10)
  bn.sid   x3, 64(x11)
  bn.wsrr  w2, URND
  bn.sid   x3, 96(x10)
  bn.sid   x3, 96(x11)
  bn.wsrr  w2, URND
  bn.xor   w31, w31, w31 /* dummy */

  /* Configure HKDF-SHA-384 scalars: ikm_len = 48, info_len = 0, num_okm_blocks = 2. */
  la       x2, ikm_len
  li       x3, KEYMGR_IKM_BYTES
  sw       x3, 0(x2)
  la       x2, info_len
  sw       x0, 0(x2)
  la       x2, num_okm_blocks
  li       x3, KEYMGR_OKM_BLOCKS
  sw       x3, 0(x2)

  /* Tail-call masked HKDF-SHA-384 (Extract + Expand). */
  jal      x0, hkdf_sha384_masked
  unimp

/**
 * Copy `x14` bytes from 4-byte-aligned `x12` into zeroed 4-byte-aligned `x13`,
 * optionally writing byte `x15` (0x00 or 0x80) immediately after byte `x14-1`.
 * When `x14 % 4 == 0` and `x15 == 0`, no write is performed past `x13 + x14`.
 *
 * @param[in] x12: Source pointer (4-byte aligned).
 * @param[in] x13: Destination pointer (4-byte aligned, pre-zeroed).
 * @param[in] x14: Byte length to copy.
 * @param[in] x15: Optional trailing byte to append (0 for none, 0x80 for pad).
 *
 * Clobbered registers: x5, x6, x7, x12, x13, x16, x17
 */
_copy_bytes_append_opt:
  srli     x16, x14, 2
  andi     x17, x14, 3
  beq      x16, x0, _copy_bytes_tail

_copy_bytes_word_loop:
  lw       x5, 0(x12)
  sw       x5, 0(x13)
  addi     x12, x12, 4
  addi     x13, x13, 4
  addi     x16, x16, -1
  bne      x16, x0, _copy_bytes_word_loop

_copy_bytes_tail:
  bne      x17, x0, _copy_bytes_partial
  beq      x15, x0, _copy_bytes_done
  sw       x15, 0(x13)
  ret

_copy_bytes_partial:
  lw       x5, 0(x12)

  li       x6, 1
  bne      x17, x6, _copy_bytes_rem2
  andi     x5, x5, 0xff
  slli     x6, x15, 8
  or       x5, x5, x6
  sw       x5, 0(x13)
  ret

_copy_bytes_rem2:
  li       x6, 2
  bne      x17, x6, _copy_bytes_rem3
  lui      x7, 0x10
  addi     x7, x7, -1
  and      x5, x5, x7
  slli     x6, x15, 16
  or       x5, x5, x6
  sw       x5, 0(x13)
  ret

_copy_bytes_rem3:
  lui      x7, 0x1000
  addi     x7, x7, -1
  and      x5, x5, x7
  slli     x6, x15, 24
  or       x5, x5, x6
  sw       x5, 0(x13)

_copy_bytes_done:
  ret
