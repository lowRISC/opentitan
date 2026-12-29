/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

.globl keymgr_apply_last_strobe

.text

/**
 * Validate a contiguous LSB-aligned 8-bit strobe (`x21`) and mask the 64-bit
 * beat `(x15, x16)` to its valid bytes, returning the number of valid bytes in
 * `x19` (`0..8`). Traps with `unimp` if `x21` is not a valid contiguous
 * LSB-aligned strobe (e.g. non-zero bits above bit 7 or gaps).
 *
 * @param[in]     x21: 8-bit strobe from KEYMGR_STATUS.STRB.
 * @param[in,out] x15: Low 32-bit word of the 64-bit beat (masked in place).
 * @param[in,out] x16: High 32-bit word of the 64-bit beat (masked in place).
 * @param[out]    x19: Number of valid bytes in this beat (0..8).
 *
 * Clobbered registers: x5, x6, x7, x15, x16, x17, x18, x19
 * Clobbered flag groups: none
 */
keymgr_apply_last_strobe:
  /* Reject any bits above bit 7 (fail-closed fall-through to unimp). */
  srli     x5, x21, 8
  beq      x5, x0, _keymgr_strobe_hi_ok
  unimp

_keymgr_strobe_hi_ok:
  /* Reject non-contiguous / non-LSB-aligned strobes: require ((s + 1) & s) == 0. */
  addi     x5, x21, 1
  and      x5, x5, x21
  beq      x5, x0, _keymgr_strobe_contig_ok
  unimp

_keymgr_strobe_contig_ok:
  li       x17, 0       /* mask for low word x15 */
  li       x18, 0       /* mask for high word x16 */
  li       x19, 0       /* valid byte count */
  addi     x5, x21, 0   /* working copy of strobe */

  /* Low 4 bytes (bits 0..3 -> x17), branchless. */
  li       x6, 0xff
  loopi    4, 7
    andi     x7, x5, 1
    add      x19, x19, x7
    sub      x7, x0, x7
    and      x7, x7, x6
    or       x17, x17, x7
    slli     x6, x6, 8
    srli     x5, x5, 1  /* End of loop */

  /* High 4 bytes (bits 4..7 -> x18), branchless. */
  li       x6, 0xff
  loopi    4, 7
    andi     x7, x5, 1
    add      x19, x19, x7
    sub      x7, x0, x7
    and      x7, x7, x6
    or       x18, x18, x7
    slli     x6, x6, 8
    srli     x5, x5, 1  /* End of loop */

  and      x15, x15, x17
  and      x16, x16, x18
  ret
