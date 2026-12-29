/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

/**
 * OTBN simulation test for `keymgr_apply_last_strobe`.
 *
 * Exercises all 9 valid contiguous LSB-aligned 8-bit strobes (0x00 .. 0xff),
 * trapping immediately on any mismatch and counting passing checks in x28
 * (expected 27 = 0x1b, non-zero so early ecall cannot vacuously pass).
 */

.section .text.start
main:
  li       x28, 0   /* pass counter (expected 27 = 9 cases * 3 checks) */

  /* Case 0: strobe = 0x00 -> (0x00000000, 0x00000000), count = 0 */
  li       x21, 0x00
  li       x15, 0x11223344
  li       x16, 0x55667788
  jal      x1, keymgr_apply_last_strobe
  li       x2, 0x00000000
  li       x3, 0x00000000
  li       x4, 0
  jal      x1, _check_result

  /* Case 1: strobe = 0x01 -> (0x00000044, 0x00000000), count = 1 */
  li       x21, 0x01
  li       x15, 0x11223344
  li       x16, 0x55667788
  jal      x1, keymgr_apply_last_strobe
  li       x2, 0x00000044
  li       x3, 0x00000000
  li       x4, 1
  jal      x1, _check_result

  /* Case 2: strobe = 0x03 -> (0x00003344, 0x00000000), count = 2 */
  li       x21, 0x03
  li       x15, 0x11223344
  li       x16, 0x55667788
  jal      x1, keymgr_apply_last_strobe
  li       x2, 0x00003344
  li       x3, 0x00000000
  li       x4, 2
  jal      x1, _check_result

  /* Case 3: strobe = 0x07 -> (0x00223344, 0x00000000), count = 3 */
  li       x21, 0x07
  li       x15, 0x11223344
  li       x16, 0x55667788
  jal      x1, keymgr_apply_last_strobe
  li       x2, 0x00223344
  li       x3, 0x00000000
  li       x4, 3
  jal      x1, _check_result

  /* Case 4: strobe = 0x0f (Generate last beat) -> (0x11223344, 0), count = 4 */
  li       x21, 0x0f
  li       x15, 0x11223344
  li       x16, 0x55667788
  jal      x1, keymgr_apply_last_strobe
  li       x2, 0x11223344
  li       x3, 0x00000000
  li       x4, 4
  jal      x1, _check_result

  /* Case 5: strobe = 0x1f -> (0x11223344, 0x00000088), count = 5 */
  li       x21, 0x1f
  li       x15, 0x11223344
  li       x16, 0x55667788
  jal      x1, keymgr_apply_last_strobe
  li       x2, 0x11223344
  li       x3, 0x00000088
  li       x4, 5
  jal      x1, _check_result

  /* Case 6: strobe = 0x3f -> (0x11223344, 0x00007788), count = 6 */
  li       x21, 0x3f
  li       x15, 0x11223344
  li       x16, 0x55667788
  jal      x1, keymgr_apply_last_strobe
  li       x2, 0x11223344
  li       x3, 0x00007788
  li       x4, 6
  jal      x1, _check_result

  /* Case 7: strobe = 0x7f -> (0x11223344, 0x00667788), count = 7 */
  li       x21, 0x7f
  li       x15, 0x11223344
  li       x16, 0x55667788
  jal      x1, keymgr_apply_last_strobe
  li       x2, 0x11223344
  li       x3, 0x00667788
  li       x4, 7
  jal      x1, _check_result

  /* Case 8: strobe = 0xff (Advance last beat) -> (0x11223344, 0x55667788), count = 8 */
  li       x21, 0xff
  li       x15, 0x11223344
  li       x16, 0x55667788
  jal      x1, keymgr_apply_last_strobe
  li       x2, 0x11223344
  li       x3, 0x55667788
  li       x4, 8
  jal      x1, _check_result

  ecall

_check_result:
  beq      x15, x2, _check_lo_ok
  unimp
_check_lo_ok:
  addi     x28, x28, 1
  beq      x16, x3, _check_hi_ok
  unimp
_check_hi_ok:
  addi     x28, x28, 1
  beq      x19, x4, _check_cnt_ok
  unimp
_check_cnt_ok:
  addi     x28, x28, 1
  ret
