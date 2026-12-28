/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

.include "mldsa87.inc"

.globl zeroize
.globl unmask_boolean
.globl unmask_arithmetic
.globl fatal_error
.globl check_wdr_nonzero_w25
.globl check_wdr_eq_w25_w26
.globl check_poly_nonzero_x22
.globl poly_digest_x22
.globl check_64b_nonzero_x22

.text

/**
 * Set n 256-bit DMEM words to 0.
 *
 * @param[in] x20: DMEM address of the first 256-bit word.
 * @param[in] x21: n, number of 256-bit to be set to 0.
 */
zeroize:
  addi x22, x0, 31
  loop x21, 1
    bn.sid x22, 0(x20++)
    /* End of loop */
  ret

/**
 * Unmask n vectors of 8 Boolean-shared coefficients in-place.
 *
 * CAUTION: INSECURE! Only use for testing purposes.
 *
 * @param[in] x20: DMEM address of the first share.
 * @param[in] x21: DMEM address of the second share.
 * @param[in] x22: n, Number of 8-coefficients vectors to unmask.
 */
unmask_boolean:
  addi x23, x0, 0
  addi x24, x0, 1
  loop x22, 4
    bn.lid x23, 0(x20)
    bn.lid x24, 0(x21++)
    bn.xor w0, w0, w1
    bn.sid x23, 0(x20++)
    /* End of loop */
  ret

/**
 * Unmask n vectors of 8 arithmetically shared coefficients in-place.
 *
 * CAUTION: INSECURE! Only use for testing purposes.
 *
 * @param[in] x20: DMEM address of the first share.
 * @param[in] x21: DMEM address of the second share.
 * @param[in] x22: n, Number of 8-coefficients vectors to unmask.
 */
unmask_arithmetic:
  addi x23, x0, 0
  addi x24, x0, 1
  loop x22, 4
    bn.lid x23, 0(x20)
    bn.lid x24, 0(x21++)
    bn.addvm.8s w0, w0, w1
    bn.sid x23, 0(x20++)
    /* End of loop */
  ret

/**
 * Assert that a 1024-byte (32-WDR) buffer at DMEM[x22] is not all-zero.
 *
 * On return, x22 is advanced by 1024. Clobbers w0, w25, x20, FG0.
 *
 * @param[in,out] x22: DMEM address of 1024-byte buffer (returns x22 + 1024).
 */
check_poly_nonzero_x22:
  bn.xor w25, w25, w25
  loopi 32, 2
    bn.lid x0, 0(x22++)
    bn.or w25, w25, w0
  /* Fall through to check_wdr_nonzero_w25 (preserves x22 = start + 1024). */

/**
 * Assert that `w25 != 0`; trap via `fatal_error` otherwise.
 *
 * Only used for pure fault-detection invariants (always non-zero on unfaulted
 * execution), so a single FG0 check suffices under a single-fault model.
 * Clobbers x20, FG0.
 *
 * @param[in] w25: 256-bit value to check.
 */
check_wdr_nonzero_w25:
  bn.cmp w25, w31, FG0
  csrrs x20, FG0, x0
  andi x20, x20, 0x8
  bne x20, x0, fatal_error
  ret

/**
 * Assert that `w25 == w26`; trap via `fatal_error` otherwise.
 *
 * Only used for pure fault-detection invariants (always equal on unfaulted
 * execution), so a single FG0 check suffices under a single-fault model.
 * Clobbers x20, x21, FG0.
 *
 * @param[in] w25: First 256-bit value.
 * @param[in] w26: Second 256-bit value.
 */
check_wdr_eq_w25_w26:
  bn.cmp w25, w26, FG0
  csrrs x20, FG0, x0
  andi x20, x20, 0x8
  addi x21, x0, 0x8
  bne x20, x21, fatal_error
  ret

/**
 * Assert that a 64-byte (2-WDR) buffer at DMEM[x22] is not all-zero.
 *
 * Clobbers w0, w25, x20, FG0.
 *
 * @param[in] x22: DMEM address of 64-byte buffer.
 */
check_64b_nonzero_x22:
  addi x20, x0, 25
  bn.lid x0, 0(x22)
  bn.lid x20, 32(x22)
  bn.or w25, w25, w0
  jal x0, check_wdr_nonzero_w25

/**
 * Compute an order-sensitive 256-bit rotate-XOR digest of a 1024-byte
 * polynomial buffer at DMEM[x22] into `w25`.
 *
 * On return, x22 is advanced by 1024. Clobbers w0, w25.
 *
 * @param[in,out] x22: DMEM address of 1024-byte buffer (returns x22 + 1024).
 * @param[out]    w25: 256-bit digest.
 */
poly_digest_x22:
  bn.xor w25, w25, w25
  loopi 32, 3
    bn.lid x0, 0(x22++)
    bn.rshi w25, w25, w25 >> 1
    bn.xor w25, w25, w0
  ret

/** Fatal error sink. */
fatal_error:
  unimp
  unimp
  unimp
