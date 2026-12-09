/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

.text
.globl rsa_check_modulus

/**
 * Hardened boolean values.
 *
 * Should match the values in `hardened_asm.h`.
 */
.equ HARDENED_BOOL_TRUE, 0x739
.equ HARDENED_BOOL_FALSE, 0x1d4

/**
 * Check that an RSA modulus is composite and not a power of a prime.
 *
 * Implements the enhanced Miller-Rabin test of FIPS 186-5, Appendix B.3.2, as
 * required for RSA public-key validation by NIST SP 800-89, Section 5.3.3.
 *
 * @param[in]  dmem[rsa_n]: n, odd RSA modulus with N limbs
 * @param[in]  x30: N, number of limbs (N >= 2)
 * @param[in]  w31: all-zero
 * @param[out] x2: HARDENED_BOOL_TRUE if n is composite and not a prime power,
 *                 HARDENED_BOOL_FALSE otherwise
 *
 * Clobbered registers: x2 to x29, x31, w0 to w30
 * Clobbered flag groups: FG0, FG1
 */
rsa_check_modulus:
  # Compute the Montgomery constants for n.
  la  x16, rsa_n
  la  x17, RR
  jal x1, modload

  # Copy n to rsa_d0 and clear rsa_d1.
  li   x8, 2
  li   x9, 31
  la   x12, rsa_n
  la   x13, rsa_d0
  la   x14, rsa_d1
  loop x30, 3
    bn.lid  x8, 0(x12++)
    bn.sid  x8, 0(x13++)
    bn.sid  x9, 0(x14++)

  # n is odd, so n-1 only clears the lowest bit.
  la      x13, rsa_d0
  bn.lid  x8, 0(x13)
  bn.subi w2, w2, 1
  bn.sid  x8, 0(x13)

  # Shift rsa_d0 right until it is odd.
  li x24, 0
  li x9, 3
_rsa_check_modulus_shift:
  la   x13, rsa_d0
  lw   x2, 0(x13)
  andi x2, x2, 1
  bne  x2, x0, _rsa_check_modulus_shift_done
  loop x31, 4
    bn.lid  x8, 0(x13)
    bn.lid  x9, 32(x13)
    bn.rshi w2, w3, w2 >> 1
    bn.sid  x8, 0(x13++)
  bn.lid  x8, 0(x13)
  bn.rshi w2, w31, w2 >> 1
  bn.sid  x8, 0(x13)
  addi    x24, x24, 1
  jal     x0, _rsa_check_modulus_shift
_rsa_check_modulus_shift_done:

  la     x2, work_buf
  li     x3, 31
  bn.sid x3, 0(x2)
  li     x3, 4
  sw     x3, 0(x2)
  sw     x24, 4(x2)

_rsa_check_modulus_round:
  la   x2, work_buf
  lw   x3, 0(x2)
  beq  x3, x0, _rsa_check_modulus_reject
  addi x3, x3, -1
  sw   x3, 0(x2)

  la  x16, r0
  la  x17, rsa_n
  jal x1, gen_witness

  la  x12, r0
  la  x13, r1
  jal x1, rsa_check_modulus_copy
  la  x12, rsa_n
  la  x13, r2
  jal x1, rsa_check_modulus_copy

  la  x10, r1
  la  x11, r2
  jal x1, gcd
  la  x16, r2
  jal x1, is_1
  beq x2, x0, _rsa_check_modulus_reject

  li     x14, 20
  la     x2, work_buf
  bn.lid x14, 0(x2)
  li     x29, 0
  jal    x1, modexp
  li     x14, 20
  la     x2, work_buf
  bn.sid x14, 0(x2)

  la  x16, r0
  jal x1, is_1
  bne x2, x0, _rsa_check_modulus_round
  la  x16, r0
  la  x17, rsa_n
  jal x1, is_pminus1
  bne x2, x0, _rsa_check_modulus_round

  addi x31, x30, -1
  la   x19, r0
  la   x20, RR
  jal  x1, rsa_check_modulus_montmul
  la   x3, r1
  jal  x1, rsa_check_modulus_store

  la x2, work_buf
  lw x25, 4(x2)

_rsa_check_modulus_square:
  addi x31, x30, -1

  la  x12, r0
  la  x13, r2
  jal x1, rsa_check_modulus_copy

  la  x19, r1
  la  x20, r1
  jal x1, rsa_check_modulus_montmul
  la  x3, r1
  jal x1, rsa_check_modulus_store

  li  x8, 4
  li  x9, 3
  li  x10, 4
  li  x11, 2
  la  x16, rsa_n
  la  x19, r1
  la  x21, r0
  jal x1, montmul_mul1

  la  x16, r0
  jal x1, is_1
  bne x2, x0, _rsa_check_modulus_final

  addi x25, x25, -1
  beq  x25, x0, _rsa_check_modulus_last

  la  x16, r0
  la  x17, rsa_n
  jal x1, is_pminus1
  bne x2, x0, _rsa_check_modulus_round
  jal x0, _rsa_check_modulus_square

_rsa_check_modulus_last:
  la  x12, r0
  la  x13, r2
  jal x1, rsa_check_modulus_copy

_rsa_check_modulus_final:
  li      x14, 2
  bn.addi w3, w31, 1
  bn.add  w31, w31, w31
  la      x12, r2
  loop    x30, 4
    bn.lid  x14, 0(x12)
    bn.subb w2, w2, w3
    bn.sid  x14, 0(x12++)
    bn.mov  w3, w31

  la  x12, rsa_n
  la  x13, r0
  jal x1, rsa_check_modulus_copy

  la  x10, r2
  la  x11, r0
  jal x1, gcd
  la  x16, r0
  jal x1, is_1
  beq x2, x0, _rsa_check_modulus_reject

  addi x2, x0, HARDENED_BOOL_TRUE
  ret

_rsa_check_modulus_reject:
  addi x2, x0, HARDENED_BOOL_FALSE
  ret

rsa_check_modulus_copy:
  li   x14, 2
  loop x30, 2
    bn.lid x14, 0(x12++)
    bn.sid x14, 0(x13++)
  ret

rsa_check_modulus_montmul:
  li  x8, 4
  li  x9, 3
  li  x10, 4
  li  x11, 2
  la  x16, rsa_n
  jal x1, montmul
  ret

rsa_check_modulus_store:
  li   x2, 4
  loop x30, 2
    bn.sid x2, 0(x3++)
    addi   x2, x2, 1
  ret
