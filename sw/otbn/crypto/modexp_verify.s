/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

/**
 * Verify-only modular exponentiation routines for `run_rsa_verify`.
 *
 * Provides:
 * - `modexp_65537`: Fixed-exponent F4 = 65537 modular exponentiation for RSA
 *   signature verification.
 * - `modexp`: Unmasked, variable-time modular exponentiation used exclusively
 *   by `rsa_check_modulus` (NIST SP 800-89 public modulus composite check),
 *   where the base, exponent, and modulus are all public.
 * - `montmul_mul1`: Montgomery domain back-conversion.
 *
 * Do NOT use `modexp` from this file with secret exponents.
 */

.text
.globl modexp_65537
.globl modexp
.globl montmul_mul1

/**
 * Helper: compute montmul(x19, x20) mod dmem[x16] and store [w[4+N-1]:w4]
 * to dmem[x21].
 *
 * Clobbers: x2, x5 to x13, x20, x21, x22, w2..w[4+N-1], w24..w30.
 */
_montmul_store:
  jal       x1, montmul
  addi      x2, x8, 0
  loop      x30, 2
    bn.sid    x2, 0(x21++)
    addi      x2, x2, 1
  ret

/**
 * Public (unmasked, variable-time) bigint modular exponentiation.
 *
 * Calculates: dmem[r0] = dmem[r0] ^ dmem[rsa_d0] mod dmem[rsa_n]
 *
 * Used only by `rsa_check_modulus`, where base, exponent, and modulus are all
 * public. Preserves dmem[rsa_n], dmem[RR], dmem[rsa_d0], x30, w1, w20, w31.
 *
 * @param[in] x30: N, number of limbs per bignum
 * @param[in]  w1: Montgomery constant m0'
 * @param[in] w31: all-zero
 */
modexp:
  li        x8, 4
  li        x9, 3
  li        x10, 4
  li        x11, 2
  addi      x31, x30, -1

  /* Convert base A = dmem[r0] to Montgomery domain -> dmem[r1]. */
  la        x16, rsa_n
  la        x19, r0
  la        x20, RR
  la        x21, r1
  jal       x1, _montmul_store

  /* Initialize accumulator dmem[r0] = 1 in Montgomery domain (-M mod R). */
  bn.sub    w2, w2, w2
  la        x3, rsa_n
  la        x4, r0
  loop      x30, 3
    bn.lid    x11, 0(x3++)
    bn.subb   w2, w31, w2
    bn.sid    x11, 0(x4++)

  /* Point x26 to the most-significant 32-bit word of dmem[rsa_d0]. */
  slli      x25, x30, 3
  slli      x26, x30, 5
  addi      x26, x26, -4
  la        x2, rsa_d0
  add       x26, x26, x2

  /* x27 = 0 until the most-significant 1-bit of the exponent is seen. */
  li        x27, 0

_modexp_word_loop:
  lw        x24, 0(x26)
  addi      x26, x26, -4
  bne       x27, x0, _modexp_bits_start
  beq       x24, x0, _modexp_word_next

_modexp_bits_start:
  li        x23, 32

_modexp_bit_loop:
  srli      x28, x24, 31
  slli      x24, x24, 1

  beq       x27, x0, _modexp_check_mul

  /* Square: dmem[r0] = montmul(r0, r0) */
  la        x16, rsa_n
  la        x19, r0
  la        x20, r0
  la        x21, r0
  jal       x1, _montmul_store

_modexp_check_mul:
  beq       x28, x0, _modexp_bit_next
  li        x27, 1

  /* Multiply: dmem[r0] = montmul(r0, r1) */
  la        x16, rsa_n
  la        x19, r0
  la        x20, r1
  la        x21, r0
  jal       x1, _montmul_store

_modexp_bit_next:
  addi      x23, x23, -1
  bne       x23, x0, _modexp_bit_loop

_modexp_word_next:
  addi      x25, x25, -1
  bne       x25, x0, _modexp_word_loop

  /* Convert result out of Montgomery domain into dmem[r0]. */
  la        x16, rsa_n
  la        x19, r0
  la        x21, r0
  jal       x1, montmul_mul1
  ret

/**
 * Bigint modular exponentiation with fixed public exponent F4 = 65537.
 *
 * Returns: C = modexp(A, 65537) = A^65537 mod M
 *
 * @param[in]   x2: dptr_c, dmem pointer to buffer for output C
 * @param[in]  x14: dptr_a, dmem pointer to first limb of input A
 * @param[in]  x16: dptr_M, dmem pointer to first limb of modulus M
 * @param[in]  x17: dptr_RR, dmem pointer to Montgomery constant RR
 * @param[in]  x30: N, number of limbs per bignum
 * @param[in]   w1: m0d', Montgomery constant
 * @param[in]  w31: all-zero
 * @param[out] dmem[dptr_c:dptr_c+N*32] C, A^65537 mod M
 */
modexp_65537:
  li        x8, 4
  li        x9, 3
  li        x10, 4
  li        x11, 2
  addi      x31, x30, -1

  /* Preserve dptr_c in x24 because `_montmul_store` uses x2 as a scratch GPR. */
  addi      x24, x2, 0

  /* Convert A into Montgomery domain: dmem[dptr_a] = montmul(A, RR). */
  addi      x19, x14, 0
  addi      x20, x17, 0
  addi      x21, x14, 0
  jal       x1, _montmul_store

  /* Copy A*R mod M to output buffer dmem[dptr_c] as initial base for squaring. */
  addi      x3, x14, 0
  addi      x21, x24, 0
  loop      x30, 2
    bn.lid    x11, 0(x3++)
    bn.sid    x11, 0(x21++)

  /* 65537 = 2^16 + 1: perform 16 squarings on dmem[dptr_c]. */
  loopi     16, 5
    addi      x19, x24, 0
    addi      x20, x24, 0
    addi      x21, x24, 0
    jal       x1, _montmul_store
    nop

  /* Multiply by A*R: dmem[dptr_c] = montmul(A*R, (A*R)^(2^16)) = A^65537 * R. */
  addi      x19, x14, 0
  addi      x20, x24, 0
  addi      x21, x24, 0
  jal       x1, _montmul_store

  /* Convert back from Montgomery domain: dmem[dptr_c] = montmul(out, 1). */
  addi      x19, x24, 0
  addi      x21, x24, 0
  jal       x1, montmul_mul1

  ret

/**
 * Constant-time conditional bigint subtraction: C = A - x * B.
 */
cond_sub_to_dmem:
  loop      x30, 5
    bn.lid    x9, 0(x16++)
    bn.movr   x11, x8++
    bn.subb   w3, w2, w3
    bn.sel    w2, w2, w3, FG1.C
    bn.sid    x11, 0(x21++)
  ret

/**
 * Constant-time Montgomery modular multiply by one: C = A * R^(-1) mod M.
 */
montmul_mul1:
  bn.mov    w2, w31
  loop      x30, 1
    bn.movr   x10++, x11

  bn.xor    w2, w2, w2
  bn.addi   w2, w2, 1

  addi      x6, x16, 0
  addi      x7, x19, 0

  loop      x30, 4
    addi      x16, x6, 0
    addi      x19, x7, 0
    jal       x1, mont_loop
    bn.mov    w2, w31

  addi      x16, x6, 0
  addi      x19, x7, 0

  bn.sub    w2, w2, w2, FG1
  loop      x30, 3
    bn.lid    x9, 0(x16++)
    bn.movr   x11, x8++
    bn.cmpb   w2, w3, FG1

  li        x8, 4
  li        x10, 4

  addi      x16, x6, 0
  addi      x19, x7, 0

  bn.add    w31, w31, w31, FG0
  jal       x1, cond_sub_to_dmem

  addi      x16, x6, 0
  addi      x19, x7, 0
  bn.add    w31, w31, w31, FG0
  bn.add    w31, w31, w31, FG1
  ret
