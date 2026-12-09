/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

# Masked small-prime product sieve for RSA key generation.
#
# Precomputes SIEVE_NUM_WORDS consecutive 255-bit odd products of small primes
# M_0..M_{K-1} < 2^255 (covering all 228 odd primes from 3 through 1447). For
# each candidate prime p and each bucket M_j reached, a fresh single-use
# blinding factor r_j in (Z/M_j Z)* is sampled using a multiplicative one-time
# pad v so `gcd_256` never observes r_j, and p is folded modulo M_j with both
# r_j and a fresh additive mask s before testing coprimality via `gcd_256`.

.text
.globl gcd_256
.globl sieve_init
.globl sieve_init_k
.globl sieve_check_candidate
.globl sieve_check_candidate_k

# Hard invariants on SIEVE_NUM_WORDS:
#   1. Must be <= 8 so `sieve_m` and `sieve_m0inv` fit in the 256B aliased
#      upper halves of `rsa_n` and `RR` in `run_rsa_mem.s`.
#   2. Must be <= 9 so the 42-bit primorial P_37 in `sieve_init` remains an
#      exact primality test (every composite odd q < 41^2 = 1681 has a prime
#      factor <= 37; K = 8 ends at prime 1447, next prime 1451).
.equ SIEVE_NUM_WORDS, 8

/**
 * Constant-time coprimality test for two 256-bit integers via binary GCD.
 *
 * Precondition: `w25` is odd and non-zero.
 *
 * Every iteration with `a > 0` halves `a` (if even) or replaces `(a, b)` with
 * `(|a - b| / 2, min(a, b))` (if odd), strictly at least halving `a * b` while
 * preserving `gcd(a, b)` and keeping `b` odd. Once `a == 0`, `(0, gcd)` is a
 * fixed point. When `a * b < 2^x3`, `x3` branchless iterations always
 * terminate with `w25 == gcd(a, b)` in constant time.
 *
 * @param[in]   x3: fixed iteration count (must satisfy a * b < 2^x3)
 * @param[in]  w24: a, arbitrary 256-bit unsigned integer
 * @param[in]  w25: b, odd non-zero 256-bit unsigned integer
 * @param[in]  w31: all-zero
 * @param[out]  x2: 1 if gcd(a, b) == 1, else 0
 *
 * Clobbered registers: x2, w24, w25, w26, w27
 * Clobbered flag groups: FG0, FG1
 */
gcd_256:
  loop    x3, 8
    bn.sub  w27, w25, w24
    bn.sub  w26, w24, w25, FG0
    bn.add  w24, w24, w31, FG1
    bn.sel  w27, w27, w26, FG0.C
    bn.sel  w26, w24, w25, FG0.C
    bn.sel  w25, w26, w25, FG1.L
    bn.sel  w24, w27, w24, FG1.L
    bn.rshi w24, w31, w24 >> 1

  bn.subi w26, w25, 1
  csrrs   x2, FG0, x0
  andi    x2, x2, 8
  srli    x2, x2, 3
  ret

/**
 * Single-limb Montgomery reduction modulo a 255-bit odd modulus M < 2^255.
 *
 * Computes w26 = (w27 * 2^256 + w26) * 2^-256 mod M.
 * Because M < 2^255 and callers maintain w27 < 2^255, the result satisfies
 * w26 < 2^256 without overflow, and w26 <= M whenever w27 == 0.
 *
 * @param[in]  w20: M, odd modulus < 2^255
 * @param[in]  w21: m0' = -M^-1 mod 2^256
 * @param[in]  w26: lo, low 256 bits of dividend
 * @param[in]  w27: hi, high 256 bits of dividend (< 2^255)
 * @param[out] w26: reduced result
 *
 * Clobbered registers: w22 to w27
 * Clobbered flag groups: FG0
 */
mont_red_zero_hi:
  bn.mov  w27, w31
mont_red_256:
  bn.mov  w22, w27
  bn.mov  w23, w26
  bn.mov  w24, w23
  bn.mov  w25, w21
  jal     x1, mul256_w24xw25
  bn.mov  w24, w26
  bn.mov  w25, w20
  jal     x1, mul256_w24xw25
  bn.add  w26, w26, w23
  bn.addc w26, w27, w22
  ret

/**
 * Normalize `w26 < 2^256` into [0, M) via Montgomery reduction with hi = 0.
 */
mont_red_norm:
  jal     x1, mont_red_zero_hi
  bn.addm w24, w26, w31
  ret

/**
 * Sample a 256-bit integer statistically uniform (< 2^-256 bias) in [0, M).
 *
 * Reduces a 511-bit uniform random integer from URND modulo M via two
 * Montgomery reductions and a final modular addition with zero.
 *
 * @param[in]  w20: M, odd modulus < 2^255
 * @param[in]  w21: m0' = -M^-1 mod 2^256
 * @param[in]  MOD: M
 * @param[in]  w31: all-zero
 * @param[out] w24: uniform integer in [0, M)
 *
 * Clobbered registers: w22 to w27
 * Clobbered flag groups: FG0
 */
sample_mod_m:
  bn.wsrr w26, URND
  bn.wsrr w27, URND
  bn.rshi w27, w31, w27 >> 1
  jal     x1, mont_red_256
  jal     x0, mont_red_norm

/**
 * Precompute SIEVE_NUM_WORDS consecutive 255-bit odd small-prime products
 * M_0..M_{K-1} < 2^255 and their Montgomery constants -M_j^-1 mod 2^256.
 *
 * Maintains the 42-bit primorial P_37 = prod_{3 <= p <= 37} p in w18;
 * an odd integer q < 41^2 = 1681 is prime iff gcd(P_37, q) == 1.
 *
 * @param[in]  w31: all-zero
 * @param[out] dmem[sieve_m]:     M_0..M_{K-1}
 * @param[out] dmem[sieve_m0inv]: (-M_j^-1 mod 2^256) for j = 0..K-1
 *
 * Clobbered registers: x2, x3, x8 to x13, w17 to w27
 * Clobbered flag groups: FG0, FG1
 */
sieve_init:
  addi    x13, x0, SIEVE_NUM_WORDS
# Entry point taking bucket count K in x13 (1 <= x13 <= SIEVE_NUM_WORDS).
sieve_init_k:
  # P_37 < 2^42 and q < 2^11 => P_37 * q < 2^53 < 2^54.
  li      x3, 54
  la      x10, sieve_m
  la      x11, sieve_m0inv
  li      x12, 0
  li      x8, 19
  li      x9, 21

  bn.addi w17, w31, 3
  bn.addi w18, w31, 1
  bn.addi w19, w31, 1

_sieve_init_loop:
  bn.mov  w24, w18
  bn.mov  w25, w17
  jal     x1, gcd_256
  beq     x2, x0, _sieve_init_next_q

  # Multiply M_cur * q and test whether the product fits in 255 bits.
  bn.mov  w24, w19
  bn.mov  w25, w17
  jal     x1, mul256_w24xw25
  bn.rshi w27, w27, w26 >> 255
  bn.cmp  w27, w31
  csrrs   x2, FG0, x0
  andi    x2, x2, 8
  beq     x2, x0, _sieve_init_store

  bn.mov  w19, w26
  bn.subi w27, w17, 38
  bn.sel  w18, w26, w18, FG0.C
  jal     x0, _sieve_init_next_q

_sieve_init_store:
  bn.sid  x8, 0(x10++)
  bn.mov  w20, w19
  jal     x1, nr_inv
  bn.sub  w21, w31, w21
  bn.sid  x9, 0(x11++)

  addi    x12, x12, 1
  beq     x12, x13, _sieve_init_done
  bn.mov  w19, w17

_sieve_init_next_q:
  bn.addi w17, w17, 2
  jal     x0, _sieve_init_loop

_sieve_init_done:
  ret

/**
 * Masked small-prime trial division for a candidate prime in `rsa_n`.
 *
 * For each 255-bit product M_j in `sieve_m`, samples a fresh single-use
 * blinding factor r_j in (Z/M_j Z)* (blinded with a fresh one-time pad v
 * during `gcd_256(u * v * R^-1, M_j) == 1` so r_j = u is never exposed to
 * `gcd_256` and never reused across candidates) and folds `rsa_n` with a fresh
 * additive mask s in [0, M_j):
 *
 *   t = (r_j * p * R^-(N+1)) mod M_j
 *
 * Because gcd(r_j, M_j) = gcd(R, M_j) = 1, we have gcd(t, M_j) = gcd(p, M_j).
 * For every surviving prime p (coprime to M_j), the pair
 * (u * v * R^-1, u * p * R^-(N+1)) is information-theoretically uniform over
 * (Z/M_j Z)* x (Z/M_j Z)* and independent of p, so `gcd_256` leaks zero bits
 * of p. Composite candidates are immediately discarded and replaced by fresh
 * independent random draws.
 *
 * Preserves x26, x27, x28, x30, and w31.
 *
 * @param[in]  dmem[rsa_n]:       candidate prime p (x30 limbs, x30 <= 8)
 * @param[in]  dmem[sieve_m]:     M_0..M_{K-1}
 * @param[in]  dmem[sieve_m0inv]: (-M_j^-1 mod 2^256)
 * @param[in]  x30: N, number of limbs of candidate prime
 * @param[in]  w31: all-zero
 * @param[out]  x2: 1 if coprime to all sieve primes (3..1447), else 0
 *
 * Clobbered registers: x2 to x4, x8 to x15, w17 to w27, MOD
 * Clobbered flag groups: FG0, FG1
 */
sieve_check_candidate:
  addi    x13, x0, SIEVE_NUM_WORDS
# Entry point taking bucket count K in x13 (1 <= x13 <= SIEVE_NUM_WORDS).
sieve_check_candidate_k:
  # All inputs satisfy a < M_j < 2^255 and b = M_j < 2^255 => a * b < 2^510.
  li      x3, 510
  la      x10, sieve_m
  la      x11, sieve_m0inv
  li      x8, 20
  li      x9, 21
  li      x15, 24

_sieve_check_word:
  bn.lid  x8, 0(x10++)
  bn.lid  x9, 0(x11++)
  bn.wsrw MOD, w20

  # Sample a fresh single-use r_j in (Z/M_j Z)* without exposing r_j to gcd_256.
_sieve_sample_r:
  jal     x1, sample_mod_m
  bn.mov  w19, w24
  jal     x1, sample_mod_m
  bn.wsrr w25, URND
  bn.mov  w25, w19
  jal     x1, mul256_w24xw25
  bn.wsrr w25, URND
  jal     x1, mont_red_256
  bn.addm w24, w26, w31
  bn.wsrr w25, URND
  bn.mov  w25, w20
  jal     x1, gcd_256
  beq     x2, x0, _sieve_sample_r

  # Fresh additive mask s in [0, M_j) tracked across Montgomery reductions.
  jal     x1, sample_mod_m
  bn.mov  w17, w24
  bn.mov  w18, w24

  # Fold p limb-by-limb: acc = (r_j * p + s) * R^-N mod M_j.
  # Randomize w25 before/after loading r_j to break M_j <-> r_j <-> m0'_j HD.
  la      x4, rsa_n
  loop    x30, 12
    bn.lid  x15, 0(x4++)
    bn.wsrr w25, URND
    bn.mov  w25, w19
    jal     x1, mul256_w24xw25
    bn.wsrr w25, URND
    bn.add  w26, w26, w17
    bn.addc w27, w27, w31
    jal     x1, mont_red_256
    bn.mov  w17, w26
    bn.mov  w26, w18
    jal     x1, mont_red_zero_hi
    bn.mov  w18, w26

  # Finalize both shares into [0, M_j) and unmask t = (acc - mask_acc) mod M_j.
  bn.mov  w26, w17
  jal     x1, mont_red_norm
  bn.mov  w17, w24

  bn.mov  w26, w18
  jal     x1, mont_red_norm
  bn.mov  w18, w24

  bn.subm w24, w17, w18
  bn.mov  w25, w20
  jal     x1, gcd_256
  beq     x2, x0, _sieve_check_done

  addi    x13, x13, -1
  bne     x13, x0, _sieve_check_word

_sieve_check_done:
  # Overwrite residual secret blinding factor and folded shares before return.
  bn.wsrr w17, URND
  bn.wsrr w18, URND
  bn.wsrr w19, URND
  ret
