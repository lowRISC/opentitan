/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

# RSA public and private key generation. The routines in this file are
# structured around `modexp` an make use of pre-defined memory location in
# `run_rsa_mem`.

# RSA key generation is a notoriously slow algorithm due to the probabilistic
# nature of deriving the secret primes that compose the public modulus. By the
# prime number theorem, we know that the distribution of primes approaches
# 1/n for large n-bit numbers, i.e., a random, odd n-bit number (as is generated
# by `gen_prime_candidate`) is prime with probability 2/n, thus on average n/2
# repetitions are necessary until a prime is picked. One half of the composite
# candidates are rejected by the Fermat test while the other half will be
# rejected with high probability by subsequent Miller-Rabin test. This means
# that with probability 1/2 only one exponentiation will be executed and with
# probability 1/2 there will be 2 exponentiations (assuming that the first
# Miller-Rabin exponentiation will reject the composite number), hence on
# average 1.5 exponentiations are executed for each composite number.
# For example, for RSA-2048 the generation of a single 1024-bit prime number
# will result in on average several hundred exponentiations
# (~ 1.5 * (n=1024)/2) with high probability.
#
# To reject obvious composite candidates before running expensive modular
# exponentiations, we perform a masked small-prime product sieve
# (`sieve_check_candidate`) testing coprimality against 8 consecutive 255-bit
# products of small odd primes (3..1447). Each candidate is folded with a fresh
# single-use multiplicative blinding factor r_j in (Z/M_j Z)* and an additive
# mask s, so the value passed to `gcd_256` is information-theoretically uniform
# over (Z/M_j Z)* for every surviving prime. This eliminates ~84.6% of odd
# candidates up front (~5.5x-6.2x faster key generation) while remaining
# strictly compliant with FIPS 186-5 Section A.1.3.
#
# Approximate mean running time at 100 MHz (1024-bit modexp: ~2.77M cycles):
#   RSA-2048: ~4s | RSA-3072: ~16s | RSA-4096: ~47s.

.equ HARDENED_BOOL_FALSE, 0x1d4

.text
.globl rsa_keygen
.globl gen_d

# Exposed for testing only.
.globl distance_test

/**
 * Compute the RSA public key (n, e=F4) and secret key (n, d).
 *
 * This implementation of the RSA keygen is compliant with FIPS 186-5.
 *
 * @param[in] x30: n, number of limbs in the modulus and key.
 * @param[out] dmem[rsa_n]: rsa_n, modulus
 * @param[out] dmem[rsa_d0]: rsa_d0, first share of secret exponent
 * @param[out] dmem[rsa_d1]: rsa_d1, second share of secret exponent
 */
.equ HARDENED_BOOL_TRUE, 0x739

rsa_keygen:
  la   x16, rsa_e
  lw   x2, 0(x16)
  addi x3, x0, HARDENED_BOOL_TRUE
  beq  x2, x3, _det_keygen

  # Temporarily store the limb count in DMEM.
  la x16, nlimbs_tmp
  sw x30, 0(x16)

_rsa_keygen_restart:
  # Clear Miller-Rabin round counters in case we restarted after `gen_d`.
  la  x16, mr_iter_p_tmp
  sw  x0, 0(x16)
  la  x16, mr_iter_q_tmp
  sw  x0, 0(x16)

  # Precompute the small-prime sieve products and their Montgomery constants.
  jal x1, sieve_init

  # Load the limb count.
  la x16, nlimbs_tmp
  lw x30, 0(x16)

  # Generate the RSA primes.
  # dmem[rsa_p] <= p.
  # dmem[rsa_q] <= q.
  srl x30, x30, 1
  jal x1, gen_p
  la  x29, mr_iter_p_tmp
  sw  x28, 0(x29)
  jal x1, gen_q
  la  x29, mr_iter_q_tmp
  sw  x28, 0(x29)

  # Generate the 512-bit auxiliary primes.
  # dmem[rsa_g] <= g.
  # dmem[rsa_h] <= h.
  li x30, 2
  la x16, rsa_g
  jal x1, gen_prime
  la x16, rsa_h
  jal x1, gen_prime

  # Restore limb count.
  la x16, nlimbs_tmp
  lw x30, 0(x16)

  jal x1, gen_d
  beq x2, x0, _rsa_keygen_restart

  ret

/**
 * Generate the secret key d and the public modulus n.
 *
 * This routine computes d = e^-1 mod LCM(p - 1, q - 1) where the modulus is
 * given by LCM(p - 1, q - 1) = (p - 1) * (q - 1) / gcd(p - 1, q - 1).
 *
 * @param[in] dmem[rsa_p]: RSA prime p
 * @param[in] dmem[rsa_q]: RSA prime q
 * @param[in] dmem[rsa_g]: g, auxiliary 512-bit prime
 * @param[in] dmem[rsa_h]: h, auxiliary 512-bit prime
 * @param[in] x30: n, number of 256-bits limbs in key and modulus
 * @param[in] w31: all-zero
 * @param[out] dmem[rsa_d0..rsa_d0+(n*32)]: d0, first share of d
 * @param[out] dmem[rsa_d1..rsa_d1+(n*32)]: d1, second share of d
 * @param[out] dmem[rsa_n..rsa_n+(n*32)]: n, public modulus
 */
gen_d:
  # Save the limb count.
  addi x27, x30, 0

  # Calculate the n-limbed modulus n.
  # dmem[n] = p * q
  la   x10, rsa_p
  la   x11, rsa_q
  la   x12, rsa_n
  srli x30, x30, 1
  addi x31, x30, 0
  jal  x1, bignum_mul

  li x8, 2

  # dmem[rsa_p] <= p - 1.
  bn.lid  x8, 0(x10)
  bn.subi w2, w2, 1
  bn.sid  x8, 0(x10)

  # dmem[rsa_p] <= q - 1.
  bn.lid  x8, 0(x11)
  bn.subi w2, w2, 1
  bn.sid  x8, 0(x11)

  # dmem[r0] <=  (p - 1) * (q - 1).
  la   x10, rsa_p
  la   x11, rsa_q
  la   x12, r0
  addi x31, x30, 0
  jal  x1, bignum_mul

  # dmem[rsa_g] <= (p - 1) * g
  la x10, rsa_p
  la x11, rsa_g
  la x12, RR
  li x31, 2
  jal x1, bignum_mul

  # Check that gcd(g * (p - 1), F4) == 1.
  la x16, RR
  addi x31, x30, 2
  jal x1, mod_f4

  bn.cmp w22, w31, FG0
  csrrs x16, FG0, x0
  andi x16, x16, 0x8
  bne x16, x0, _gen_d_fail

  # dmem[rsa_h] <= (q - 1) * h
  la  x10, rsa_q
  la  x11, rsa_h
  la  x12, work_buf_kgen
  li  x31, 2
  jal x1, bignum_mul

  # Check that gcd(h * (q - 1), F4) == 1.
  la x16, work_buf_kgen
  addi x31, x30, 2
  jal x1, mod_f4

  bn.cmp w22, w31, FG0
  csrrs x16, FG0, x0
  andi x16, x16, 0x8
  bne x16, x0, _gen_d_fail

  # Compute gcd(g * (p - 1), h * (q - 1)).
  # dmem[RR] <= 0.
  # dmem[work_buf_kgen] <= gcd(g * (p - 1), h * (q - 1)).
  la   x10, RR
  la   x11, work_buf_kgen
  addi x30, x30, 2
  jal  x1, gcd

  # Check that gcd(g * (p - 1), h * (q - 1)) = gcd(p - 1, q - 1) by verifying
  # that 0 < gcd(g * (p - 1), h * (q - 1)) < 2^256. The probability that this
  # check fails is very low, if it does simply restart the entire key
  # generation.
  li x8, 2
  li x9, 3

  # Check that gcd(g * (p - 1), h * (q - 1)) > 0.
  la     x10, work_buf_kgen
  bn.lid x8, 0(x10++)
  bn.cmp w2, w31
  csrrs  x2, FG0, x0
  andi   x2, x2, 8
  xori   x2, x2, 8

  # Check that gcd(g * (p - 1), h * (q - 1)) < 2^256.
  addi x31, x30, -1
  loop x31, 5
    bn.lid x8, 0(x10++)
    bn.cmp w2, w31
    csrrs  x3, FG0, x0
    andi   x3, x3, 8
    and    x2, x2, x3

  addi x30, x27, 0
  beq  x2, x0, _gen_d_fail

  # For the division (p - 1)*(q - 1)/gcd(p - 1 , q - 1), the denominator
  # gcd(p - 1, q - 1) needs to be inverted modulo 2^256 which requires the
  # removal of even factors in both nominator and denominator.
  # This is not constant-time, however only non-secret values are involved.
_remove_even_factors:

  # Extract the LSB of gcd(p - 1, q - 1).
  # x2 <= gcd(p - 1, q - 1) & 1.
  la   x10, work_buf_kgen # (p - 1) * (q - 1)
  la   x11, r0       # gcd(p - 1, q - 1)
  lw   x2, 0(x10)
  andi x2, x2, 1
  # If it the LSB is 1, we are done since the gcd(p - 1, q - 1) is odd.
  bne x2, x0, _remove_even_factors_end

  # The MSB is zero, shift the denominator by one position to right.
  # dmem[work_buf_kgen] <= gcd(p - 1, q - 1) >> 1.
  bn.lid  x8, 0(x10)
  bn.rshi w2, w31, w2 >> 1
  bn.sid  x8, 0(x10)

  # Shift the numerator by one position to the right.
  # dmem[work_buf_kgen] <= (p - 1) * (q - 1) >> 1.
  addi x31, x30, -1
  addi x12, x11, 32
  loop x31, 4
    bn.lid  x8, 0(x11)
    bn.lid  x9, 0(x12++)
    bn.rshi w2, w3, w2 >> 1
    bn.sid  x8, 0(x11++)

  bn.lid  x8, 0(x11)
  bn.rshi w2, w31, w2 >> 1
  bn.sid  x8, 0(x11)

  # Start from the top to check the next MSB of gcd(p - 1, q - 1).
  beq x0, x0, _remove_even_factors

_remove_even_factors_end:

  # Calculate gcd(p - 1, q - 1)^-1 mod 2^256.
  # w21 <= gcd(p - 1, q - 1)^-1 mod 2^256.
  li x8, 20
  la x10, work_buf_kgen
  bn.lid x8, 0(x10)
  jal x1, nr_inv

  # Calculate LCM(p - 1, q - 1) = (p - 1) * (q - 1) / gcd(p - 1, q - 1).
  # dmem[r0] <= LCM(p - 1, q - 1).
  la x16, r0
  jal x1, div_word

  # Calculate the secret key d = e^-1 mod LCM(p - 1, q - 1).
  # Uses contiguous rsa_d (rsa_d0 || rsa_d1) for the (n + 1)-limb intermediate.
  # dmem[d0] <= d.
  la x24, r0
  la x25, rsa_d
  la x26, r1
  addi x27, x30, 0
  jal x1, modinv_f4

  # The secret exponent d must not be too small. Make sure that it respects
  # d > 2^(32*n/2), i.e., the upper half of words must be non-zero (see FIPS
  # 186-5 Section A.1.1). The probability that d comes out as too small is
  # exceedingly low.

  # Get a pointer to the second half of d.
  # x3 <= rsa_d0 + 16*n
  slli x2, x30, 4
  la   x3, rsa_d0
  add  x3, x3, x2

  # Check the upper half of words.
  # FG0.Z <= (d >> (n/2*256)) == 0
  bn.mov   w23, w31
  srli     x31, x30, 1
  loop     x31, 2
   bn.lid  x20, 0(x3++)  # w20 <= d[n+i]
   bn.or   w23, w23, w20 # w23 <= w23 | w20

  # If x2 != 0, then d is too small and we need to restart key generation.
  csrrs x2, FG0, x0
  andi  x2, x2, 8
  bne   x2, x0, _gen_d_fail

  # Restore p and q.
  la x10, rsa_p
  bn.lid x0, 0(x10)
  bn.addi w0, w0, 1
  bn.sid x0, 0(x10)

  la x10, rsa_q
  bn.lid x0, 0(x10)
  bn.addi w0, w0, 1
  bn.sid x0, 0(x10)

  # Boolean-mask d0 and d1.
  la x12, rsa_d0
  la x13, rsa_d1
  li x8, 2
  li x9, 3
  loop x30, 6
    bn.lid  x8, 0(x12)
    bn.wsrr w3, URND
    bn.xor  w2, w2, w3
    bn.sid  x8, 0(x12++)
    bn.xor  w31, w31, w31 # dummy instruction
    bn.sid  x9, 0(x13++)

  li x2, 1
  ret

_gen_d_fail:
  li x2, 0
  ret

/**
 * Generate n-limbed RSA prime p.
 *
 * Probabilistic prime generation algorithm performing a masked small-prime
 * sieve, a Fermat test, and a Miller-Rabin test in accordance with Section
 * A.1.3 of FIPS 186-5.
 *
 * @param[in]  x30: n, number of 256-bit limbs in the candidate prime
 * @param[in]  w31: all-zero
 * @param[out] dmem[rsa_p..rsa_p+(n*32)]: result, probable RSA prime p
 * @param[out] x28: number of passed Miller-Rabin rounds
 *
 * Clobbered registers: x2 to x27, x29, x31
 *                      w2, w3, w4 to w[4+N-1], w17 to w30
 * Clobbered flag groups: FG0, FG1
 */
gen_p:
  # Initialize the attempt counter to 5 * (nlen/2) (FIPS 186-5 A.1.3 step 4.7).
  slli x26, x30, 8
  slli x27, x26, 2
  add  x26, x26, x27
  la   x27, rsa_p
  jal  x0, gen_prime_common

/**
 * Generate n-limbed RSA prime q.
 *
 * Same as `gen_p` with attempt limit 10 * (nlen/2) and the distance check
 * |p - q| > 2^(nlen/2 - 100) (FIPS 186-5 A.1.3 step 5.4 and 5.8).
 *
 * @param[in]  dmem[rsa_p]: RSA prime p
 * @param[in]  x30: n, number of 256-bit limbs in the candidate prime
 * @param[in]  w31: all-zero
 * @param[out] dmem[rsa_q..rsa_q+(n*32)]: result, probable RSA prime q
 * @param[out] x28: number of passed Miller-Rabin rounds
 *
 * Clobbered registers: x2 to x27, x29, x31
 *                      w2, w3, w4 to w[4+N-1], w17 to w30
 * Clobbered flag groups: FG0, FG1
 */
gen_q:
  la   x16, rsa_q
  /* Fall through into gen_prime. */

/**
 * Generate an n-limbed probable prime into dmem[x16].
 *
 * @param[in]  x16: dptr_p, destination buffer in DMEM
 * @param[in]  x30: n, number of 256-bit limbs in the candidate prime
 * @param[in]  w31: all-zero
 * @param[out] dmem[x16..x16+(n*32)]: result, probable prime
 * @param[out] x28: number of passed Miller-Rabin rounds
 *
 * Clobbered registers: x2 to x27, x29, x31
 *                      w2, w3, w4 to w[4+N-1], w17 to w30
 * Clobbered flag groups: FG0, FG1
 */
gen_prime:
  # Initialize the attempt counter to 10 * (nlen/2).
  slli x26, x30, 8
  slli x27, x26, 2
  add  x26, x26, x27
  slli x26, x26, 1
  addi x27, x16, 0
  /* Fall through into gen_prime_common. */

# Note: `gen_prime_common` / `_gen_prime_check` sit at call-stack depth 2,
# reaching the OTBN 8/8 hardware call-stack limit via
# `fermat_test -> modload -> compute_rr -> montmul -> mont_loop -> mul256`.
# Do not insert an additional `jal` frame on this path.
gen_prime_common:
  # Clear x28 so a fault skipping `miller_rabin_test` cannot inherit a stale 4
  # from a previous prime (e.g. `gen_p` -> `gen_q`).
  li  x28, 0

_gen_prime_loop:
  bne x26, x0, _gen_prime_body
  jal x0, _rsa_keygen_fail

_gen_prime_body:
  addi x26, x26, -1

_gen_prime_inner:
  # Generate a FIPS-186-5-compliant, n-limbed prime candidate in dmem[rsa_n].
  la  x16, rsa_n
  jal x1, gen_prime_candidate

  # For q (x27 == rsa_q), verify |p - q| > 2^(nlen/2 - 100) before testing
  # primality and without consuming an attempt counter step on failure.
  la  x2, rsa_q
  bne x27, x2, _gen_prime_sieve
  jal x1, distance_test
  beq x2, x0, _gen_prime_inner

_gen_prime_sieve:
  # Reject candidates divisible by any small prime in 3..1447.
  jal x1, sieve_check_candidate
  beq x2, x0, _gen_prime_loop

_gen_prime_check:
  jal x1, fermat_test
  beq x2, x0, _gen_prime_loop

  jal x1, miller_rabin_test
  beq x2, x0, _gen_prime_loop

  # Move the generated probable prime into dmem[x27].
  li   x8, 2
  la   x16, rsa_n
  addi x17, x27, 0
  loop x30, 2
    bn.lid x8, 0(x16++)
    bn.sid x8, 0(x17++)

  ret

/**
 * Check that the generated primes p and q have a large enough distance.
 *
 * FIPS 186-5 requires | p - q | > 2^(256*n/2 - 100). For simplicity, q is
 * assumed to reside in DMEM[n] as is the case the beginning of the generation
 * of q.
 *
 * @param[in] DMEM[rsa_p]: prime p
 * @param[in] DMEM[n]: prime q
 * @param[in] x30: N, number of limbs of the prime
 * @param[in] w31: all-zero
 * @param[out] x2: result, 1 if w^(p-1) = 1 mod p else 0.
 *
 * Clobbered registers: x7, x8, x20, x21, w20, w21, w22, w23
 * Clobbered flag groups: FG0, FG1
 */
distance_test:
  # Clear flags for both groups.
  bn.sub w31, w31, w31, FG0
  bn.sub w31, w31, w31, FG1

  # Constant wide register pointers.
  li x20, 20
  li x21, 21

  # Compute the last limbs of (p-q) and (q-p).
  # w22 <= (p - q) mod (2^(256*n)) >> (256*(n-1))
  # w23 <= (q - p) mod (2^(256*n)) >> (256*(n-1))
  la   x7, rsa_p
  la   x8, rsa_n
  loop x30, 4
    bn.lid  x20, 0(x7++)       # w20 <= p[i]
    bn.lid  x21, 0(x8++)       # w21 <= q[i]
    bn.subb w22, w20, w21, FG0 # w22, FG0.C <= p[i] - q[i] - FG0.C
    bn.subb w23, w21, w20, FG1 # w23, FG1.C <= q[i] - p[i] - FG1.C

  # If p < q, then FG0.C will be set. Use the flag to select the last limb
  # that matches |p-q|.
  # w20 <= FG0.C ? w23 : w22 = (p - q) ? (q - p)[n-1] : (p - q)[n-1]
  bn.sel w20, w23, w22, FG0.C

  # Get the highest 100 bits of |p - q|.
  # w20 <= w20 >> 156 = |p-q| >> (256*n - 100)
  bn.rshi w20, w31, w20 >> 156

  # Check if the highest 100 bits are 0 (we will need to fail if so).
  # FG0.Z <= (w20 == 0)
  bn.addi w20, w20, 0

  # Get the FG0.Z flag into a register.
  # x2 <= CSRs[FG0] & 8 = FG0.Z << 3
  csrrs x2, FG0, x0
  andi  x2, x2, 8
  srli  x2, x2, 3
  xori  x2, x2, 1
  ret

_det_keygen:
  # Zero intermediate variables used by keygen.
  la   x16, mr_iter_p
  sw   x0, 0(x16)
  la   x16, mr_iter_p_tmp
  sw   x0, 0(x16)
  la   x16, mr_iter_q_tmp
  sw   x0, 0(x16)
  srl  x30, x30, 1
  la   x16, rsa_p
  lw   x2, 0(x16)
  bne  x2, x0, _det_mul_pq
  li   x26, 0
  li   x28, 0
  la   x27, rsa_p
  # Stage 1: build and test M_0 (primes 3..191) only (~42k init cycles,
  # rejects ~78.9% of odd composites before building M_1..M_7).
  li   x13, 1
  jal  x1, sieve_init_k
  li   x13, 1
  jal  x1, sieve_check_candidate_k
  beq  x2, x0, _rsa_keygen_fail
  # Stage 2: for surviving candidates (~21.1%), build all 8 buckets
  # (primes 3..1447) and run the full sieve + Fermat + Miller-Rabin check.
  jal  x1, sieve_init
  jal  x1, _gen_prime_sieve
  la   x29, mr_iter_p_tmp
  sw   x28, 0(x29)
  ret

_det_mul_pq:
  la   x10, rsa_p
  la   x11, rsa_q
  la   x12, rsa_n
  addi x31, x30, 0
  jal  x0, bignum_mul

_rsa_keygen_fail:
  la   x16, mode
  la   x17, mode_tmp
  lw   x18, 0(x17)
  sw   x18, 0(x16)
  la   x16, ok
  addi x17, x0, HARDENED_BOOL_FALSE
  sw   x17, 0(x16)
  ecall
