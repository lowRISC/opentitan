/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

/**
 * Constant-time, SPA- and template-protected candidate generation and small-prime
 * trial division.
 *
 * Generates an N-limb candidate prime p = 7 (mod 8) with top 2 bits set in
 * `rsa_n` via `gen_prime_candidate`, then tests divisibility by all 24 odd
 * primes 3..97 in constant time with additive and multiplicative blinding
 * against single-trace template attacks:
 *
 *   For each prime-product group P_j < 2^61:
 *     1. Sample fresh random additive mask s in [0, P_j) and fresh random
 *        multiplicative unit u in Z_{P_j}^* from URND.
 *     2. Reduce p via a single N-limb Horner pass initialized with s:
 *          A = (p + s * 2^(256*N)) mod P_j
 *        so intermediate Horner accumulators never hold unblinded p mod P_j.
 *     3. Compute z = (u * A - u * s * 2^(256*N)) mod P_j = (u * p) mod P_j,
 *        keeping the prime residue blinded by u.
 *     4. Reduce z modulo Q_a, Q_b < 2^32 and run constant-time
 *        Granlund-Montgomery exact-division checks across all primes in P_j.
 */

.text
.globl gen_prime_candidate_trial_div
.globl trial_div

/**
 * Generate an N-limb candidate prime and filter by blinded trial division.
 *
 * @param[in]  x30: N, number of 256-bit limbs in candidate prime (2, 4, 6, 8)
 * @param[in]  w31: all-zero
 * @param[out] dmem[rsa_n..rsa_n+N*32]: generated candidate prime p
 * @param[out] x2: 1 if candidate has no prime factors in {3..97}, else 0.
 *
 * Clobbered registers: x2 to x19, x31, w0 to w25, w27
 * Clobbered flag groups: FG0
 */
gen_prime_candidate_trial_div:
  la     x16, rsa_n
  jal    x1, gen_prime_candidate
  /* Fall through directly into `trial_div`. */

/**
 * Run constant-time, (s, u)-blinded trial division on `dmem[rsa_n]` (N limbs).
 *
 * @param[in]  dmem[rsa_n..rsa_n+N*32]: odd candidate prime p
 * @param[in]  x30: N, number of 256-bit limbs in p (2, 4, 6, 8)
 * @param[in]  w31: all-zero
 * @param[out] x2: 1 if all 24 small primes (3..97) do not divide p, else 0.
 *
 * Clobbered registers: x2 to x19, x31, w2 to w25, w27
 * Clobbered flag groups: FG0
 */
trial_div:
  /* Clear temporary DMEM buffer `RR` (32B scratch for GM check). */
  la     x18, RR
  li     x2, 31
  bn.sid x2, 0(x18)

  /* Set up constants:
       w15 = 1
       w16 = 2^32 - 1
       w17 = 2^64 - 1 */
  bn.addi w15, w31, 1
  bn.not  w16, w31
  bn.rshi w16, w31, w16 >> 224
  bn.not  w17, w31
  bn.rshi w17, w31, w17 >> 192

  /* Initialize total non-divisible prime counter w20 = 0. */
  bn.mov w20, w31

  /* Test Group 0 (10 primes: 31, 59..97) and Group 1 (14 primes: 3..53). */
  la     x15, td_group_0
  jal    x1, _test_prime_group

  la     x15, td_group_1
  jal    x1, _test_prime_group

  /* Candidate passes iff w20 == 24 (all 24 primes did not divide p). */
  bn.addi w2, w31, 24
  bn.cmp  w20, w2
  csrrs   x2, FG0, x0
  andi    x2, x2, 8
  srli    x2, x2, 3
  ret

/**
 * Test one prime-product group at dmem[x15] against `dmem[rsa_n]`.
 * Increments w20 by the number of non-dividing primes in this group.
 *
 * Group layout at x15 (32-byte aligned):
 *   +0:  w18 = [R192, R128, R64, P_j]
 *   +32: w27 = [n_qb(32b), n_qa(32b), R256(64b), mu_j(128b)]
 *   +64: w19 = [mu_Qb(64b), Qb(64b), mu_Qa(64b), Qa(64b)]
 *   +96: prime table (n_qa + n_qb entries of 8B each: qinv_32, limit_32)
 *
 * Clobbers: x2..x14, x16, x17, x19, x31, w2..w14, w21..w25, w27, FG0
 */
_test_prime_group:
  /* Load group header WDRs. */
  li     x2, 18
  bn.lid x2, 0(x15)
  li     x2, 27
  bn.lid x2, 32(x15)
  li     x2, 19
  bn.lid x2, 64(x15)

  /* Unpack P_j (w10), mu_j (w11), R256 (w12). */
  bn.and  w10, w18, w17
  bn.not  w2, w31
  bn.rshi w2, w31, w2 >> 128        /* w2 = 2^128 - 1 */
  bn.and  w11, w27, w2
  bn.rshi w12, w31, w27 >> 128
  bn.and  w12, w12, w17

  /* Unpack n_qa (x13) and n_qb (x14) from +56 and +60. */
  lw     x13, 56(x15)
  lw     x14, 60(x15)

  /* Sample fresh random multiplicative unit u in Z_{P_j}^* into w21. */
  addi   x19, x1, 0
  jal    x1, _sample_unit_mod_pj
  addi   x1, x19, 0

  /* Sample fresh random additive mask s in [0, P_j) into w22 (constant-time). */
  bn.wsrr w2, URND
  bn.rshi w2, w31, w2 >> 136        /* 120-bit random value (< 2^127) */
  jal     x1, _barrett_pj
  bn.mov  w22, w2                   /* w22 = s mod P_j */

  /* Compute blinded Horner reduction A = (p + s * 2^(256*N)) mod P_j. */
  bn.mov  w2, w22
  la      x16, rsa_n
  jal     x1, _reduce_p_pj          /* w2 = A */

  /* Multiply by u: B = (u * A) mod P_j -> w25. */
  bn.mulqacc.wo.z w2, w21.0, w2.0, 0
  jal     x1, _barrett_pj
  bn.mov  w25, w2                   /* w25 = B */

  /* Compute additive correction corr = (u * s * R256^N) mod P_j -> w2. */
  bn.mulqacc.wo.z w2, w21.0, w22.0, 0
  jal     x1, _barrett_pj
  addi    x6, x1, 0
  loop    x30, 3
    bn.mulqacc.wo.z w2, w2.0, w12.0, 0
    jal             x1, _barrett_pj
    nop
  addi    x1, x6, 0

  /* Unmask additive offset: z = (B - corr) mod P_j = (u * p) mod P_j -> w24. */
  bn.wsrw MOD, w10
  bn.subm w24, w25, w2

  /* Accumulate non-divisible prime count directly into w20. */
  bn.mov  w25, w20

  /* Test z mod Qa. */
  bn.wsrr w3, URND
  bn.wsrr w4, URND
  bn.mov  w2, w24
  bn.and  w13, w19, w16             /* Qa */
  bn.rshi w14, w31, w19 >> 64
  bn.and  w14, w14, w17             /* mu_Qa */
  jal     x1, _barrett_qk           /* w3 = z mod Qa */
  addi    x16, x15, 96
  addi    x17, x13, 0
  bn.mov  w2, w3
  jal     x1, _check_gm_list

  /* Test z mod Qb. */
  bn.wsrr w3, URND
  bn.wsrr w4, URND
  bn.mov  w2, w24
  bn.rshi w13, w31, w19 >> 128
  bn.and  w13, w13, w16             /* Qb */
  bn.rshi w14, w31, w19 >> 192      /* mu_Qb */
  jal     x1, _barrett_qk           /* w3 = z mod Qb */
  slli    x2, x13, 3
  addi    x16, x15, 96
  add     x16, x16, x2
  addi    x17, x14, 0
  bn.mov  w2, w3
  jal     x1, _check_gm_list

  /* Wipe blinded residue and scalar intermediates from wide registers. */
  bn.wsrr w2, URND
  bn.wsrr w3, URND
  bn.wsrr w24, URND

  bn.mov  w20, w25
  ret

/**
 * Sample a uniform random unit u in Z_{P_j}^* into w21.
 * Depends solely on URND and public prime-product constants (never on p).
 */
_sample_unit_mod_pj:
  addi   x11, x1, 0
_sample_u_loop:
  bn.wsrr w21, URND
  bn.rshi w21, w31, w21 >> 195      /* 61-bit random value */
  bn.cmp  w21, w31
  csrrs   x2, FG0, x0
  andi    x2, x2, 8
  bne     x2, x0, _sample_u_loop    /* retry if u == 0 */

  bn.sub  w2, w21, w10
  csrrs   x2, FG0, x0
  andi    x2, x2, 1
  beq     x2, x0, _sample_u_loop    /* retry if u >= P_j */

  /* Check gcd(u, P_j) == 1 using Qa and Qb. */
  bn.mov  w25, w31                  /* local pass count */

  /* Test u mod Qa. */
  bn.mov  w2, w21
  bn.and  w13, w19, w16             /* Qa */
  bn.rshi w14, w31, w19 >> 64
  bn.and  w14, w14, w17             /* mu_Qa */
  jal     x1, _barrett_qk           /* w3 = u mod Qa */
  addi    x16, x15, 96
  addi    x17, x13, 0
  bn.mov  w2, w3
  jal     x1, _check_gm_list        /* increments w25 */

  /* Test u mod Qb. */
  bn.mov  w2, w21
  bn.rshi w13, w31, w19 >> 128
  bn.and  w13, w13, w16             /* Qb */
  bn.rshi w14, w31, w19 >> 192      /* mu_Qb */
  jal     x1, _barrett_qk           /* w3 = u mod Qb */
  slli    x2, x13, 3
  addi    x16, x15, 96
  add     x16, x16, x2
  addi    x17, x14, 0
  bn.mov  w2, w3
  jal     x1, _check_gm_list        /* increments w25 */

  /* Retry if w25 != (n_qa + n_qb). */
  add     x2, x13, x14
  sw      x2, 0(x18)
  li      x3, 2
  bn.lid  x3, 0(x18)
  bn.and  w2, w2, w16
  bn.cmp  w25, w2
  csrrs   x2, FG0, x0
  andi    x2, x2, 8
  beq     x2, x0, _sample_u_loop
  li      x3, 31
  bn.sid  x3, 0(x18)
  addi    x1, x11, 0
  ret

/**
 * Reduce N-limb candidate at dmem[x16] modulo P_j using Horner's rule from
 * MSB to LSB, starting from blinded accumulator w2 = s (< P_j).
 *
 * @param[in]  x16: pointer to N-limb candidate
 * @param[in]  x30: N
 * @param[in]   w2: initial random accumulator s (< P_j)
 * @param[in]  w10: P_j (< 2^61)
 * @param[in]  w11: mu_j
 * @param[in]  w12: R256 = 2^256 mod P_j
 * @param[in]  w15: 1
 * @param[in]  w18: [R192, R128, R64, P_j]
 * @param[out]  w2: (p + s * R256^N) mod P_j
 *
 * Clobbers: x2..x6, x31, w2..w8, FG0
 */
_reduce_p_pj:
  addi   x31, x30, -1
  slli   x2, x31, 5
  add    x2, x16, x2
  li     x4, 8
  li     x5, 32
  addi   x6, x1, 0                  /* save return address */
  loop   x30, 10
    bn.wsrr       w8, URND          /* scrub w8 to avoid HD leakage across limbs */
    bn.lid        x4, 0(x2)
    sub           x2, x2, x5
    bn.mulqacc.z  w2.0, w12.0, 0    /* acc * R256 */
    bn.mulqacc    w8.1, w18.1, 0    /* + w.1 * R64 */
    bn.mulqacc    w8.2, w18.2, 0    /* + w.2 * R128 */
    bn.mulqacc    w8.3, w18.3, 0    /* + w.3 * R192 */
    bn.mulqacc.wo w2,   w8.0, w15.0, 0
    jal           x1, _barrett_pj
    nop
  bn.wsrr w8, URND
  addi   x1, x6, 0
  ret

/**
 * Barrett reduction of w2 (< 2^127) modulo P_j (w10 < 2^61) using
 * mu_j = floor(2^128 / P_j) in w11[127:0].
 *
 * @param[in]   w2: t (< 2^127)
 * @param[in]  w10: P_j (< 2^61)
 * @param[in]  w11: mu_j
 * @param[out]  w2: t mod P_j
 *
 * Clobbers: w3, w4, FG0
 */
_barrett_pj:
  bn.mulqacc.z       w2.0, w11.0, 0
  bn.mulqacc         w2.1, w11.0, 64
  bn.mulqacc         w2.0, w11.1, 64
  bn.mulqacc.wo w3,  w2.1, w11.1, 128
  bn.rshi       w3,  w31,  w3 >> 128

  bn.mulqacc.z       w3.0, w10.0, 0
  bn.mulqacc.wo w4,  w3.1, w10.0, 64

  bn.sub        w2,  w2,   w4
  bn.sub        w3,  w2,   w10
  bn.sel        w2,  w2,   w3, FG0.C
  ret

/**
 * Barrett reduction of w2 (< 2^61) modulo Q_k (w13 < 2^32) using
 * mu_Qk = floor(2^64 / Q_k) in w14[63:0].
 *
 * @param[in]   w2: z (< 2^61)
 * @param[in]  w13: Q_k (< 2^32)
 * @param[in]  w14: mu_Qk
 * @param[out]  w3: z mod Q_k (< Q_k < 2^32)
 *
 * Clobbers: w3, w4, w5, FG0
 */
_barrett_qk:
  bn.mulqacc.wo.z w4, w2.0, w14.0, 0
  bn.rshi         w4, w31,  w4 >> 64

  bn.mulqacc.wo.z w5, w4.0, w13.0, 0
  bn.sub          w3, w2,   w5
  bn.sub          w4, w3,   w13
  bn.sel          w3, w3,   w4, FG0.C
  ret

/**
 * Constant-time Granlund-Montgomery exact divisibility check across `x17`
 * prime entries at `dmem[x16]` against 32-bit value `w2`.
 * Increments `w25` by 1 for each prime that does NOT divide `w2`.
 *
 * @param[in]  x16: pointer to (qinv_32, limit_32) pairs
 * @param[in]  x17: number of primes to check
 * @param[in]  x18: 32-byte zeroed scratch DMEM buffer (`RR`)
 * @param[in]   w2: 32-bit value (< 2^32)
 * @param[in]  w16: 2^32 - 1
 * @param[in,out] w25: pass counter
 *
 * Clobbers: x2..x5, w5, w6, w7, FG0
 */
_check_gm_list:
  addi   x2, x16, 0
  li     x5, 5
  loop   x17, 13
    lw     x3, 0(x2)                /* qinv_32 */
    lw     x4, 4(x2)                /* limit_32 */
    addi   x2, x2, 8
    sw     x3, 0(x18)
    sw     x4, 4(x18)
    bn.wsrr w5, URND                /* scrub WDRs to break HD templates */
    bn.wsrr w6, URND
    bn.lid x5, 0(x18)               /* w5[31:0]=qinv, w5[63:32]=limit */
    bn.mulqacc.wo.z w6, w2.0, w5.0, 0
    bn.rshi w7, w31, w5 >> 32       /* w7 = limit_32 */
    bn.and  w6, w6, w16             /* w6 = (val * qinv) mod 2^32 */
    bn.cmp  w7, w6                  /* FG0.C = 1 iff limit < w6 (not div) */
    bn.addc w25, w25, w31
  bn.wsrr w5, URND
  bn.wsrr w6, URND
  bn.wsrr w7, URND
  li     x5, 31
  bn.sid x5, 0(x18)                 /* wipe scratch slot */
  ret

.data

/* Group 0: Qa = [73, 79, 83, 89, 97] (4132280413),
 *          Qb = [31, 59, 61, 67, 71] (530733733),
 *          P0 = 2193140609394271729 (61 bits) */
.balign 32
td_group_0:
  .word 0xb56de5f1, 0x1e6f99c3, 0x5490d078, 0x0c8331e2, 0x7a0d2302, 0x06425647, 0x8d81c1a5, 0x161e9873
  .word 0x734ed6de, 0x693e6b90, 0x00000008, 0x00000000, 0xd55cc3cb, 0x106db341, 0x00000005, 0x00000005
  .word 0xf64d985d, 0x00000000, 0x0a1422f2, 0x00000001, 0x1fa25aa5, 0x00000000, 0x17aea4ae, 0x00000008
td_group_0_primes:
  .word 0xc7e3f1f9, 0x0381c0e0  /* q = 73 */
  .word 0x613716af, 0x033d91d2  /* q = 79 */
  .word 0x2b2e43db, 0x03159721  /* q = 83 */
  .word 0xfa3f47e9, 0x02e05c0b  /* q = 89 */
  .word 0x5f02a3a1, 0x02a3a0fd  /* q = 97 */
  .word 0xbdef7bdf, 0x08421084  /* q = 31 */
  .word 0xa08ad8f3, 0x0456c797  /* q = 59 */
  .word 0xc10c9715, 0x04325c53  /* q = 61 */
  .word 0x07a44c6b, 0x03d22635  /* q = 67 */
  .word 0xe327a977, 0x039b0ad1  /* q = 71 */

/* Group 1: Qa = [23, 37, 41, 43, 47, 53] (3737279683),
 *          Qb = [3, 5, 7, 11, 13, 17, 19, 29] (140645505),
 *          P1 = 525631588341774915 (59 bits) */
.balign 32
td_group_1:
  .word 0x09d5fa43, 0x074b6b25, 0xa7bec8d7, 0x00b059ef, 0xccce85a5, 0x039d6b2e, 0x5a72f5aa, 0x0249bd8a
  .word 0x5dddba09, 0x182cf329, 0x00000023, 0x00000000, 0x9652f015, 0x0252e8d4, 0x00000006, 0x00000008
  .word 0xdec25cc3, 0x00000000, 0x26337861, 0x00000001, 0x08621481, 0x00000000, 0x899c0459, 0x0000001e
td_group_1_primes:
  .word 0xe9bd37a7, 0x0b21642c  /* q = 23 */
  .word 0x914c1bad, 0x06eb3e45  /* q = 37 */
  .word 0xc18f9c19, 0x063e7063  /* q = 41 */
  .word 0x2fa0be83, 0x05f417d0  /* q = 43 */
  .word 0x677d46cf, 0x0572620a  /* q = 47 */
  .word 0x8c13521d, 0x04d4873e  /* q = 53 */
  .word 0xaaaaaaab, 0x55555555  /* q = 3 */
  .word 0xcccccccd, 0x33333333  /* q = 5 */
  .word 0xb6db6db7, 0x24924924  /* q = 7 */
  .word 0xba2e8ba3, 0x1745d174  /* q = 11 */
  .word 0xc4ec4ec5, 0x13b13b13  /* q = 13 */
  .word 0xf0f0f0f1, 0x0f0f0f0f  /* q = 17 */
  .word 0x286bca1b, 0x0d79435e  /* q = 19 */
  .word 0x4f72c235, 0x08d3dcb0  /* q = 29 */
