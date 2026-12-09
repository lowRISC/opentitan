/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

/**
 * Standalone unit test for the masked small-prime product sieve (`rsa_sieve.s`).
 *
 * Tests 12 candidates across 512-bit (x30=2), 1024-bit (x30=4), and 2048-bit
 * (x30=8, right up against the `sieve_m` DMEM alias boundary), plus 8 direct
 * worst-case `gcd_256` boundary checks against the 255-bit bucket `M_6`
 * (`x3 = 510`), plus canary checks verifying x26, x27, x28, x30, and w31
 * preservation:
 *   x20 bit  0: 1024-bit prime                      -> 1 (pass)
 *   x20 bit  1: 1024-bit multiple of 3 (bucket 0)   -> 0 (reject)
 *   x20 bit  2: 1024-bit multiple of 191 (bucket 0) -> 0 (reject)
 *   x20 bit  3: 1024-bit multiple of 193 (bucket 1) -> 0 (reject)
 *   x20 bit  4: 1024-bit multiple of 1447 (bucket7) -> 0 (reject)
 *   x20 bit  5: 1024-bit multiple of 1451 (> sieve) -> 1 (pass)
 *   x20 bit  6: 1024-bit multiple of M_0 (t == 0)   -> 0 (reject)
 *   x20 bit  7: 1024-bit all-1s (2^1024 - 1)        -> 0 (reject)
 *   x20 bit  8: 512-bit prime                       -> 1 (pass)
 *   x20 bit  9: 512-bit multiple of 1447            -> 0 (reject)
 *   x20 bit 10: 2048-bit prime                      -> 1 (pass)
 *   x20 bit 11: 2048-bit multiple of 1447           -> 0 (reject)
 *
 *   x24 bit  0: gcd(0, M_6) == 1                    -> 0
 *   x24 bit  1: gcd(1, M_6) == 1                    -> 1
 *   x24 bit  2: gcd(M_6, M_6) == 1                  -> 0
 *   x24 bit  3: gcd(M_6 - 1, M_6) == 1              -> 1
 *   x24 bit  4: gcd(M_6 - 2, M_6) == 1              -> 1
 *   x24 bit  5: gcd(2^254, M_6) == 1                -> 1
 *   x24 bit  6: gcd(M_6 - 1087, M_6) == 1           -> 0
 *   x24 bit  7: gcd(2^255 - 1, M_6) == 1            -> 1
 *
 * Expected outputs:
 *   dmem[sieve_m] = exact precomputed products M_0..M_7 (all 228 primes 3..1447)
 *   x20 = 0x00000521 (bits 0, 5, 8, 10 set)
 *   x24 = 0x000000ba (bits 1, 3, 4, 5, 7 set)
 *   x25 = 0x00000002 (K=1 sieve: cand_2(191) -> 0, cand_3(193) -> 1)
 *   x26 = 0x13579bdf (callee-saved canary)
 *   x27 = 0x2468ace0 (callee-saved canary)
 *   x28 = 0x00000004 (callee-saved canary)
 *   x29 = 0x00000001 (w31 remained all-zero)
 *   x30 = 0x00000008 (callee-saved limb count)
 */

.section .text.start

main:
  bn.xor w31, w31, w31

  # Test K=1 partial sieve (sieve_init_k / sieve_check_candidate_k) used by
  # _det_keygen Stage 1: cand_2 (multiple of 191, bucket 0) must reject (0),
  # cand_3 (multiple of 193, bucket 1) must pass (1).
  li     x13, 1
  jal    x1, sieve_init_k
  li     x30, 4
  li     x25, 0
  li     x8, 2
  la     x22, cand_2
  la     x16, rsa_n
  loop   x30, 2
    bn.lid x8, 0(x22++)
    bn.sid x8, 0(x16++)
  li     x13, 1
  jal    x1, sieve_check_candidate_k
  or     x25, x25, x2
  la     x22, cand_3
  la     x16, rsa_n
  loop   x30, 2
    bn.lid x8, 0(x22++)
    bn.sid x8, 0(x16++)
  li     x13, 1
  jal    x1, sieve_check_candidate_k
  slli   x2, x2, 1
  or     x25, x25, x2

  jal    x1, sieve_init

  # Set callee-saved register canaries.
  li     x26, 0x13579bdf
  li     x27, 0x2468ace0
  li     x28, 4

  li     x20, 0
  li     x21, 0

  # Run 8 x 1024-bit candidates (x30 = 4).
  li     x30, 4
  la     x22, cands_1024
  li     x23, 8
  jal    x1, run_batch

  # Run 2 x 512-bit candidates (x30 = 2).
  li     x30, 2
  la     x22, cands_512
  li     x23, 2
  jal    x1, run_batch

  # Run 2 x 2048-bit candidates (x30 = 8, testing right up to sieve_m boundary).
  li     x30, 8
  la     x22, cands_2048
  li     x23, 2
  jal    x1, run_batch

  # Run 8 direct worst-case gcd_256 boundary checks against 255-bit M_6.
  li     x24, 0
  li     x21, 0
  la     x22, gcd_cases
  li     x23, 8
  li     x3, 510
  li     x8, 24
  li     x9, 25
  la     x10, sieve_m
  addi   x10, x10, 192
run_gcd_cases:
  bn.lid x8, 0(x22++)
  bn.lid x9, 0(x10)
  jal    x1, gcd_256
  sll    x2, x2, x21
  or     x24, x24, x2
  addi   x21, x21, 1
  addi   x23, x23, -1
  bne    x23, x0, run_gcd_cases

  # Verify w31 remained all-zero: x29 = (w31 == 0) ? 1 : 0.
  bn.sub w2, w2, w2
  bn.cmp w31, w2
  csrrs  x29, FG0, x0
  andi   x29, x29, 8
  srli   x29, x29, 3

  ecall

run_batch:
  li     x8, 2
  la     x16, rsa_n
  loop   x30, 2
    bn.lid x8, 0(x22++)
    bn.sid x8, 0(x16++)

  jal    x1, sieve_check_candidate
  sll    x2, x2, x21
  or     x20, x20, x2

  addi   x21, x21, 1
  addi   x23, x23, -1
  bne    x23, x0, run_batch
  ret

.bss
.balign 32
.globl rsa_n, sieve_m, sieve_m0inv
rsa_n:
.zero 256
sieve_m:
.zero 256
sieve_m0inv:
.zero 256

.data
.balign 32
.globl cands_1024, cand_0, cand_1, cand_2, cand_3, cand_4, cand_5, cand_6, cand_7
cands_1024:
cand_0:
.zero 128
cand_1:
.zero 128
cand_2:
.zero 128
cand_3:
.zero 128
cand_4:
.zero 128
cand_5:
.zero 128
cand_6:
.zero 128
cand_7:
.zero 128

.globl cands_512, cand_8, cand_9
cands_512:
cand_8:
.zero 64
cand_9:
.zero 64

.globl cands_2048, cand_10, cand_11
cands_2048:
cand_10:
.zero 256
cand_11:
.zero 256

.globl gcd_cases, gcd_a_0, gcd_a_1, gcd_a_2, gcd_a_3, gcd_a_4, gcd_a_5, gcd_a_6, gcd_a_7
gcd_cases:
gcd_a_0:
.zero 32
gcd_a_1:
.zero 32
gcd_a_2:
.zero 32
gcd_a_3:
.zero 32
gcd_a_4:
.zero 32
gcd_a_5:
.zero 32
gcd_a_6:
.zero 32
gcd_a_7:
.zero 32
