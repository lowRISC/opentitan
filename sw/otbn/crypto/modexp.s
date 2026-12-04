/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

.text
.globl modexp_65537
.globl modexp
.globl montmul_mul1

/**
 * Constant-time exponentiation of the random blinding factor by e-1 = F4-1 =
 * 2^16 = 65536, or by custom (x29 - 1) when x29 != 1.
 *
 * Calculate C = A^(e-1) mod M in constant time for Ebeid-Lambert base blinding
 * in `modexp`. Both the input base A (sampled randomly in `modexp`) and the
 * output C are in the Montgomery domain.
 *
 * @param[in]  x16: DMEM pointer to the modulus M
 * @param[in]  x17: DMEM pointer to the base A in the Montgomery domain.
 * @param[out] x18: DMEM pointer to the result C in the Montgomery domain.
 * @param[in]  x29: 1 for default F4=65537 blinding, or custom odd exponent e>=3
 * @param[in]  x30: N, number of limbs per bignum
 * @param[in]   x8: pointer to temp reg, must be set to 4
 * @param[in]   x9: pointer to temp reg, must be set to 3
 * @param[in]  x10: pointer to temp reg, must be set to 4
 * @param[in]  x11: pointer to temp reg, must be set to 2
 * @param[in]   w1: Montgomery Constant m0'
 * @param[in]  w31: all-zero
 *
 * Clobbered registers: x2 to x13, x15, x19, x20, x22, x31, w2, w3
 * Clobbered flag groups: FG0, FG1
 */
modexp_65536:
  li        x2, 1
  bne       x29, x2, modexp_e_minus_1

  /* Compute (N-1). x31 <= x30 - 1 = N - 1 */
  addi      x31, x30, -1

  /* Copy A into the output location. */
  addi      x3, x17, 0
  addi      x4, x18, 0
  loop      x30, 2
    bn.lid    x11, 0(x3++)
    bn.sid    x11, 0(x4++)

  /* Perform 16 squarings to calculate A^(2^16). */
  loopi 16, 9
    addi      x19, x18, 0
    addi      x20, x18, 0
    jal       x1, montmul
    /* Store result at output location in DMEM. */
    addi      x2, x8, 0
    addi      x3, x18, 0
    loop      x30, 2
      bn.sid    x2, 0(x3++)
      addi      x2, x2, 1
    nop

  ret

/**
 * Helper routine for constant-time 32-bit exponentiation within the
 * Montgomery domain.
 *
 * Calculates C = A^x15 mod M in the Montgomery domain using a constant-time
 * 32-bit square-and-multiply-always loop.
 *
 * Note: This helper operates purely inside the Montgomery domain (expecting
 * the base A at dmem[x17] to already be in Montgomery form, and leaving the
 * result C at dmem[x18] in Montgomery form). Mapping into and out of the
 * Montgomery domain is handled by the callers:
 * - In `modexp_65537` (public-key exponentiation): `modexp_65537` first maps
 *   the input message A into the Montgomery domain via `montmul(A, RR)` before
 *   calling `modexp_32`, and maps the output back from the Montgomery domain
 *   via `montmul_mul1` at `_modexp_65537_done`.
 * - In `modexp` -> `modexp_65536` -> `modexp_e_minus_1` (base blinding): the
 *   random blinding factor R is sampled directly in the Montgomery domain and
 *   the output R^(e-1) remains in the Montgomery domain for the subsequent
 *   blinding multiplications in `modexp`.
 *
 * @param[in]  x15: 32-bit unsigned exponent (set to x29 - 1 at modexp_e_minus_1)
 * @param[in]  x16: DMEM pointer to the modulus M
 * @param[in]  x17: DMEM pointer to the base A in the Montgomery domain
 * @param[out] x18: DMEM pointer to the result C in the Montgomery domain
 * @param[in]  x30: N, number of limbs per bignum
 * @param[in]   x8: pointer to temp reg, must be set to 4
 * @param[in]   x9: pointer to temp reg, must be set to 3
 * @param[in]  x10: pointer to temp reg, must be set to 4
 * @param[in]  x11: pointer to temp reg, must be set to 2
 * @param[in]   w1: Montgomery Constant m0'
 * @param[in]  w31: all-zero
 */
modexp_e_minus_1:
  addi      x15, x29, -1
modexp_32:
  /* Compute (N-1). x31 <= x30 - 1 = N - 1 */
  addi      x31, x30, -1

  /* Zeroize w2 and reset flags. */
  bn.sub    w2, w2, w2

  /* Initialize output buffer dmem[x18] with 1 in Montgomery domain (-M). */
  addi      x3, x16, 0
  addi      x4, x18, 0
  loop      x30, 3
    bn.lid    x11, 0(x3++)
    bn.subb   w2, w31, w2
    bn.sid    x11, 0(x4++)

  /* Constant-time 32-bit square-and-multiply-always loop (MSB to LSB). */
  loopi     32, 22
    /* Square: [w[4+N-1]:w4] = montmul(C, C) */
    addi      x19, x18, 0
    addi      x20, x18, 0
    jal       x1, montmul
    /* Store squared result to C (dmem[x18]). */
    addi      x2, x8, 0
    addi      x3, x18, 0
    loop      x30, 2
      bn.sid    x2, 0(x3++)
      addi      x2, x2, 1

    /* Multiply: [w[4+N-1]:w4] = montmul(A, C) */
    addi      x19, x17, 0
    addi      x20, x18, 0
    jal       x1, montmul

    /* Extract MSB (bit 31) of x15 into FG0.C and shift x15 left by 1. */
    srli      x2, x15, 31
    slli      x15, x15, 1
    csrrw     x0, FG0, x2

    /* Select montmul(A, C) if FG0.C == 1, else keep squared C in dmem[x18]. */
    addi      x2, x8, 0
    addi      x3, x18, 0
    loop      x30, 4
      bn.lid    x11, 0(x3)
      bn.movr   x9, x2++
      bn.sel    w2, w3, w2, FG0.C
      bn.sid    x11, 0(x3++)
    li        x9, 3

  ret

/**
 * Constant-time, boolean-masked Montgomery ladder bigint exponentiation
 *
 * Calculates: C = modexp(A, d) = A^d mod M
 *
 * This routine implements a constant-time modular exponentation Montgomery
 * ladder using Boolean-masked exponents in two shares (d0, d1) as proposed by
 * Tunstall et al.
 *
 *   [1] https://eprint.iacr.org/2018/1226.pdf
 *
 * The individual bits of the exponent shares randomize the memory accesses of
 * intermediate values in each iteration thus inhibiting horizontal attacks that
 * exploit leakage spanning multiple rounds. As the exponent is re-masked for
 * every exponentation vertical attacks over multiple traces are mitigated as
 * well.
 *
 * The input A is blinded for each exponentiation using the inverse-free
 * technique by technique Ebeid and Lambert where
 *
 *   A^d = ((A*R^e)^(d-1))*(A*R^(e-1)) mod M
 *
 * For more information on this blinding strategy, the reader is referred to the
 * paper:
 *
 *   [2] https://dl.acm.org/doi/10.1145/1873548.1873556
 *
 * The computation is carried out in the Montgomery domain, by using the montmul
 * primitive. The squared Montgomery modulus RR and the Montgomery constant m0'
 * have to be precomputed and provided at the appropriate locations in DMEM.
 *
 * The algorithm implementation might reveal the number of leading zeros of d
 * through side-channel analysis. The reason is that the constant 1 in the Montgomery
 * ladder is not masked. Depending on the secret MSB of d we either square
 * 1 or a blinded message which might leak. However, this does not degrade RSA's
 * security. For the TVLA simulation, we randomize the constant 1 to remove the
 * false positive.
 *
 * This routine operates on the pre-defined memory locations set in
 * `run_rsa_modexp_mem`.
 *
 * @param[in] x29: message blinding flag (enable if non-zero)
 * @param[in] x30: N, number of limbs per bignum
 * @param[in]  w1: Montgomery Constant m0'
 * @param[in] w31: all-zero
 *
 * Clobbered registers: x2 to x22, x31
 *                      w2, w3, w4 to w[4+N-1], w24 to w30
 * Clobbered flag groups: FG0, FG1
 */
modexp:
  # Constant wide register pointers
  li         x8, 4
  li         x9, 3
  li        x10, 4
  li        x11, 2

  # Compute (N-1): x31 <= x30 - 1 = N - 1
  addi      x31, x30, -1

  # Convert input to Montgomery domain:
  #
  #   [w[4+N-1]:w4] = A' = montmul(A, RR)
  la  x16, rsa_n
  la  x19, r0
  la  x20, RR
  jal x1, montmul

  # Store mont(A) back to DMEM at location r0.
  addi x2, x8, 0
  la   x3, r0
  loop x30, 2
    bn.sid  x2, 0(x3++)
    addi    x2, x2, 1

  la   x14, fi_save_x26
  sw   x26, 0(x14)
  la   x14, fi_save_x27
  sw   x27, 0(x14)
  la   x14, fi_save_x28
  sw   x28, 0(x14)

  # When message blinding is disabled use the work_buf as the location for the
  # pre-computed random indices.
  la x25, work_buf

  beq x0, x29, _message_blinding_prologue_end

  # Sample random blinding factor R of size N limbs and store it in DMEM at r1.
  # Assume it is already in Montgomery form.
  addi x2, x11, 0
  la   x3, r1
  loop x30, 2
    bn.wsrr w2, URND
    bn.sid  x2, 0(x3++)

  # Compute R^(e-1) and store it in DMEM at location r2.
  la x16, rsa_n
  la x17, r1
  la x18, r2
  jal x1, modexp_65536

  # Compute A*R^(e-1) and store it in the work buffer of the scratchpad.
  la x19, r0
  la x20, r2
  jal x1, montmul

  addi x2, x8, 0
  la   x3, work_buf
  loop x30, 2
    bn.sid  x2, 0(x3++)
    addi    x2, x2, 1

  # Compute [w[4+N-1]:w4] = A*R^e.
  la  x19, r1
  la  x20, work_buf
  jal x1, montmul

  # Since d is odd d-1 must be even, hence to have d0 XOR d1 = d-1, the first
  # bit of the share d0 must be flipped.
  la      x16, rsa_d0
  bn.lid  x11, 0(x16)
  bn.addi w30, w31, 1
  bn.xor  w2, w2, w30
  bn.sid  x11, 0(x16)

  # When the message blinding is enable to work_buf is taken by A*R^(e-1), so
  # we need to overwrite the RR which is not needed anymore at this point.
  la x25, RR

_message_blinding_prologue_end:

  # montmul clobbers the flags, clear them here.
  bn.add w31, w31, w31, FG0
  bn.add w31, w31, w31, FG1

  # Step 1 in Algorithm 2 [1]:
  #
  # Initialize r0 and r1 with -M mod R. Note that this Montgomery ladder
  # operates with redundant residuals over Z/RZ as opposed to Z/MZ which
  # significantly simplifies the final comparison step in the Montgomery
  # multiplication. Only the in the very last step of the exponentational, when
  # the output is converted back from the Montgomery form, the value is mapped
  # into Z/NZ (see Section 2.4.2 in https://eprint.iacr.org/2017/1057.pdf for
  # more details on this optimization).
  #
  # [1] asks for r0 and r1 to be initialzed to 1 or montmul(1, RR) in the
  # Montgomery domain over Z/MZ which congruent to -M in Z/RZ.
  la  x2, r0
  la  x3, r1
  la  x5, rsa_n
  loop x30, 4
    bn.lid  x11, 0(x5++)
    bn.subb w2, w31, w2
    bn.sid  x11, 0(x2++)
    bn.sid  x11, 0(x3++)

  # Precomputation of the randomized indices:
  #
  #   `(((b' << R) | (d1 >> 1)) ^ d1) ^ d0`.
  #
  # Store the result in DMEM location RR, as at this point it not needed
  # as all the inputs have been transformed into the Montgomery form.
  #
  # Computes the secret indices (b' ^ bi) ^ ai in Step 5 of Algorithm 2 in [1].
  la x2, rsa_d1
  la x3, rsa_d0
  addi x5, x25, 0

  # Use w24-w26 as intermediate WDRs.
  addi x20, x0, 24
  addi x21, x0, 25
  addi x22, x0, 26

  # Iterate through n-1 limbs (starting from the LSB) and compute
  #   ((d1 >> 1) ^ d1) ^ d0
  loop x31, 9
    bn.lid  x20, 0(x2++)
    bn.lid  x21, 0(x2)
    bn.xor  w31, w31, w31 # dummy instruction
    bn.lid  x22, 0(x3++)
    bn.rshi w25, w25, w24 >> 1
    bn.xor  w24, w24, w25
    bn.xor  w31, w31, w31 # dummy instruction
    bn.xor  w24, w24, w26
    bn.sid  x20, 0(x5++)

  # Generate random bit b'.
  bn.wsrr w25, URND
  bn.add  w26, w25, w25
  csrrs   x4,  FG0, x0
  andi    x4,  x4, 1

  # The last iteration is special, it includes the random bit b' at the MSB.
  bn.rshi w25, w31, w25 >> 255
  bn.lid  x20, 0(x2)
  bn.xor  w31, w31, w31 # dummy instruction
  bn.lid  x22, 0(x3)
  bn.rshi w25, w25, w24 >> 1
  bn.xor  w24, w24, w25
  bn.xor  w31, w31, w31 # dummy instruction
  bn.xor  w24, w24, w26
  bn.sid  x20, 0(x5)

  # Store the converted input back into DMEM r[b' ^ 1] = A'.
  addi x14, x4, 0
  la   x12, r2
  jal  x1, set_flags_from_cond

  # Select and store loop
  la    x15, r1     # R in DMEM
  la    x16, r0     # destination r0
  la    x17, r1     # destination r1
  li    x23, 26     # w26
  /* Randomize the constant 1 in the TVLA */
  li    x24, 29     /* SCA_TEST_REPLACE: li x24, 26 */
  li    x26, 0
  jal   x1, masked_wdr_select_store_loop

  # Compute bit length of current bigint size.
  slli  x21, x30, 8    /* SCA_TEST_REPLACE: addi x21, x0, 3 */

  # Without message blinding, accumulator checks at _check_ok are skipped.
  beq   x0, x29, _skip_hw_precomp

  # Precompute Hamming weight of rsa_d0 into x27.
  slli  x14, x30, 3
  la    x15, rsa_d0
  jal   x1, hamming_weight_buf
  addi  x27, x12, 0

  # Precompute Hamming weight of RR into x28.
  slli  x14, x30, 3
  addi  x15, x25, 0
  jal   x1, hamming_weight_buf
  addi  x28, x12, 0

_skip_hw_precomp:

  li    x18, 0
  li    x26, 0
  # Main loop of the exponentiation, iterate over all exponent bits:
  loop x21, 73
    bn.add w31, w31, w31, FG0

    # Shift d0 and siphon the shifted out MSB into FG0, x3 = a[i] = d0[i].
    la   x15, rsa_d0
    loop x30, 3
      bn.lid x11, 0(x15)
      # w2 <= w2 << 1
      bn.addc w2, w2, w2
      bn.sid  x11, 0(x15++)
    csrrs x3, FG0, x0
    andi x3, x3, 1
    # Restore the LSB.
    la   x15, rsa_d0
    lw   x22, 0(x15)
    or   x22, x3, x22
    sw   x22, 0(x15)

    bn.add w31, w31, w31, FG0
    # Shift secret indices and siphon the shifted out MSB into
    #   x4 = c = (b' ^ bi) ^ ai
    addi   x15, x25, 0
    loop x30, 3
      bn.lid x11, 0(x15)
      # w2 <= w2 << 1
      bn.addc w2, w2, w2
      bn.sid  x11, 0(x15++)
    csrrs x4, FG0, x0
    andi  x4, x4, 1
    # Shift in random bit to properly overwrite the shifted out secret index.
    csrrs x16, URND, x0
    andi  x16, x16, 1
    addi  x15, x25, 0
    lw    x22, 0(x15)
    or    x22, x16, x22
    sw    x22, 0(x15)

    xori x14, x4, 1
    la   x12, r2
    jal  x1, set_flags_from_cond
    la   x15, r0
    la   x16, r1
    la   x17, r2
    jal  x1, masked_wdr_select_loop
    la   x16, rsa_n
    la   x19, r2
    la   x20, r2
    jal  x1, montmul

    # Store squaring result to r2
    addi x2, x8, 0
    la   x15, r2
    loop x30, 2
      bn.sid  x2, 0(x15++)
      addi x2, x2, 1

    # Product
    la   x16, rsa_n
    la   x19, r0
    la   x20, r1
    jal  x1, montmul

    addi x14, x3, 0
    la   x12, r1
    jal  x1, set_flags_from_cond
    la    x15, r2     # Squaring in DMEM
    la    x16, r0     # destination r0
    la    x17, r1     # destination r1
    li    x23, 26     # w26 (r0_new)
    li    x24, 29     # w29 (r1_new)
    jal   x1, masked_wdr_select_store_loop

    nop

  /* Without message blinding, do not check accumulators */
  beq x0, x29, _check_ok

  /* Check the accumulators against expected values */
  beq   x28, x18, _check_ok2
  unimp
_check_ok2:

  beq   x27, x26, _check_ok
  unimp
_check_ok:

  # Make sure the output (A*R^e)^(d-1) is in r0.
  la   x14, rsa_d1
  lw   x14, 0(x14)
  andi x14, x14, 1
  la   x12, r2
  jal  x1, set_flags_from_cond
  la   x15, r0
  la   x16, r1
  addi x18, x15, 0
  addi x19, x16, 0
  # GPRs for WDR indices
  li   x12, 0
  li   x13, 2
  li   x23, 26
  li   x24, 29
  loop x30, 16
    bn.lid x12, 0(x18)
    bn.lid x13, 0(x19)
    bn.wsrr w24, URND
    bn.wsrr w25, URND
    bn.sel w24, w2, w0, FG0.C
    bn.sel w25, w0, w2, FG0.C
    bn.wsrr w26, URND
    bn.sel w26, w25, w24, FG1.C
    bn.wsrr w27, URND
    bn.wsrr w28, URND
    bn.sel w27, w0, w2, FG0.C
    bn.sel w28, w2, w0, FG0.C
    bn.wsrr w29, URND
    bn.sel w29, w28, w27, FG1.C
    bn.sid x23, 0(x18++)
    bn.sid x24, 0(x19++)

  la   x19, r0

  beq x0, x29, _message_blinding_epilogue_end

  # Unblind ciphertext with A*R^(e-1) such that
  #   DMEM[r0] = A^d mod M = (A*R^e)^(d-1) * A*R^(e-1) mod M
  la x16, rsa_n
  la x20, work_buf
  jal x1, montmul

  addi x2, x8, 0
  la   x3, r0
  loop x30, 2
    bn.sid  x2, 0(x3++)
    addi    x2, x2, 1

  # Convert d0 back such that d0 XOR d1 = d.
  la x12, rsa_d0
  bn.lid x11, 0(x12)
  bn.addi w30, w31, 1
  bn.xor w2, w2, w30
  bn.sid x11, 0(x12)

  la x19, r0

_message_blinding_epilogue_end:

  # Convert back from Montgomery form.
  la  x16, rsa_n
  la  x21, r0
  jal x1, montmul_mul1

  la   x14, fi_save_x26
  lw   x26, 0(x14)
  la   x14, fi_save_x27
  lw   x27, 0(x14)
  la   x14, fi_save_x28
  lw   x28, 0(x14)
  ret

/**
 * Bigint modular exponentiation with fixed exponent of 65537 (or custom
 * 32-bit public exponent in `x15` when non-zero).
 *
 * Returns: C = modexp(A, e) = A^e mod M, where e = 65537 if x15 == 0,
 *          or e = x15 otherwise.
 *
 * For the default exponent E=65537 (`x15 == 0`), this implements the
 * square and multiply algorithm running the multiplication step only for bits
 * actually set in E=65537. When `x15 != 0`, after converting A into
 * the Montgomery domain via `montmul(A, RR)`, it delegates the Montgomery
 * exponentiation to `modexp_32` and then converts the result back from the
 * Montgomery domain via `montmul_mul1` at `_modexp_65537_done`.
 *
 * The squared Montgomery modulus RR and the Montgomery constant m0' have to
 * be precomputed and provided at the appropriate locations in dmem.
 *
 * Flags: The states of both FG0 and FG1 depend on intermediate values and are
 *        not usable after return.
 *
 * The base bignum A is expected in the input buffer, the result C is written
 * to the output buffer. Note, that the content of the input buffer is
 * modified during execution.
 *
 * @param[in]   x2: dptr_c, dmem pointer to buffer for output C
 * @param[in]  x14: dptr_a, dmem pointer to first limb of input A
 * @param[in]  x15: e, custom 32-bit public exponent (0 for default 65537)
 * @param[in]  x16: dptr_M, dmem pointer to first limb of modulus M
 * @param[in]  x17: dptr_RR, dmem pointer to Montgomery constant RR
 * @param[in]  x30: N, number of limbs per bignum
 * @param[in]   w1: m0d', Montgomery constant
 * @param[in]  w31: all-zero
 * @param[out] dmem[dptr_c:dptr_c+N*32] C, A^e mod M
 *
 * clobbered registers: x3 to x13, x15 to x31
 *                      w0 to w3, w24 to w30
 *                      w4 to w[4+N-1]
 * clobbered Flag Groups: FG0, FG1
 */
modexp_65537:
  /* prepare pointers to temp regs */
  li         x8, 4
  li         x9, 3
  li        x10, 4
  li        x11, 2

  /* Compute (N-1).
       x31 <= x30 - 1 = N - 1 */
  addi      x31, x30, -1

  /* convert to montgomery domain montmul(A,RR)
  in = montmul(A,RR) = A*R mod M */
  addi      x19, x14, 0
  addi      x20, x17, 0
  addi      x21, x14, 0
  jal       x1, montmul
  /* Store result in dmem starting at dmem[dptr_a] */
  loop      x30, 2
    bn.sid    x8, 0(x21++)
    addi      x8, x8, 1

  /* If a custom exponent x15 != 0 is set, compute (A*R)^x15 mod M in
     Montgomery domain via modexp_32, then jump to _modexp_65537_done to
     convert back from the Montgomery domain via montmul_mul1. */
  beq       x15, x0, _modexp_65537_f4
  li        x8, 4
  addi      x17, x14, 0
  addi      x18, x2, 0
  jal       x1, modexp_32
  addi      x2, x18, 0
  jal       x0, _modexp_65537_done

_modexp_65537_f4:
  /* pointer to out buffer */
  addi      x21, x2, 0

  /* zeroize w2 and reset flags */
  bn.sub    w2, w2, w2

  /* pointer to modulus */
  addi      x3, x16, 0

  /* this loop initializes the output buffer with -M */
  loop      x30, 3
    /* load limb from modulus */
    bn.lid    x11, 0(x3++)

    /* subtract limb from 0 */
    bn.subb   w2, w31, w2

    /* store limb in dmem */
    bn.sid    x11, 0(x21++)

  /* TODO: Is this squaring necessary? */
  /* 65537 = 0b10000000000000001
               ^ sqr + mult
    out = montmul(out,out)       */
  addi      x19, x2, 0
  addi      x20, x2, 0
  jal       x1, montmul
  /* Store result in dmem starting at dmem[dptr_c] */
  addi      x21, x2, 0
  loop      x30, 2
    bn.sid    x8, 0(x21++)
    addi      x8, x8, 1

  /* out = montmul(in,out)       */
  addi      x19, x14, 0
  addi      x20, x2, 0
  jal       x1, montmul

  /* store multiplication result in output buffer */
  addi      x21, x2, 0
  li        x8, 4
  loop      x30, 2
    bn.sid    x8, 0(x21++)
    addi      x8, x8, 1

  /* 65537 = 0b10000000000000001
                ^<< 16 x sqr >>^   */
  loopi      16, 8
    /* square: out = montmul(out, out) */
    addi      x19, x2, 0
    addi      x20, x2, 0
    jal       x1, montmul
    /* Store result in dmem starting at dmem[dptr_c] */
    addi      x21, x2, 0
    loop      x30, 2
      bn.sid    x8, 0(x21++)
      addi      x8, x8, 1
    nop

  /* 65537 = 0b10000000000000001
                          mult ^
     out = montmul(in,out)       */
  addi      x19, x14, 0
  addi      x20, x2, 0
  jal       x1, montmul

  /* store multiplication result in output buffer */
  addi      x21, x2, 0
  li        x8, 4
  loop      x30, 2
    bn.sid    x8, 0(x21++)
    addi      x8, x8, 1

_modexp_65537_done:
  /* convert back from montgomery domain */
  /* out = montmul(out,1) = out/R mod M  */
  addi      x19, x2, 0
  addi      x21, x2, 0
  jal       x1, montmul_mul1

  ret

/**
 * Constant time conditional bigint subtraction
 *
 * Returns C = A-x*B
 *         with A being a bigint of length 256..4096 bit
 *              B being a bigint of length 256..4096 bit
 *              C being a bigint of length 256..4096 bit
 *              x being a boolean value [0,1]
 *
 * Depending on state of FG1.C subtracts a bigint B located in dmem from
 * another bigint A, located in the wide reg file and stores result C in dmem.
 *
 * Flags: When leaving this subroutine, flags of FG0 depend on a
 *        potentially discarded value and therefore are not usable after
 *        return. FG1 is not modified in this subroutine.
 *
 * @param[in]  x16: dmem pointer to first limb of subtrahend (B)
 * @param[in]  x8: regfile pointer to first limb of minuend (input A)
 * @param[in]  x21: dmem pointer to first limb of result (C)
 * @param[in]  x30: N, number of limbs
 * @param[in]  FG1.C: subtraction condition, subtract if 1 (x)
 * @param[in]  x9: pointer to temp reg, must be set to 3
 * @param[in]  x11: pointer to temp reg, must be set to 2
 * @param[in]  FG0.C: needs to be set to 0
 *
 * clobbered registers: x8, x16, x21, w2, w3
 * clobbered Flag Groups: FG0
 */
cond_sub_to_dmem:
  /* iterate over all limbs for conditional limb-wise subtraction */
  loop      x30, 5
    /* load limb of subtrahend (input B): w3 = dmem[x16+i] */
    bn.lid    x9, 0(x16++)

    /* move limb from bignum bufer to w2 */
    bn.movr   x11, x8++

    /* perform subtraction for a limb w3 = w2-1 */
    bn.subb   w3, w2, w3

    /* conditionally select subtraction result or unmodified limb */
    bn.sel    w2, w2, w3, FG1.C

    /* store selection result in dmem */
    bn.sid    x11, 0(x21++)

  ret

/**
 * Constant-time Montgomery modular multiply by one
 *
 * Returns: C = montmul(1,A) = A*R^(-1) mod M
 *
 * Routine for back-conversion from Montgomery domain.
 * This implements the limb-by-limb interleaved Montgomery Modular
 * Multiplication Algorithm, with one operand fixed to 1. This is only a
 * wrapper around the main loop body. For algorithmic implementation details
 * see the mont_loop subroutine.
 *
 * Flags: The states of both FG0 and FG1 depend on intermediate values and are
 *        not usable after return.
 *
 * @param[in]  x16: dmem pointer to first limb of modulus M
 * @param[in]  x19: dmem pointer to first limb of operand A
 * @param[in]  x21: dmem pointer to first limb of result C
 * @param[in]  x30: N, number of limbs
 * @param[in]  x31: N-1, number of limbs minus one
 * @param[in]  x8: pointer to temp reg, must be set to 4
 * @param[in]  x9: pointer to temp reg, must be set to 3
 * @param[in]  x10: pointer to temp reg, must be set to 4
 * @param[in]  x11: pointer to temp reg, must be set to 2
 * @param[in]   w1: m0d', Montgomery constant
 * @param[in]  w31: all-zero
 *
 * clobbered registers: x6, x7, x8, x12, x13, x21, x22,
 *                      w2, w3, w4 to w[4+N-1], w24 to w30
 * clobbered Flag Groups: FG0, FG1
 */
montmul_mul1:
  /* init regfile bigint buffer with zeros */
  bn.mov    w2, w31
  loop      x30, 1
    bn.movr   x10++, x11

  /* w2=1 this is operand B */
  bn.xor    w2, w2, w2
  bn.addi   w2, w2, 1

  /* save dmem pointers for operand A and modulus */
  addi      x6, x16, 0
  addi      x7, x19, 0

  /* iterate over limbs of operand B */
  loop      x30, 4

    /* restore  dmem pointers for operand A and modulus */
    addi      x16, x6, 0
    addi      x19, x7, 0

    /* Main loop body of Montgomery Multiplication algorithm */
    /* 1[i]*A */
    jal       x1, mont_loop

    /* all subsequent limbs of operand B are zero since B=1 */
    bn.mov    w2, w31

  /* restore dmem pointers for operand A and modulus */
  addi      x16, x6, 0
  addi      x19, x7, 0

  /* zeroize w2 and clear flags */
  bn.sub    w2, w2, w2, FG1

  /* iterate over all limbs of bigint buffer for limbwise comparison of
     buffer with the Modulus. After last loop cycle, FG1.C is set if bigint
     in buffer is larger than Modulus */
  loop      x30, 3

    /* load limb of limb of Modulus to w3 */
    bn.lid    x9, 0(x16++)

    /* load limb from bigint buffer to w2 */
    bn.movr   x11, x8++

    /* compare limb of flag with limb of Modulus */
    bn.cmpb   w2, w3, FG1

  /* restore pointers to bigint buffer in regfile */
  li         x8, 4
  li        x10, 4

  /* restore  dmem pointers for operand A and modulus */
  addi      x16, x6, 0
  addi      x19, x7, 0

  /* conditionally subtract Modulus from buffer and store result in
     dmem[x21] to dmem[x21+N] */
  bn.add    w31, w31, w31, FG0
  jal       x1, cond_sub_to_dmem

  /* restore  dmem pointers for operand A and modulus */
  addi      x16, x6, 0
  addi      x19, x7, 0
  bn.add    w31, w31, w31, FG0
  bn.add    w31, w31, w31, FG1
  ret

/**
 * Set FG0.C and FG1.C from GPR condition x14
 *
 * Inputs:
 *   x14: condition bit (0 or 1)
 *   x12: temporary DMEM buffer address (64 bytes, clobbered)
 *
 * Clobbered: x12, x13, x15, x16, w24, w25
 */
set_flags_from_cond:
  # Split x14 into shares x15 and x16
  csrrs x15, URND, x0
  andi  x15, x15, 1
  xor   x16, x14, x15

  # Clear temporary DMEM buffer (64 bytes)
  li    x13, 31
  bn.sid x13, 0(x12)
  bn.sid x13, 32(x12)

  # Write to temp buffer
  sw    x15, 0(x12)
  sw    x16, 32(x12)

  # Load to w24 and w25
  li    x13, 24
  bn.lid x13, 0(x12)
  li    x13, 25
  addi  x12, x12, 32
  bn.lid x13, 0(x12)

  # Set flags
  bn.sub w28, w31, w24, FG0
  bn.sub w28, w31, w25, FG1

  ret

/**
 * Masked WDR Select Loop
 *
 * Inputs:
 *   x15: source 0 address
 *   x16: source 1 address
 *   x17: destination address
 *   x30: loop count (N)
 *   FG0.C, FG1.C: select shares
 *
 * Clobbered: w0, w1, w2, w3, w4, w5
 */
masked_wdr_select_loop:
  li    x12, 24     # load to w24
  li    x13, 25     # load to w25
  li    x14, 2      # WDR index for dest is 2 (w2)
  loop x30, 9
    bn.lid x12, 0(x15++)
    bn.lid x13, 0(x16++)
    bn.wsrr w26, URND
    bn.wsrr w27, URND
    bn.sel w26, w24, w25, FG0.C
    bn.sel w27, w25, w24, FG0.C
    bn.wsrr w2, URND
    bn.sel w2, w27, w26, FG1.C
    bn.sid x14, 0(x17++)
  /* As fault protection accumulate the FG0, FG1 select bit */
  csrrs x12, FG0, x0
  andi  x12, x12, 1
  csrrs x13, FG1, x0
  andi  x13, x13, 1
  xor   x12, x12, x13
  xori  x12, x12, 1
  add   x18, x18, x12
  ret

/**
 * Masked WDR Select and Store Loop
 *
 * Inputs:
 *   x8: source 0 WDR base pointer (w4)
 *   x15: source 1 address in DMEM
 *   x16: destination 0 address in DMEM
 *   x17: destination 1 address in DMEM
 *   x30: loop count (N)
 *   FG0.C, FG1.C: select shares
 *
 * Clobbered: x12, x13, x22, x23, x24
 *            w0, w2, w24 to w29
 */
masked_wdr_select_store_loop:
  addi  x22, x8, 0  # pointer to w4
  li    x12, 0      # pointer to w0
  li    x13, 2      # pointer to w2
  loop  x30, 16
    bn.lid x13, 0(x15++)
    bn.movr x12, x22++
    bn.wsrr w24, URND
    bn.wsrr w25, URND
    bn.sel w24, w0, w2, FG0.C
    bn.sel w25, w2, w0, FG0.C
    bn.wsrr w26, URND
    bn.sel w26, w25, w24, FG1.C
    bn.wsrr w27, URND
    bn.wsrr w28, URND
    bn.sel w27, w2, w0, FG0.C
    bn.sel w28, w0, w2, FG0.C
    bn.wsrr w29, URND
    bn.sel w29, w28, w27, FG1.C
    bn.sid x23, 0(x16++)
    bn.sid x24, 0(x17++)
  /* As fault protection accumulate the FG0, FG1 select bit */
  csrrs x12, FG0, x0
  andi  x12, x12, 1
  csrrs x13, FG1, x0
  andi  x13, x13, 1
  xor   x12, x12, x13
  add   x26, x26, x12
  ret

/**
 * Computes the Hamming weight of a buffer in DMEM.
 *
 * @param[in] x15: DMEM pointer to the buffer
 * @param[in] x14: number of 32-bit words
 * @param[out] x12: computed Hamming weight
 *
 * Clobbers: x13, x14, x15, x16, x22, x23, x24
 */
hamming_weight_buf:
  # Load masks
  lui   x22, 0x55555
  addi  x22, x22, 1365 # 0x555
  lui   x23, 0x33333
  addi  x23, x23, 819  # 0x333
  lui   x24, 0x0f0f1
  addi  x24, x24, -241 # 0xf0f

  li    x12, 0

  loop  x14, 19
    lw    x13, 0(x15)
    addi  x15, x15, 4
    srli  x16, x13, 1
    and   x16, x16, x22
    and   x13, x13, x22
    add   x13, x13, x16
    srli  x16, x13, 2
    and   x16, x16, x23
    and   x13, x13, x23
    add   x13, x13, x16
    srli  x16, x13, 4
    add   x13, x13, x16
    and   x13, x13, x24
    srli  x16, x13, 8
    add   x13, x13, x16
    srli  x16, x13, 16
    add   x13, x13, x16
    andi  x13, x13, 0x7f
    add   x12, x12, x13

  ret
