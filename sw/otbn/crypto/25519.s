/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */
.text
.globl ed25519_gen_public_key
.globl ed25519_verify_var
.globl ed25519_check_isoncurve
.globl ed25519_sign_stage1
.globl ed25519_sign_stage2

/* Expose for testing only. */
.globl affine_encode
.globl affine_decode_var
.globl ext_scmul
.globl ext_scmul_sca
.globl ext_randomize_point
.globl ext_double
.globl ext_add
.globl ext_to_affine
.globl ed25519_isoncurve_ext
.globl x25519

/**
 * This library contains an implementation of the Ed25519 signature scheme
 * based on RFC 8032:
 *   https://datatracker.ietf.org/doc/html/rfc8032
 *
 * This implementation uses affine (x, y) coordinates at the interface but uses
 * the faster "extended twisted Edwards" coordinates internally. Procedures
 * that accept input in affine form are prefixed with affine_ and those that
 * accept input in extended form are prefixed with ext_.
 *
 * For verification, we slightly diverge from the RFC in terms of point
 * validation, because the RFC does not match most real-world code in certain
 * edge cases (and in fact, the RFC allows implementations to disagree with
 * each other on what constitutes a valid signature). A detailed walkthrough of
 * Ed25519 point validation issues and existing practice is here:
 *   https://hdevalence.ca/blog/2020-10-04-its-25519am
 *
 * Signatures constructed as requested by the RFC are unaffected by these
 * corner cases. However, maliciously constructed signatures can use these
 * small differences in validation criteria to cause problems for systems which
 * expect implementations to agree.
 *
 * In order to maximize compatibility and predictability, this implementation
 * adopts the ZIP215 set of validation criteria from Zcash, specified here:
 *   https://zips.z.cash/zip-0215
 *
 * Specifically, these rules are:
 *   - The scalar s in the signature must be canonical (< L). This matches the
 *     RFC but differs from some existing implementations such as the original
 *     "ref10".
 *   - The y coordinates of encoded points A and R are not required to be fully
 *     reduced modulo p (that is, it can be the case that y is in the
 *     range[2^255-19,2^255-1], which is not permitted by the RFC).
 *   - Encodings in which x=0 and the sign bit of x is 1 are permitted (the RFC
 *     disallows this).
 *   - Signatures must satisfy the "batched" equation [8][S]B = [8]R +
 *     [8][k]A', rather than the "unbatched" equation without the
 *     multiplications by 8 (the RFC allows implementers to check either, but
 *     they are not always equivalent for dishonestly constructed signatures).
 */

/**
 * Hardened values to encode success/failure of signature verification and
 * point decoding.
 *
 * Encoding generated with
 * $ ./util/design/sparse-fsm-encode.py -d 21 -m 2 -n 32 \
 *     -s 1409634733 --language=c --avoid-zero
 *
 * Minimum Hamming distance: 21
 * Maximum Hamming distance: 21
 * Minimum Hamming weight: 21
 * Maximum Hamming weight: 22
 */
/* TODO: It would be nice to use these .equ declarations for success/failure
   magic values, but they cause errors in the assembler from the LI
   instructions.

.equ FAILURE,          0x1d4
.equ SUCCESS,          0x739
*/

/**
 * Constants for accessing flags.
 */
.equ FG0,          0x7c0

/**
 * Ed25519 public key computation.
 *
 * Provided a private key this function calculates the public key.
 *
 * Returns A_ (encoded public key point).
 *
 * This routine runs in constant time.
 *
 * Flags: Flags have no meaning beyond the scope of this subroutine.
 *
 * @param[in]  [w15:w14]: mu = floor(2^512 / L) (precomputed constant)
 * @param[in]  w31:       all-zero
 * @param[in]  MOD:       L, modulus
 * @param[in]  dmem[ed25519_hash_h_low]: lower half of precomputed hash h, 256 bits
 * @param[out] dmem[ed25519_public_key]: encoded public key A_, 256 bits
 *
 * clobbered registers: x2 to x3, w2 to w30
 * clobbered flag groups: FG0
 */
ed25519_gen_public_key:
  /* Set up scalar arithmetic for the scalar reductions.
       MOD <= L.
       [w15:w14] <= mu. */
  jal x1, sc_init

  /* Load the arithmetic shares (s0, s1) of the precomputed and clamped secret
     s and reduce them modulo L. */

  /* [w17:w16] <= s0. */
  li       x2, 16
  la       x3, ed25519_s0
  bn.lid   x2++, 0(x3)
  bn.lid   x2++, 32(x3)

  /* w28 <= [w17:w16] mod L = s0 mod L. */
  jal x1, sc_reduce
  bn.mov w2, w18

  /* Clear w16-w18 with randomness before loading the second share s1. */
  bn.wsrr w16, URND
  bn.wsrr w17, URND
  bn.wsrr w18, URND
  bn.sub  w31, w31, w31 /* Clear flags */

  /* [w17:w16] <= s1. */
  li       x2, 16
  la       x3, ed25519_s1
  bn.lid   x2++, 0(x3)
  bn.lid   x2++, 32(x3)

  /* w18 <= [w17:w16] mod L = s1 mod L. */
  jal x1, sc_reduce
  bn.mov w4, w18

  /* Set up for field arithmetic in preparation for scalar multiplication.
       MOD <= p
       w19 <= 19 */
  jal      x1, fe_init

  /* Initialize curve parameter d.
       w30 <= dmem[d] = (-121665/121666) mod p */
  li      x2, 29
  la      x3, ed25519_d
  bn.lid  x2, 0(x3)

  /* Precompute (2*d) mod p in preparation for scalar multiplication.
       w29 <= (w29 + w29) mod p = (2 * d) mod p */
  bn.addm  w29, w29, w29

  /* w30 <= 38 */
  bn.addi w30, w31, 38

  /* Load the base point B (in affine coordinates).
       w6 <= dmem[ed25519_Bx] = B.x
       w7 <= dmem[ed25519_By] = B.y */
  li       x2, 6
  la       x3, ed25519_Bx
  bn.lid   x2++, 0(x3)
  la       x3, ed25519_By
  bn.lid   x2, 0(x3)

  /* Convert B to extended coordinates.
       [w9:w6] <= extended(B) = (B.X, B.Y, B.Z, B.T) */
  jal      x1, affine_to_ext

  /* Compute the public key point A = [s0 - s1]B.
       [w13:w10] <= (w2 - w4) * [w9:w6] = [s0 - s1]B */
  li       x5, 0  /* Ed25519 mode: use rnd * L */
  jal      x1, ext_scmul_sca

  /* Check that A is a curve point in projective space. */
  jal      x1, ed25519_isoncurve_ext
  jal      x1, trigger_fault_if_fg0_not_z

  /* Convert A to affine coordinates.
       w10 <= A.x, w11 <= A.y */
  jal      x1, ext_to_affine

  /* Encode A.
       w11 <= encode(w10, w11) = A_ */
  jal      x1, affine_encode

  /* Write encoded A (A_) to DMEM.
       dmem[ed25519_public_key] <= w11 = A_ */
  li       x2, 11
  la       x3, ed25519_public_key
  bn.sid   x2, 0(x3)

  ret

/**
 * Top-level Ed25519 signature verification operation.
 *
 * Returns SUCCESS or FAILURE.
 *
 * This routine follows RFC 8032, section 5.1.7, but because SHA-512 is not in
 * the same OTBN program we have to slightly rearrange the order of operations.
 * In particular, we assume that Ibex computes step 2 (computation of k =
 * SHA2-512(dom2(F,C) || R_ || A_ || PH(M)), where R_ and A_ are the encoded
 * values of curve points from the signature and public key respectively). This
 * procedure takes k, S, and the encoded points R_ and A_ as arguments, and
 * does the following:
 *
 *   1. Decodes and checks validity of the points R and A.
 *   2. Decodes and checks the range of the scalar value S.
 *   3. Checks the group equation [8][S]B = [8]R + [8][k]A.
 *
 * This verification uses the ZIP15 point validation criteria, so it checks
 * that S < L and always uses the group equation with the cofactors of 8 rather
 * than the optional version without these also offered by the RFC. See the
 * comments about ZIP15 at the top of this file for details.
 *
 * This routine runs in variable time.
 *
 * Flags: Flags have no meaning beyond the scope of this subroutine.
 *
 * @param[in]  w31: all-zero
 * @param[in]  dmem[ed25519_hash_k]: precomputed hash k, 512 bits
 * @param[in]  dmem[ed25519_sig_R]: encoded signature point R_, 256 bits
 * @param[in]  dmem[ed25519_sig_S]: signature scalar S, 256 bits
 * @param[in]  dmem[ed25519_public_key]: encoded public key A_, 512 bits
 * @param[out] dmem[ed25519_verify_result]: SUCCESS or FAILURE
 *
 * clobbered registers: x2 to x4, x20 to x23, w2 to w30
 * clobbered flag groups: FG0
 */
ed25519_verify_var:
  /* Set up for scalar arithmetic.
       [w15:w14] <= mu
       MOD <= L */
  jal      x1, sc_init

  /* Load the 512-bit precomputed hash k.
       [w17:w16] <= k */
  li       x2, 16
  la       x3, ed25519_hash_k
  bn.lid   x2, 0(x3)
  addi     x2, x2, 1
  la       x3, ed25519_hash_k /* load it again for redundancy */
  addi     x3, x3, 32
  bn.lid   x2, 0(x3)

  /* Reduce k modulo L.
       w18 <= [w17:w16] mod L = k mod L */
  jal      x1, sc_reduce

  /* Save k mod L for later.
       w3 <= w18 = k mod L */
  bn.mov   w3, w18

  /* Load the 512-bit signature (R_ || S).
       w11 <= R_
        w1 <= S */
  li       x2, 11
  la       x3, ed25519_sig_R
  bn.lid   x2, 0(x3)
  li       x2, 1
  la       x3, ed25519_sig_S
  bn.lid   x2, 0(x3)

  /* Check that S is in range (0 <= S < L). */

  /* w27 <= MOD = L */
  bn.wsrr  w27, 0x0
  /* FG0.C <= (w1 - w27) <? 0 = S <? L */
  bn.cmp   w1, w27
  /* x2 <= FG0[0] = FG0.C */
  csrrs    x2, FG0, x0
  andi     x2, x2, 1

  /* Fail if S >= L. */
  li       x3, 1
  bne      x2, x3, verify_fail

  /* Compute (8 * S) mod L.
       w1 <= (2 * (2 * (2 * w1) mod L) mod L) mod L = (8 * S) mod L */
  bn.addm  w1, w1, w1
  bn.addm  w1, w1, w1
  bn.addm  w1, w1, w1

  /* Set up for field arithmetic in preparation for scalar multiplication and
     point addition.
       MOD <= p
       w19 <= 19 */
  jal      x1, fe_init

  /* Initialize curve parameter d.
       w29 <= dmem[d] = (-121665/121666) mod p */
  li      x2, 29
  la      x3, ed25519_d
  bn.lid  x2, 0(x3)

  /* Decode the signature point R.
       x20 <= SUCCESS or FAILURE
       [w11:w10] <= decode(w11) = decode(R_) = (R.x, R.y) */
  jal     x1, affine_decode_var

  /* If R was not a valid point (x20 != SUCCESS), fail. */
  li      x21, 0x739
  bne     x20, x21, verify_fail

  /* Save R (in affine coordinates) for later.
       [w5:w4] <= [w11:w10] = R */
  bn.mov  w4, w10
  bn.mov  w5, w11

  /* Load the encoded public key A_.
       w11 <= dmem[ed25519_public_key] = A_ */
  li       x2, 11
  la       x3, ed25519_public_key
  bn.lid   x2, 0(x3)

  /* Decode the public key point A.
       x20 <= SUCCESS or FAILURE
       [w11:w10] <= decode(w11) = decode(A_) = (A.x, A.y) */
  jal      x1, affine_decode_var

  /* If A was not a valid point (x20 != SUCCESS), fail. */
  bne      x20, x21, verify_fail

  /* Precompute (2*d) mod p in preparation for scalar multiplication.
       w29 <= (w29 + w29) mod p = (2 * d) mod p */
  bn.addm  w29, w29, w29

  /* w30 <= 38 */
  bn.addi w30, w31, 38

  /* Convert A to extended coordinates.
      [w9:w6] <= extended(A) = (A.X, A.Y, A.Z, A.T) */
  bn.mov   w6, w10
  bn.mov   w7, w11
  jal      x1, affine_to_ext

  /* w28 <= w3 = k mod L */
  bn.wsrr  w28, URND /* pre-randomize */
  bn.mov   w28, w3

  /* [w13:w10] <= w28 * [w9:w6] = [k]A */
  jal      x1, ext_scmul

  /* Compute [8][k]A with three doublings. */
  /* [w13:w10] <= [w13:w10] + [w13:w10] = [2][k]A */
  jal      x1, ext_double
  /* [w13:w10] <= [w13:w10] + [w13:w10] = [4][k]A */
  jal      x1, ext_double
  /* [w13:w10] <= [w13:w10] + [w13:w10] = [8][k]A */
  jal      x1, ext_double

  /* Convert R to extended coordinates.
       [w9:w6] <= extended(R) = (R.X, R.Y, R.Z, R.T) */
  bn.mov   w6, w4
  bn.mov   w7, w5
  jal      x1, affine_to_ext

  /* Check if [8][k]A is the identity point.
     If [8][k]A = O, its X-coordinate (w10) is 0 mod p. */
  bn.cmp   w10, w31
  csrrs    x2, FG0, x0
  andi     x2, x2, 8
  li       x3, 8
  beq      x2, x3, verify_fail

  /* Store the intermediate result [8][k]A for later.
       [w5:w2] <= [w13:w10] = [8][k]A */
  bn.mov   w2, w10
  bn.mov   w3, w11
  bn.mov   w4, w12
  bn.mov   w5, w13

  /* Compute [8]R with three doublings. */

  /* [w13:w10] <= [w9:w6] = R */
  bn.mov   w10, w6
  bn.mov   w11, w7
  bn.mov   w12, w8
  bn.mov   w13, w9
  /* [w13:w10] <= [w13:w10] + [w13:w10] = [2]R */
  jal      x1, ext_double
  /* [w13:w10] <= [w13:w10] + [w13:w10] = [4]R */
  jal      x1, ext_double
  /* [w13:w10] <= [w13:w10] + [w13:w10] = [8]R */
  jal      x1, ext_double

  /* Compute the right-hand side of the curve equation.
       [w13:w10] <= [w13:w10] + [w5:w2] = [8]R + [8][k]A */
  bn.mov   w14, w2
  bn.mov   w15, w3
  bn.mov   w16, w4
  bn.mov   w17, w5
  jal      x1, ext_add

  /* Store the right-hand side for later.
       [w5:w2] <= [w13:w10] = [8]R + [8][k]A */
  bn.mov   w2, w10
  bn.mov   w3, w11
  bn.mov   w4, w12
  bn.mov   w5, w13

  /* Load the base point B (in affine coordinates).
       w6 <= dmem[ed25519_Bx] = B.x
       w7 <= dmem[ed25519_By] = B.y */
  li       x2, 6
  la       x3, ed25519_Bx
  bn.lid   x2++, 0(x3)
  la       x3, ed25519_By
  bn.lid   x2, 0(x3)

  /* Convert B to extended coordinates.
       [w9:w6] <= extended(B) = (B.X, B.Y, B.Z, B.T) */
  jal      x1, affine_to_ext

  /* w28 <= w1 = (8 * S) mod L */
  bn.mov   w28, w1

  /* Compute the left-hand side of the curve equation.
       [w13:w10] <= w28 * [w9:w6] = [8][S]B */
  jal      x1, ext_scmul

  /* Check that LHS is a curve point in projective space. */
  jal      x1, ed25519_isoncurve_ext
  jal      x1, trigger_fault_if_fg0_not_z

  /* Convert LHS [8][S]B to affine. */
  jal      x1, ext_to_affine

  /* Encode LHS. */
  jal      x1, affine_encode

  /* Write encoded LHS to dmem[ed25519_verify_lhs] */
  li       x2, 11
  la       x3, ed25519_verify_lhs
  bn.sid   x2, 0(x3)

  /* Prepare RHS [8]R + [8][k]A for encoding.
     [w5:w2] holds the RHS from earlier. Move it to [w13:w10] */
  bn.mov   w10, w2
  bn.mov   w11, w3
  bn.mov   w12, w4
  bn.mov   w13, w5

  /* Check that RHS is a curve point in projective space. */
  jal      x1, ed25519_isoncurve_ext
  jal      x1, trigger_fault_if_fg0_not_z

  /* Convert RHS to affine. */
  jal      x1, ext_to_affine

  /* Encode RHS. */
  jal      x1, affine_encode

  /* Write encoded RHS to dmem[ed25519_verify_rhs] */
  li       x2, 11
  la       x3, ed25519_verify_rhs
  bn.sid   x2, 0(x3)

  /* Exit with SUCCESS. */
  li       x23, 0x739
  la       x4, ed25519_verify_result
  sw       x23, 0(x4)

  ret

  verify_fail:
  /* Write FAILURE.
     dmem[ed25519_verify_result] <= x22 = FAILURE */
  li       x22, 0x1d4
  la       x4, ed25519_verify_result
  sw       x22, 0(x4)
  ret

/**
 * Check if an encoded Ed25519 point is on the curve.
 *
 * Returns SUCCESS or FAILURE in dmem[ed25519_verify_result].
 *
 * This routine runs in constant time.
 *
 * Flags: Flags have no meaning beyond the scope of this subroutine.
 *
 * @param[in]  w31: all-zero
 * @param[in]  dmem[ed25519_public_key]: encoded point A_, 256 bits
 * @param[out] dmem[ed25519_verify_result]: SUCCESS or FAILURE
 *
 * clobbered registers: x2 to x11, x20, w10 to w12, w19 to w26, w29
 * clobbered flag groups: FG0
 */
ed25519_check_isoncurve:
  /* Set up for field arithmetic.
       MOD <= p
       w19 <= 19 */
  jal      x1, fe_init

  /* Initialize curve parameter d.
       w29 <= dmem[ed25519_d] = (-121665/121666) mod p */
  li       x2, 29
  la       x3, ed25519_d
  bn.lid   x2, 0(x3)

  /* Load the encoded point A_.
       w11 <= dmem[ed25519_public_key] = A_ */
  li       x2, 11
  la       x3, ed25519_public_key
  bn.lid   x2, 0(x3)

  /* Decode and validate the point.
       x20 <= SUCCESS or FAILURE
       [w11:w10] <= decode(w11) */
  jal      x1, affine_decode_var

  /* Write the result to DMEM.
       dmem[ed25519_verify_result] <= x20 */
  la       x4, ed25519_verify_result
  sw       x20, 0(x4)

  ret

/**
 * Top-level Ed25519 signature generation operation (first stage).
 *
 * Returns R_ (encoded signature point) and A_ (encoded public key point).
 *
 * The signature generation is split into two stages, because this program does
 * not have direct access to a SHA-512 implementation and therefore must pass
 * data to Ibex when a hash is needed. Ibex may then compute the hash, most
 * likely using a separate OTBN program, but the details of how are irrelevant
 * to this program. The full process looks like this:
 *   Ibex:
 *    - Inputs: secretkey, M
 *    - Compute h = SHA-512(secretkey). Denote the second half of h as prefix.
 *    - Compute r = SHA-512(dom2(F, C) || prefix || PH(M))
 *    - Outputs: h, r, PH(M)
 *   Stage 1:
 *    - Inputs: h (first half only), r
 *    - Construct the secret scalar s from the first half of h.
 *    - Compute the public key A = [s]B. Encode A as A_.
 *    - Compute the signature point R = [r]B. Encode R as R_.
 *    - Ouputs: R_, A_
 *  Ibex:
 *    - Inputs: R_, A_, PH(M)
 *    - Compute k = SHA-512(dom2(F, C) || R_ || A_ || PH(M))
 *    - Outputs: k
 *   Stage 2:
 *    - Inputs: h (first half only), r, k
 *    - Construct the secret scalar s from the first half of h.
 *    - Compute the signature scalar S = (r + k * s) mod L.
 *    - Ouputs: S
 *
 * This routine runs in constant time.
 *
 * If the computed signature point R is in the small subgroup (i.e. [8]R is the
 * identity), this routine will trigger a fault and abort.
 *
 * Flags: Flags have no meaning beyond the scope of this subroutine.
 *
 * @param[in]  w31: all-zero
 * @param[in]  dmem[ed25519_hash_r]: precomputed hash r, 512 bits
 * @param[in]  dmem[ed25519_hash_h_low]: lower half of precomputed hash h, 256 bits
 * @param[out] dmem[ed25519_sig_R]: encoded signature point R_, 256 bits
 * @param[out] dmem[ed25519_public_key]: encoded public key A_, 256 bits
 *
 * clobbered registers: x2 to x3, w2 to w30
 * clobbered flag groups: FG0
 */
ed25519_sign_stage1:
  /* Calculate and write encoded public key A (A_) to DMEM.
       dmem[ed25519_public_key] <= A_

     Furthermore, set up for field arithmetic in preparation for scalar multiplication.
       MOD <= p
       w19 <= 19

     And initialize curve parameter d.
       w30 <= dmem[d] = (-121665/121666) mod p

     Lastly, load B in extended coordinates.
       [w9:w6] <= extended(B) = (B.X, B.Y, B.Z, B.T)*/
  jal      x1, ed25519_gen_public_key

  /* Set up for scalar arithmetic.
       [w15:w14] <= mu
       MOD <= L */
  jal      x1, sc_init

  /* Load the 640-bit shares (r0, r1) of the precomputed hash r and reduce
     them. */

  /* [w22:w20] <= r0. */
  li       x2, 20
  la       x3, ed25519_r0
  bn.lid   x2++, 0(x3)
  bn.lid   x2++, 32(x3)
  bn.lid   x2++, 64(x3)

  /* w2 <= [w22:w20] mod L = r0 mod L. */
  jal x1, sc_reduce_768
  bn.mov w2, w18

  /* Overwrite w16-w18 and w20-w22 with randomness before loading the second share r1. */
  bn.wsrr w16, URND
  bn.wsrr w17, URND
  bn.wsrr w18, URND
  bn.wsrr w20, URND
  bn.wsrr w21, URND
  bn.wsrr w22, URND

  /* [w22:w20] <= r1. */
  li       x2, 20
  la       x3, ed25519_r1
  bn.lid   x2++, 0(x3)
  bn.lid   x2++, 32(x3)
  bn.lid   x2++, 64(x3)

  /* w4 <= [w22:w20] mod L = r1 mod L. */
  jal x1, sc_reduce_768
  bn.mov w4, w18

  /* Set up for field arithmetic in preparation for scalar multiplication.
       MOD <= p
       w19 <= 19 */
  jal x1, fe_init

  /* Compute the signature point R = [r0 - r1]B.
       [w13:w10] <= (w2 - w4) * [w9:w6] = [r0 - r1]B */
  li       x5, 0  /* Ed25519 mode: use rnd * L */
  jal      x1, ext_scmul_sca

  /* Check that R is a curve point in projective space. */
  /* With instruction count checking this will cause a crash but this only triggers on a fault. */
  jal      x1, ed25519_isoncurve_ext
  jal      x1, trigger_fault_if_fg0_not_z

  /* Save R to DMEM because we are going to clobber it to check if [8]R is identity. */
  la       x3, ed25519_temp_R
  li       x2, 10
  bn.sid   x2++, 0(x3)
  bn.sid   x2++, 32(x3)
  bn.sid   x2++, 64(x3)
  bn.sid   x2, 96(x3)

  /* Compute [8]R = [2][2][2]R */
  jal      x1, ext_double
  jal      x1, ext_double
  jal      x1, ext_double

  /* Check if [8]R is the identity element (0, Z, Z, 0) mod p.
     Since [8]R is on the curve, it is the identity if and only if X == 0.
     (The only other point on the curve with X == 0 is (0, -1) which has order 2,
     implying R has order 16, which is impossible since the curve has no points
     of order 16).
     X is w10. */

  /* Check X == 0 */
  bn.cmp   w10, w31
  csrrs    x2, FG0, x0
  andi     x2, x2, 8      /* x2 is 8 if X == 0 (identity), else 0 */

  /* We want to fail if it IS identity.
     So we want FG0.Z to be 0 if identity (x2 is 8), and 1 if not identity (x2 is 0).
     FG0.Z is bit 3 (value 8).
     So we set FG0.Z = 8 - x2 = x2 ^ 8. */
  xori     x2, x2, 8      /* x2 is 0 if identity, 8 if not */

  /* Write to FG0. This clears other flags but we don't care. */
  csrrw    x0, FG0, x2

  /* Trigger fault if FG0.Z is 0 (which means it was identity) */
  jal      x1, trigger_fault_if_fg0_not_z

  /* Restore R from DMEM */
  la       x3, ed25519_temp_R
  li       x2, 10
  bn.lid   x2++, 0(x3)
  bn.lid   x2++, 32(x3)
  bn.lid   x2++, 64(x3)
  bn.lid   x2, 96(x3)

  /* Convert R to affine coordinates.
       w10 <= R.x, w11 <= R.y */
  jal      x1, ext_to_affine

  /* Encode R.
       w11 <= encode(w10, w11) = R_ */
  jal      x1, affine_encode

  /* Write encoded R (R_) to DMEM.
       dmem[ed25519_sig_R] <= w11 = R_ */
  li       x2, 11
  la       x3, ed25519_sig_R
  bn.sid   x2, 0(x3)

  ret

/**
 * Top-level Ed25519 signature generation operation (second stage).
 *
 * Returns S (a scalar modulo L), the second half of the signature.
 *
 * See the docstring of ed25519_sign_stage1 for details about the breakdown of
 * the signature generation into two stages. This second stage takes inputs h,
 * r, and k, where r and k are SHA-512 hashes, and h is the first half of a
 * SHA-512 hash. This routine:
 *    - Reduces r and k modulo L (for efficiency)
 *    - Constructs the secret scalar s from the first half of h.
 *    - Computes the signature scalar S = (r + k * s) mod L.
 *
 * This routine runs in constant time.
 *
 * Flags: Flags have no meaning beyond the scope of this subroutine.
 *
 * @param[in]  w31: all-zero
 * @param[in]  dmem[ed25519_hash_k]: precomputed hash k, 512 bits
 * @param[in]  dmem[ed25519_hash_r]: precomputed hash r, 512 bits
 * @param[in]  dmem[ed25519_hash_h_low]: lower half of precomputed hash h, 256 bits
 * @param[out] dmem[ed25519_sig_S]: signature scalar S, 256 bits
 *
 * clobbered registers: x2 to x4, x20 to x23, w2 to w30
 * clobbered flag groups: FG0
 */
ed25519_sign_stage2:
  /* Set up for scalar arithmetic.
       [w15:w14] <= mu
       MOD <= L */
  jal      x1, sc_init

  /* Load the 640-bit shares (r0, r1) of the precomputed hash r and reduce
     them. */

  /* [w22:w20] <= r0. */
  li       x2, 20
  la       x3, ed25519_r0
  bn.lid   x2++, 0(x3)
  bn.lid   x2++, 32(x3)
  bn.lid   x2++, 64(x3)

  /* w5 <= [w22:w20] mod L = r0 mod L. */
  jal x1, sc_reduce_768
  bn.mov w5, w18

  /* Overwrite w16-w18 and w20-w22 with randomness before loading the second share r1. */
  bn.wsrr w16, URND
  bn.wsrr w17, URND
  bn.wsrr w18, URND
  bn.wsrr w20, URND
  bn.wsrr w21, URND
  bn.wsrr w22, URND

  /* [w22:w20] <= r1. */
  li       x2, 20
  la       x3, ed25519_r1
  bn.lid   x2++, 0(x3)
  bn.lid   x2++, 32(x3)
  bn.lid   x2++, 64(x3)

  /* w6 <= [w22:w20] mod L = r1 mod L. */
  jal x1, sc_reduce_768
  bn.mov w6, w18

  /* Load the 512-bit precomputed hash k.
       [w17:w16] <= k */
  li       x2, 16
  la       x3, ed25519_hash_k
  bn.lid   x2, 0(x3++)
  addi     x2, x2, 1
  bn.lid   x2, 0(x3)

  /* Reduce k modulo L.
       w18 <= [w17:w16] mod L = k mod L */
  jal      x1, sc_reduce

  /* Save k for later.
       w4 <= k mod L */
  bn.mov   w4, w18

  /* Load the arithmetic shares (s0, s1) of the precomputed and clamped secret
     s and reduce them modulo L. */

  /* [w17:w16] <= s0. */
  li       x2, 16
  la       x3, ed25519_s0
  bn.lid   x2++, 0(x3)
  bn.lid   x2++, 32(x3)

  /* w7 <= [w17:w16] mod L = s0 mod L. */
  jal x1, sc_reduce
  bn.mov w7, w18

  /* Clear w16-w18 with randomness before loading the second share s1. */
  bn.wsrr w16, URND
  bn.wsrr w17, URND
  bn.wsrr w18, URND
  bn.sub  w31, w31, w31 /* Clear flags */

  /* [w17:w16] <= s1. */
  li       x2, 16
  la       x3, ed25519_s1
  bn.lid   x2++, 0(x3)
  bn.lid   x2++, 32(x3)

  /* w8 <= [w17:w16] mod L = s1 mod L. */
  jal x1, sc_reduce
  bn.mov w8, w18

  /* Clear w16-w18 with randomness before computing k * s0 mod L. */
  bn.wsrr w16, URND
  bn.wsrr w17, URND
  bn.wsrr w18, URND

  /* Compute the signature scalar S = (r0 + (k * s0)) - (r1 + (k * s1)) mod L. */

  /* w7 <= w4 * [w22:w21] mod L = k * s0 mod L. */
  bn.mov w21, w4
  bn.mov w22, w7
  jal x1, sc_mul
  bn.mov w7, w18

  /* Clear w16-w18 and w22 with randomness before computing k * s1 mod L. */
  bn.wsrr w16, URND
  bn.wsrr w17, URND
  bn.wsrr w18, URND
  bn.wsrr w22, URND

  /* w8 <= w4 * [w22:w21] mod L = k * s1 mod L. */
  bn.mov w21, w4
  bn.mov w22, w8
  jal x1, sc_mul
  bn.mov w8, w18

  /* w5 <= w5 + w7 mod L = (r0 + (k * s0)) mod L. */
  bn.addm w5, w5, w7

  bn.xor w31, w31, w31 /* dummy */

  /* w6 <= w6 + w8 mod L = (r1 + (k * s1)) mod L. */
  bn.addm w6, w6, w8

  /* w4 <= w5 - w6 mod L = S = (r0 + (k * s0)) - (r1 + (k * s1)) mod L. */
  bn.subm w4, w5, w6

  /* Write S to dmem.
       dmem[ed25519_sig_S] <= w4 = S */
  li       x2, 4
  la       x3, ed25519_sig_S
  bn.sid   x2, 0(x3)

  ret

/**
 * Convert a point from affine (x, y) to extended (X, Y, Z, T) coordinates.
 *
 * Returns (X, Y, Z, T) = (x, y, 1, (x*y) mod p)
 *
 * The standard way to represent a point on an elliptic curve is with (X, Y)
 * coordinates. However, alternative point representations using multiple
 * related variables are often much faster. In this case, an "extended twisted
 * Edwards" point (X, Y, Z, T) is related to an affine point (x, y) with the
 * following equations (in terms of the coordinate finite field modulo p):
 *   x = (X / Z)
 *   y = (Y / Z)
 *   x*y = T / Z
 *
 * To convert an affine point into extended form, therefore, we can just set
 * X=x, Y=y, Z=1, and T=(x*y) mod p.
 *
 * More details can be found in the original paper and the Explicit Formulas
 * Database:
 *   https://eprint.iacr.org/2008/522.pdf
 *   https://hyperelliptic.org/EFD/g1p/auto-twisted.html
 *
 * Here, we follow the same convention as the Explicit Formulas Database and
 * represent affine coordinates with lowercase (x, y) and extended coordinates
 * with uppercase (X, Y, Z, T).
 *
 * This routine runs in constant time.
 *
 * Flags: Flags have no meaning beyond the scope of this subroutine.
 *
 * @param[in]  w6: input x (x < p)
 * @param[in]  w7: input y (y < p)
 * @param[in]  w19: constant, w19 = 19
 * @param[in]  MOD: p, modulus = 2^255 - 19
 * @param[in]  w31: all-zero
 * @param[out] w6: output X (X < p)
 * @param[out] w7: output Y (Y < p)
 * @param[out] w8: output Z (Z < p)
 * @param[out] w9: output T (T < p)
 *
 * clobbered registers: w6 to w9, w18, w20 to w23
 * clobbered flag groups: FG0
 */
affine_to_ext:
  /* w8 <= 1 = Z */
  bn.addi  w8, w31, 1

  /* w22 <= (w6 * w7) mod p = T */
  bn.mov  w22, w6
  bn.mov  w23, w7
  jal     x1, fe_mul
  /* w9 <= w22 = T */
  bn.mov  w9, w22

  /* X=x and Y=y, so nothing needs to be done for these. */

  ret

/**
 * Convert a point from extended (X, Y, Z, T) to affine (x, y) coordinates.
 *
 * Returns (x, y) = ((X * Z^-1) mod p, (Y * Z^-1) mod p)
 *
 * See `affine_to_ext` for background on affine vs extended coordinates. To
 * convert a point from extended to affine coordinates, we need to compute:
 *   x = (X / Z)
 *   y = (Y / Z)
 *
 * As always, operations on the coordinates are in terms of the coordinate
 * field modulo p. Therefore, to divide by Z, what we actually need to do is
 * compute the inverse of Z modulo p, and then multiply by X and Y. The T input
 * is not actually needed for this computation, so it is omitted here.
 *
 * This routine runs in constant time.
 *
 * Flags: Flags have no meaning beyond the scope of this subroutine.
 *
 * @param[in]  w10: input X (X < p)
 * @param[in]  w11: input Y (Z < p)
 * @param[in]  w12: input Z (Z < p)
 * @param[in]  w19: constant, w19 = 19
 * @param[in]  w31: all-zero
 * @param[in]  MOD: p, modulus = 2^255 - 19
 * @param[out] w10: output x (x < p)
 * @param[out] w11: output y (y < p)
 *
 * clobbered registers: w10, w11, w14 to w18, w20 to w23
 * clobbered flag groups: FG0
 */
ext_to_affine:
  /* w22 <= (Z^-1) mod p */
  bn.mov  w16, w12
  jal     x1, fe_inv
  /* w23 <= w22 = (Z^-1) mod p */
  bn.mov  w23, w22

  /* w22 <= (w10 * w23) mod p = (X * Z^-1) mod p = x */
  bn.mov  w22, w10
  jal     x1, fe_mul
  /* w10 <= w22 = x */
  bn.mov  w10, w22

  /* w22 <= (w11 * w23) mod p = (Y * Z^-1) mod p = y */
  bn.mov  w22, w11
  jal     x1, fe_mul
  /* w11 <= w22 = y */
  bn.mov  w11, w22

  ret

/**
 * Encode a point as described in RFC 8032, section 5.1.2.
 *
 * Returns enc = y | (lsb(x) << 255).
 *
 * The input point is in affine coordinates (x, y). From the RFC:
 *
 *   First, encode the y-coordinate as a little-endian string of 32 octets.
 *   The most significant bit of the final octet is always zero. To form the
 *   encoding of the point, copy the least significant bit of the x-coordinate
 *   to the most significant bit of the final octet.
 *
 * This encoding is sufficient for Ed25519 because each y corresponds to at
 * most two x coordinates, which have different least-significant bits.
 *
 * This routine runs in constant time.
 *
 * Flags: Flags have no meaning beyond the scope of this subroutine.
 *
 * @param[in]  w10: input x (x < p)
 * @param[in]  w11: input y (y < p)
 * @param[in]  w31: all-zero
 * @param[out] w11: enc, resulting encoded point
 *
 * clobbered registers: w10, w11
 * clobbered flag groups: FG0
 */
affine_encode:
  /* w10 <= lsb(x) << 255 */
  bn.rshi  w10, w10, w31 >> 1
  /* w11 <= w11 | w10 = y | (lsb(x) << 255) = enc */
  bn.or    w11, w11, w10
  ret

/**
 * Decode a point (see RFC 8032, section 5.1.3).
 *
 * Returns (x, y), the decoded point in affine coordinates.
 *
 * Broadly, point decoding involves:
 *   - Extracting the y value and lsb(x)
 *   - Solving the curve equation to get two candidates for x.
 *   - Use lsb(x) to select the correct candidate.
 *
 * In order to allow instruction count checking for fault injection protection,
 * this runs in constant time.
 *
 * To achieve constant-time execution, this routine computes both possible
 * roots and uses branchless hardware selection (bn.sel) and bitwise masking
 * to apply the correct root and status code.
 *
 * Flags: Flags have no meaning beyond the scope of this subroutine.
 *
 * @param[in]  w11: encoded point: y | (lsb(x) << 255)
 * @param[in]  w19: constant, w19 = 19
 * @param[in]  w29: constant, w29 = d = (-121665/121666) mod p
 * @param[in]  w31: all-zero
 * @param[in]  MOD: p, modulus = 2^255 - 19
 * @param[out] x20: SUCCESS or FAILURE code
 * @param[out] w10: output x (x < p) (only valid if x20=SUCCESS)
 * @param[out] w11: output y (y < p) (only valid if x20=SUCCESS)
 *
 * clobbered registers: x2, x5 to x7, w10, w11, w14 to w18, w20 to w28
 * clobbered flag groups: FG0
 */
affine_decode_var:
  /* Extract lsb(x) from the encoded point.
       w24 <= w11 >> 255 = lsb(x) */
  bn.rshi  w24, w31, w11 >> 255

  /* Extract y from the encoded point.
       w11 <= w11[254:0] = y */
  bn.rshi  w11, w11, w31 >> 255
  bn.rshi  w11, w31, w11 >> 1

   /* Solve the curve equation to get a candidate root. From RFC 8032,
     section 5.1.3, step 2:

       To recover the x-coordinate, the curve equation implies
       x^2 = (y^2 - 1) / (d y^2 + 1) (mod p).  The denominator is always
       non-zero mod p.  Let u = y^2 - 1 and v = d y^2 + 1.  To compute
       the square root of (u/v), the first step is to compute the
       candidate root r = (u/v)^((p+3)/8).  This can be done with the
       following trick, using a single modular powering for both the
       inversion of v and the square root:

                          (p+3)/8      3        (p-5)/8
                 r = (u/v)        = u v  (u v^7)         (mod p)

     Note: the RFC uses the name "x" for the candidate root, but we use "r"
     instead to distinguish the candidate root from the final computed x
     coordinate.

     The RFC doesn't give the mathematical background for why this formula
     works, but here's some quick intuition:
       - Euler's criterion states that if n has a square root modulo p, then
         n^((p-1) / 2) mod p = 1 (and if there's no square root, it's p-1).
       - Fermat's Little Theorem states that the inverse of n modulo p (where p
         is prime and 0 < n < p) is n^(p-1).
       - The "candidate root" r is such that r^4 = (u/v)^2 if (u/v) is square
         mod p, or -(u/v)^2 if (u/v) is nonsquare. This follows from Euler's
         criterion, because
           r^4 = (u/v)^((p+3)/2) = (u/v)^((p-1)/2) * (u/v)^2
       - If the provided point is valid, then (u/v) = x^2 and (u/v) must be
         square modulo p.
   */

  /* Check that y is strictly less than p.
     w27 <= MOD = p */
  bn.wsrr  w27, MOD

  /* FG0.C <= w11 < w27 = y < p */
  bn.cmp   w11, w27

  /* x7 <= FG0[0] = FG0.C
     x7 will be 1 if y is canonical, 0 if y >= p */
  csrrs    x7, FG0, x0
  andi     x7, x7, 1

  /* Store the constant 1, which will be used to compute u and v.
     w25 <= 1 */
  bn.addi  w25, w31, 1

  /* Compute u and v. */

  /* w22 <= (w11^2) mod p = y^2 mod p */
  bn.mov   w22, w11
  jal      x1, fe_square
  /* w26 <= (w22 - w25) mod p <= (y^2 - 1) mod p = u */
  bn.subm  w26, w22, w25
  /* w22 <= (w22 * w29) mod p = (y^2 * d) mod p */
  bn.mov   w23, w29
  jal      x1, fe_mul
  /* w25 <= (w22 + w25) mod p = (y^2 * d + 1) mod p = v */
  bn.addm  w25, w22, w25

  /* Compute the candidate root r = (u*(v^3))((u*(v^7))^((p-5)/8)) mod p. */

  /* w27 <= (w26 * w25) mod p = (u * v) mod p */
  bn.mov   w22, w26
  bn.mov   w23, w25
  jal      x1, fe_mul
  bn.mov   w27, w22
  /* w28 <= (w25^2) mod p = (v^2) mod p */
  bn.mov   w22, w25
  jal      x1, fe_square
  bn.mov   w28, w22
  /* w27 <= (w27 * w28) mod p = (u * v^3) mod p */
  bn.mov   w22, w27
  bn.mov   w23, w28
  jal      x1, fe_mul
  bn.mov   w27, w22
  /* w22 <= (w28^2) mod p = (v^4) mod p */
  bn.mov   w22, w28
  jal      x1, fe_square
  /* w22 <= (w22 * w27) mod p = (u * v^7) mod p */
  bn.mov   w23, w27
  jal      x1, fe_mul
  /* w22 <= (w22^((p-5)/8)) mod p = (u * v^7)^((p-5)/8) mod p */
  bn.mov   w16, w22
  jal      x1, fe_pow_2252m3
  /* w22 <= (w22 * w27) mod p = r */
  bn.mov   w23, w27
  jal      x1, fe_mul

  /* Use the candidate root to derive two possible square roots of x^2. From
     RFC 8032, section 5.1.3, step 3 (with the candidate root again shown as r
     instead of x to avoid confusion):

       Again, there are three cases:

       1.  If v r^2 = u (mod p), r is a square root.

       2.  If v r^2 = -u (mod p), set r <-- r * 2^((p-1)/4), which is a
           square root.

       3.  Otherwise, no square root exists for modulo p, and decoding
           fails.
           Note: In this constant-time implementation, case 3 (failure) is
           handled branchlessly at the end by returning a FAILURE status code.

     Again the RFC doesn't really explain the mathematics here. Recall from the
     last step that:
        (u/v) = x^2       if u and v represent a valid y coordinate
        r^4   = (u/v)^2   if (u/v) is square mod p
        r^4   = - (u/v)^2 if (u/v) is nonsquare mod p

     If (u/v) is nonsquare mod p, then it cannot be that (u/v) = x^2, so the
     point cannot be valid. The case-analysis from the RFC refines the
     candidate root so that we reject the nonsquare case, and obtain r such
     that r^2 = x^2.

     The three cases represented in the RFC represent the three possible values
     of r^2 in this situation:
       1. r^2 == (u/v), in which case r^2 = x^2 and we're done.
       2. r^2 == - (u/v), in which case (r * sqrt(-1))^2 = x^2. Since we're
          working modulo p, sqrt(-1) is a real number; 2^((p-1)/4) is indeed a
          valid square root of -1 mod p.
       3. Otherwise, (u/v) is nonsquare and we can reject the point.
  */

  /* Compute (r^2 * v) mod p. */

  /* Save the original r value for later.
        w27 <= w22 = r */
  bn.mov   w27, w22

  /* Compute case 2 root: r_alt = r * sqrt(-1) mod p */
  la       x2, ed25519_sqrt_m1
  li       x3, 23
  bn.lid   x3, 0(x2)           /* w23 <= sqrt(-1) */
  jal      x1, fe_mul          /* w22 <= r * sqrt(-1) */
  bn.mov   w14, w22            /* w14 <= r_alt */

  /* Restore r to w22 to compute (r^2 * v) mod p */
  bn.mov   w22, w27
  jal      x1, fe_square       /* w22 <= r^2 */
  bn.mov   w23, w25            /* w23 <= v */
  jal      x1, fe_mul          /* w22 <= (r^2 * v) mod p */

  /* Pre-calculate -u */
  bn.subm  w28, w31, w26       /* w28 <= (-u) mod p */

  /* Evaluate Case 1: (r^2 * v) mod p == u */
  bn.cmp   w22, w26            /* FG0.Z is 1 if Case 1 is true */
  csrrs    x5, FG0, x0
  andi     x5, x5, 8           /* x5 = 8 if Case 1, else 0 */

  /* Evaluate Case 2: (r^2 * v) mod p == -u */
  bn.cmp   w22, w28            /* FG0.Z is 1 if Case 2 is true */
  csrrs    x6, FG0, x0
  andi     x6, x6, 8           /* x6 = 8 if Case 2, else 0 */

  /* If the math failed, the calculations are bogus, nevertheless
     we will return a FAILURE code. */
  bn.sel   w27, w14, w27, FG0.Z
  bn.subm  w10, w31, w27
  bn.xor   w24, w27, w24
  bn.sel   w10, w10, w27, FG0.L

  /* Check math validity: x2 = 8 if math passed, 0 if math failed */
  or       x2, x5, x6
  srli     x2, x2, 3           /* x2 = 1 if math passed, 0 if failed */

  /* Combine with the canonical check from the very beginning (x7) */
  and      x2, x2, x7          /* x2 = 1 ONLY if both passed */

  li       x20, 0x1d4          /* Base: FAILURE */
  li       x5,  0x565          /* Difference between SUCCESS and FAILURE */

  /* Create a bitmask (0xFFFFFFFF or 0x00000000) */
  sub      x2, x0, x2

  /* Apply the mask to the difference */
  and      x5, x5, x2          /* x5 = 1381 if valid, 0 if invalid */

  /* Add to the base failure code */
  add      x20, x20, x5

  ret

/**
 * Multiply a point by a scalar in extended twisted Edwards coordinates.
 *
 * Returns (X2, Y2, Z2, T2) = a * (X1, Y1, Z1, T1)
 *
 * This implementation uses a constant-time double-and-add operation, which
 * iterates over the bits of the scalar, computes both the double and
 * double-and-add cases for each, then selects one based on the next scalar
 * bit.
 *
 * Note: To speed up verification, where no secret scalars are involved, it
 * would be possible to do this in variable time and skip the double-add when
 * the scalar bit is 0. This would speed up scalar multiplication by
 * approximately 25% (because 50% of the time you skip 50% of the work).
 *
 * Note: To speed up both signing and verification (signing especially), many
 * implementations use a specialized implementation of multiplication by the
 * base point that looks up precomputed values from a table as described in the
 * original Ed25519 paper. However, this raises side-channel concerns because
 * the table lookups would be based on slices of the secret scalar. Additionally, each
 * point is 512 bits (even if stored in affine coordinates) so given limited
 * DMEM space we would only be able to use a maximum of 8 lookup values, even
 * assuming we consume all of DMEM.
 *
 * This routine runs in constant time.
 *
 * Flags: Flags have no meaning beyond the scope of this subroutine.
 *
 * @param[in]   w6: input X1 (X1 < p)
 * @param[in]   w7: input Y1 (Y1 < p)
 * @param[in]   w8: input Z1 (Z1 < p)
 * @param[in]   w9: input T1 (T1 < p)
 * @param[in]  w19: constant, w19 = 19
 * @param[in]  w28: a, 255-bit scalar input (a < 2^255)
 * @param[in]  w29: constant, w29 = (2*d) mod p, d = (-121665/121666) mod p
 * @param[in]  w31: all-zero
 * @param[in]  MOD: p, modulus = 2^255 - 19
 * @param[out] w10: output X2
 * @param[out] w11: output Y2
 * @param[out] w12: output Z2
 * @param[out] w13: output T2
 *
 * clobbered registers: w10 to w18, w20 to w28
 * clobbered flag groups: FG0
 */
ext_scmul:
  /* Initialize the intermediate result P to the origin point.
       [w13:w10] <= (0, 1, 1, 0) */
  bn.mov   w10, w31
  bn.addi  w11, w31, 1
  bn.addi  w12, w31, 1
  bn.mov   w13, w31

  /* Shift the 255-bit scalar value so the MSB is in position 255.
       w28 <= w28 << 1 = a << 1 */
  bn.rshi  w28, w28, w31 >> 255

  /* Loop over the 255 bits of the scalar a.

     Loop intermediate values:
       P (intermediate result, starts at P = origin)

     Loop invariants (at start of loop iteration i):
       w28 = a << (i + 3)
       [w9:w6] = (X1, Y1, Z1, T1)
       [w13:w10] = P = (a[252:255-i]) * (X1, Y1, Z1, T1)
    */
  loopi  255, 20
    /* Compute 2P = (P + P).
         [w13:w10] <= [w13:w10] + [w13:w10] = 2P  */
    jal      x1, ext_double

    /* Copy the value of the original point (X1, Y1, Z1, T1).
         [w17:w14] <= [w9:w6] = (X1,Y1,Z1,T1) */
    bn.mov   w14, w6
    bn.mov   w15, w7
    bn.mov   w16, w8
    bn.mov   w17, w9

    /* Save the value of 2P for later.
         [w9:w6] <= [w13:w10] = 2P */
    bn.mov   w6, w10
    bn.mov   w7, w11
    bn.mov   w8, w12
    bn.mov   w9, w13

    /* Add the original point to 2P.
         [w13:w10] <= [w13:w10] + [w17:w14] = 2P + (X1, Y1, Z1, T1) */
    jal      x1, ext_add

    /* Set the M flag to the current bit of the scalar.
         FG0.M <= w28[255] = (a << (i + 3))[255] = a[252-i] */
    bn.addi  w28, w28, 0

    /* Select either the double or double-add case.
         [w13:w10] <= FG0.M ? [w10:w13] : [w9:w6]
                    = a[252-i] ? 2P + (X1, Y1, Z1, T1) : 2P
                    = a[252:253-(i+1)] * (X1, Y1, Z1, T1) */
    bn.sel   w10, w10, w6, FG0.M
    bn.sel   w11, w11, w7, FG0.M
    bn.sel   w12, w12, w8, FG0.M
    bn.sel   w13, w13, w9, FG0.M

    /* Restore (X1, Y1, Z1, T1) to original registers.
         [w9:w6] <= [w17:w14] = (X1, Y1, Z1, T1) */
    bn.mov   w6, w14
    bn.mov   w7, w15
    bn.mov   w8, w16
    bn.mov   w9, w17

    /* Shift the scalar value to prepare for the next loop iteration.
         w28 <= w28 >> 1 = a << ((i + 1) + 3) */
    bn.rshi  w28, w28, w31 >> 255

  /* End loop. From the loop invariants, we know
       [w13:w10] = P = a * (X1, Y1, Z1, T1) */
  ret

/**
 * Scalar-point multiplication with an arithmetically masked scalar.
 *
 * Returns (X2, Y2, Z2, T2) = (s0 - s1) * (X1, Y1, Z1, T1) = (s0 - s1) * P.
 *
 * This routine calculates both terms s0 * (X1, Y1, Z1, T1) and
 * -s1 * (X1, Y1, Z1, T1) in parallel with the following double-and-add-always
 * algorithm:
 *
 * Q = (0, 1, 1, 0)
 *
 * for i = bitlen(s0) - 1 to 0:
 *   Q = 2 * Q
 *   A = s0[i] ? P : -P
 *   B = Q + A
 *   Q = (s0[i] ^ s1[i]) ? B : Q
 *
 * return Q
 *
 * This routine runs in constant time.
 *
 * Flags: Flags have no meaning beyond the scope of this subroutine.
 *
 * @param[in]   x5: Blinding mode flag (0 for Ed25519, 1 for X25519) passed to sc_blind.
 * @param[in]   w2: s0, first scalar share, s0 < L
 * @param[in]   w4: s1, second scalar share, s1 < L
 * @param[in]   w6: input X1 (X1 < p)
 * @param[in]   w7: input Y1 (Y1 < p)
 * @param[in]   w8: input Z1 (Z1 < p)
 * @param[in]   wQ: input T1 (T1 < p)
 * @param[in]  w19: constant, w19 = 19
 * @param[in]  w29: constant, w29 = (2*d) mod p, d = (-121665/121666) mod p
 * @param[in]  w31: all-zero
 * @param[in]  MOD: p, modulus = 2^255 - 19
 * @param[out] w10: output X2
 * @param[out] w11: output Y2
 * @param[out] w12: output Z2
 * @param[out] w13: output T2
 *
 * Clobbered registers: w2 to w18, w20 to w27
 * Clobbered flag groups: FG0, FG1
 */
ext_scmul_sca:
  /* Initialize the intermediate result Q to the origin point.
       [w13:w10] <= (0, 1, 1, 0) */
  bn.mov   w10, w31
  bn.addi  w11, w31, 1
  bn.addi  w12, w31, 1
  bn.mov   w13, w31

  /*
   * Blind both 253-bit scalar shares and expand them to 382-bit shares. Such
   * large blinding factors are necessary to protect them against powerful SCA
   * attacks.
   */

  /* [w3:w2] <= w2 + k * L = s0 + k * L. */
  bn.mov w20, w2
  jal x1, sc_blind
  bn.mov w2, w16
  bn.mov w3, w17

  /* [w5:w4] <= w4 + k * L = s1 + k' * L. */
  bn.mov w20, w31 /* Clear the secret */
  bn.mov w20, w4
  jal x1, sc_blind
  bn.mov w4, w16
  bn.mov w5, w17

  /* Move the newly expanded 385-bit share s0 to the MSB position.
     Left-shift by 127 bits = rshi by 129. */
  bn.rshi w3, w3, w2 >> 129
  bn.rshi w2, w2, w31 >> 129

  bn.xor w31, w31, w31 /* dummy */

  /* Move the newly expanded 385-bit share s1 to the MSB position. */
  bn.rshi w5, w5, w4 >> 129
  bn.rshi w4, w4, w31 >> 129


  /* Iterate over all scalar bits starting at the MSB. */
  loopi  385, 56    /* SCA_TEST_REPLACE: loopi 3, 56 */
    /* Compute Q = 2 * Q.
         [w13:w10] <= [w13:w10] + [w13:w10] = 2 * Q  */
    jal x1, ext_double

    /* Point re-randomization of 2 * Q */
    jal x1, ext_randomize_point

    /* Save the value 2 * Q for later.
         [w17:w14] <= [w13:w10] = 2 * Q. */
    bn.mov w14, w10
    bn.mov w15, w11
    bn.mov w16, w12
    bn.mov w17, w13

    /*
     * First selection: A = s0[i] ? P : -P.
     *
     * It is important that the destination register of `bn.sel` is different
     * from the source register to avoid leaking the secret flag bit.
     */

    /* Randomize the destination registers. */
    bn.wsrr w10, URND
    bn.wsrr w11, URND
    bn.wsrr w12, URND
    bn.wsrr w13, URND

    /* Negate P.
         [w23:w20] <= (-P.X, P.Y, P.Z, -P.T). */
    bn.subm w20, w31, w6
    bn.mov  w21, w7
    bn.mov  w22, w8
    bn.subm w23, w31, w9

    /* Isolate the bit s0[381] which is s0[i]. */
    bn.addi w3, w3, 0, FG0

    /* Perform the selection A = s0[i] ? P : -P.
         [w13:w10] <= s0[i] ? P : -P. */
    bn.sel w10, w6, w20, FG0.M
    bn.sel w11, w7, w21, FG0.M
    bn.sel w12, w8, w22, FG0.M
    bn.sel w13, w9, w23, FG0.M

    /* Clear the flag. */
    bn.sub w31, w31, w31, FG0

    /* Compute the addition B = Q + A.
         [w13:w10] <= [w13:w10] + [w17:w14] = A + Q. */
    jal x1, ext_add

    /*
     * Second selection: Q = (s0[i] ^ s1[i]) ? B : Q.
     * The XOR (s0[i] ^ s1[i]) can be computed with 3 successive selections
     * such that (s0[i] ^ s1[i]) = (s1[i]) ? (s0[i] ? B : Q) : (s1[i] ? Q : B).
     */

    /* Randomize the destination registers. */
    bn.wsrr w20, URND
    bn.wsrr w21, URND
    bn.wsrr w22, URND
    bn.wsrr w23, URND
    bn.wsrr w24, URND
    bn.wsrr w25, URND
    bn.wsrr w26, URND
    bn.wsrr w27, URND

    /* Isolate the bit s0[381] which is s0[i]. */
    bn.addi w3, w3, 0, FG0

    /* [w23:w20] <= s0[i] ? B : Q. */
    bn.sel w20, w10, w14, FG0.M
    bn.sel w21, w11, w15, FG0.M
    bn.sel w22, w12, w16, FG0.M
    bn.sel w23, w13, w17, FG0.M

    /* [w27:w24] <= s0[i] ? Q : B. */
    bn.sel w24, w14, w10, FG0.M
    bn.sel w25, w15, w11, FG0.M
    bn.sel w26, w16, w12, FG0.M
    bn.sel w27, w17, w13, FG0.M

    /* Clear the flag. */
    bn.sub w31, w31, w31, FG0

    /* Randomize the destination registers. */
    bn.wsrr w10, URND
    bn.wsrr w11, URND
    bn.wsrr w12, URND
    bn.wsrr w13, URND

    /* Isolate the bit s1[381] which is s1[i]. */
    bn.addi w5, w5, 0, FG1

    /* [w13:w10] <= s1[i] ? (s0[i] ? B : Q) : (s0[i] ? Q : B). */
    bn.sel w10, w24, w20, FG1.M
    bn.sel w11, w25, w21, FG1.M
    bn.sel w12, w26, w22, FG1.M
    bn.sel w13, w27, w23, FG1.M

    /* Clear the flag. */
    bn.sub w31, w31, w31, FG1

    /* Point re-randomization of Q */
    jal x1, ext_randomize_point

    /* Shift both scalars one position to the left and pad with randomness. */
    bn.wsrr w20, URND

    bn.rshi w3, w3, w2 >> 255
    bn.rshi w2, w2, w20 >> 255

    bn.xor w31, w31, w31 /* dummy */

    bn.rshi w5, w5, w4 >> 255
    bn.rshi w4, w4, w20 >> 255
    /* End of loop */

  ret

/**
 * Point Re-Randomization
 *
 * Randomizes a point in extended twisted Edwards coordinates by multiplying
 * all its coordinates by a random non-zero scalar modulo p.
 *
 * This routine runs in constant time.
 *
 * @param[in]  MOD: p, modulus = 2^255 - 19
 * @param[in]  w31: all-zero
 * @param[in,out] w10: input X, output X * r mod p
 * @param[in,out] w11: input Y, output Y * r mod p
 * @param[in,out] w12: input Z, output Z * r mod p
 * @param[in,out] w13: input T, output T * r mod p
 *
 * clobbered registers: w10 to w13, w22, w23, w24, plus fe_mul clobbers
 * clobbered flag groups: FG0
 */
ext_randomize_point:
  /* Fetch a fresh 256-bit random scalar r */
  bn.wsrr w24, URND

  /* Reduce r modulo p */
  bn.addm w24, w24, w31

  /* Randomize X: Q.X = Q.X * r mod p */
  bn.mov w22, w10
  bn.mov w23, w24
  jal x1, fe_mul
  bn.mov w10, w22

  /* Randomize Y: Q.Y = Q.Y * r mod p */
  bn.mov w22, w11
  bn.mov w23, w24
  jal x1, fe_mul
  bn.mov w11, w22

  /* Randomize Z: Q.Z = Q.Z * r mod p */
  bn.mov w22, w12
  bn.mov w23, w24
  jal x1, fe_mul
  bn.mov w12, w22

  /* Randomize T: Q.T = Q.T * r mod p */
  bn.mov w22, w13
  bn.mov w23, w24
  jal x1, fe_mul
  bn.mov w13, w22

  ret

/**
 * Add a point to itself in extended twisted Edwards coordinates.
 *
 * Returns (X3, Y3, Z3, T3) = (X1, Y1, Z1, T1) + (X1, Y1, Z1, T1)
 *
 * This is a thin, convenient wrapper around ext_add.
 *
 * Note: at the expense of code size, it is possible to speed up sign and
 * verify by optimizing the point addition formula for the special case of
 * doubling, but we do not currently do so.
 *
 * This routine runs in constant time.
 *
 * Flags: Flags have no meaning beyond the scope of this subroutine.
 *
 * @param[in]  w19: constant, w19 = 19
 * @param[in]  w29: constant, w29 = (2*d) mod p, d = (-121665/121666) mod p
 * @param[in]  w31: all-zero
 * @param[in]  MOD: p, modulus = 2^255 - 19
 * @param[in,out] w10: input X1 (X1 < p), output X3
 * @param[in,out] w11: input Y1 (Y1 < p), output Y3
 * @param[in,out] w12: input Z1 (Z1 < p), output Z3
 * @param[in,out] w13: input T1 (T1 < p), output T3
 *
 * clobbered registers: w10 to w18, w20 to w23, w24 to w27
 * clobbered flag groups: FG0
 */
ext_double:
  /* [w17:w14] <= [w13:w10] = (X1, Y1, Z1, T1) */
  bn.mov  w14, w10
  bn.mov  w15, w11
  bn.mov  w16, w12
  bn.mov  w17, w13

  /* [w13:w10] <= [w13:w10] + [w17:w14] = (X3, Y3, Z3, T3) */
  jal     x1, ext_add
  ret

/**
 * Add two points in extended twisted Edwards coordinates.
 *
 * Returns (X3, Y3, Z3, T3) = (X1, Y1, Z1, T1) + (X2, Y2, Z2, T2)
 *
 * Overwrites the first operand (X1, Y1, Z1, T1) with the result. The second
 * operand is not modified.
 *
 * This implementation closely follows RFC 8032, section 5.1.4:
 *   https://datatracker.ietf.org/doc/html/rfc8032#section-5.1.4
 *
 * A point is represented as 4 integers (X, Y, Z, T) in the field modulo
 * p=2^255-19. As per the RFC, we can compute addition on any two points (X1,
 * Y1, Z1, T1) and (X2, Y2, Z2, T2) with the formula:
 *
 *   A = (Y1-X1)*(Y2-X2)
 *   B = (Y1+X1)*(Y2+X2)
 *   C = T1*2*d*T2
 *   D = Z1*2*Z2
 *   E = B-A
 *   F = D-C
 *   G = D+C
 *   H = B+A
 *   X3 = E*F
 *   Y3 = G*H
 *   T3 = E*H
 *   Z3 = F*G
 *
 * In the formula above, all arithmetic (+, *, -) is modulo p=2^255-19, and the
 * constant d is as described in section 5.1:
 *   https://datatracker.ietf.org/doc/html/rfc8032#section-5.1
 *
 * This routine runs in constant time.
 *
 * Flags: Flags have no meaning beyond the scope of this subroutine.
 *
 * @param[in]  w19: constant, 19
 * @param[in]  MOD: p, modulus = 2^255 - 19
 * @param[in]  w29: constant, (2*d) mod p, d = (-121665/121666) mod p
 * @param[in]  w30: constant, 38
 * @param[in]  w31: all-zero
 * @param[in,out] w10: input X1 (X1 < p), output X3
 * @param[in,out] w11: input Y1 (Y1 < p), output Y3
 * @param[in,out] w12: input Z1 (Z1 < p), output Z3
 * @param[in,out] w13: input T1 (T1 < p), output T3
 * @param[in]     w14: input X2 (X2 < p)
 * @param[in]     w15: input Y2 (Y2 < p)
 * @param[in]     w16: input Z2 (Z2 < p)
 * @param[in]     w17: input T2 (T2 < p)
 *
 * clobbered registers: w10 to w13, w18, w20 to w23, w24 to w27
 * clobbered flag groups: FG0
 */
ext_add:
  /* Compute A = (Y1 - X1) * (Y2 - X2). */

  /* w22 <= Y1 - X1 */
  bn.subm  w22, w11, w10
  /* w23 <= Y2 - X2 */
  bn.subm  w23, w15, w14
  /* w22 <= w22 * w23 = A */
  jal      x1, fe_mul
  /* w24 <= w22 = A */
  bn.mov   w24, w22

  /* Compute B = (Y1 + X1) * (Y2 + X2). */

  /* w22 <= Y1 + X1 */
  bn.addm  w22, w11, w10
  /* w23 <= Y2 + X2 */
  bn.addm  w23, w15, w14
  /* w22 <= w22 * w23 = B */
  jal      x1, fe_mul
  /* w25 <= w22 = B */
  bn.mov   w25, w22

  /* Compute C = T1*2*d*T2. */

  /* w22 <= w13 = T1 */
  bn.mov   w22, w13
  /* w23 <= w29 <= 2*d */
  bn.mov   w23, w29
  /* w22 <= w22 * w23 = T1*2*d */
  jal      x1, fe_mul
  /* w23 <= w17 = T2 */
  bn.mov   w23, w17
  /* w22 <= w22 * w23 = C */
  jal      x1, fe_mul
  /* w26 <= w22 = C */
  bn.mov   w26, w22

  /* Compute D = Z1*2*Z2. */

  /* w22 <= w12 = Z1 */
  bn.mov   w22, w12
  /* w23 <= 2 */
  bn.addi  w23, w31, 2
  /* w22 <= w22 * w23 = Z1*2 */
  jal      x1, fe_mul
  /* w23 <= w16 = Z2 */
  bn.mov   w23, w16
  /* w22 <= w22 * w23 = D */
  jal      x1, fe_mul
  /* w27 <= w22 = D */
  bn.mov   w27, w22

  /* Compute X3 = (B - A) * (D - C). */

  /* w22 <= w25 - w24 = B - A */
  bn.subm  w22, w25, w24
  /* w23 <= w27 - w26 = D - C */
  bn.subm  w23, w27, w26
  /* w22 <= w22 * w23 = X3 */
  jal      x1, fe_mul
  /* w10 <= w22 = X3 */
  bn.mov   w10, w22

  /* Compute Z3 = (D + C) * (D - C). */

  /* w22 <= w27 + w26 = D + C */
  bn.addm  w22, w27, w26
  /* w22 <= w22 * w23 = Z3 */
  jal      x1, fe_mul
  /* w12 <= w22 = Z3 */
  bn.mov   w12, w22

  /* Compute Y3 = (D + C) * (B + A). */

  /* w22 <= w27 + w26 = D + C */
  bn.addm  w22, w27, w26
  /* w23 <= w25 + w24 = B + A */
  bn.addm  w23, w25, w24
  /* w22 <= w22 * w23 = Y3 */
  jal      x1, fe_mul
  /* w11 <= w22 = Y3 */
  bn.mov   w11, w22

  /* Compute T3 = (B - A) * (B + A). */

  /* w22 <= w25 - w24 = B - A */
  bn.subm  w22, w25, w24
  /* w22 <= w22 * w23 = T3 */
  jal      x1, fe_mul
  /* w13 <= w22 = T3 */
  bn.mov   w13, w22

  ret

  ext_equal_var_fail:
  /* Write the FAILURE magic value.
       dmem[ed25519_verify_result] <= x22 = FAILURE */
  la       x4, ed25519_verify_result
  sw       x22, 0(x4)
  ret

/**
 * Raise a coordinate field element (modulo p) to the power of ((p-5) / 8).
 *
 * Returns c = a^(2^252-3) mod p.
 *
 * This calculation is used during point decoding (see RFC 8032, section
 * 5.1.3):
 *
 * Note: Most of this chain is the same as fe_inv. To save code size, it would
 * be possible to have both fe_inv and this routine share some code. For some
 * performance gains, it may well be possible to find a more efficient chain.
 *
 * This routine runs in constant time.
 *
 * Flags: Flags have no meaning beyond the scope of this subroutine.
 *
 * @param[in]  w19: constant, w19 = 19
 * @param[in]  w16: a, first operand, a < p
 * @param[in]  MOD: p, modulus = 2^255 - 19
 * @param[in]  w31: all-zero
 * @param[out] w22: c, result
 *
 * clobbered registers: w14, w15, w17, w18, w20 to w23
 * clobbered flag groups: FG0
 */
fe_pow_2252m3:
  /* w22 <= w16^2 = a^2 */
  bn.mov  w22, w16
  jal     x1, fe_square
  /* w23 <= w22 = a^2 */
  bn.mov  w23, w22

  /* w22 <= w22^4 = a^8 */
  jal     x1, fe_square
  jal     x1, fe_square

  /* w22 <= w22 * w23 = a^10 */
  jal     x1, fe_mul
  /* w15 <= w22 = a^10 */
  bn.mov  w15, w22

  /* w22 <= w22 * w16 = a^11 */
  bn.mov  w23, w16
  jal     x1, fe_mul
  /* w14 <= w22 <= a^11 */
  bn.mov  w14, w22

  /* w22 <= w15^2 = a^20 */
  bn.mov  w22, w15
  jal     x1, fe_square

  /* w22 <= w22 * w14 = a^31 = a^(2^5 - 1) */
  bn.mov  w23, w14
  jal     x1, fe_mul
  /* w23 <= w22 = a^(2^5 - 1) */
  bn.mov  w23, w22

  /* w22 <= w22^(2^5) = a^(2^10-2^5) */
  loopi   5,2
    jal     x1, fe_square
    nop

  /* w22 <= w22 * w23 = a^(2^10-1) */
  jal     x1, fe_mul
  /* w23 <= w22 <= a^(2^10-1) */
  bn.mov  w23, w22
  /* w15 <= w22 <= a^(2^10-1) */
  bn.mov  w15, w22

  /* w22 <= w22^(2^10) = a^(2^20-2^10) */
  loopi   10,2
    jal     x1, fe_square
    nop

  /* w22 <= w22 * w23 = a^(2^20-1) */
  jal     x1, fe_mul
  /* w23 <= w22 <= a^(2^20-1) */
  bn.mov  w23, w22

  /* w22 <= w22^(2^20) = a^(2^40-2^20) */
  loopi   20,2
    jal     x1, fe_square
    nop

  /* w22 <= w22 * w23 = a^(2^40-1) */
  jal     x1, fe_mul

  /* w22 <= w22^(2^10) = a^(2^50-2^10) */
  loopi   10,2
    jal     x1, fe_square
    nop

  /* w22 <= w22 * w15 = a^(2^50-1) */
  bn.mov  w23, w15
  jal     x1, fe_mul
  /* w23 <= w22 <= a^(2^50-1) */
  bn.mov  w23, w22
  /* w15 <= w22 <= a^(2^50-1) */
  bn.mov  w15, w22

  /* w22 <= w22^(2^50) = a^(2^100-2^50) */
  loopi   50,2
    jal     x1, fe_square
    nop

  /* w22 <= w22 * w23 = a^(2^100-1) */
  jal     x1, fe_mul
  /* w23 <= w22 <= a^(2^100-1) */
  bn.mov  w23, w22

  /* w22 <= w22^(2^100) = a^(2^200-2^100) */
  loopi   100,2
    jal     x1, fe_square
    nop

  /* w22 <= w22 * w23 = a^(2^200-1) */
  jal     x1, fe_mul

  /* w22 <= w22^(2^50) = a^(2^250-2^50) */
  loopi   50,2
    jal     x1, fe_square
    nop

  /* w22 <= w22 * w15 = a^(2^250-1) */
  bn.mov  w23, w15
  jal     x1, fe_mul

  /* w22 <= w22^4 = a^(2^252-2^2) */
  jal     x1, fe_square
  jal     x1, fe_square

  /* w22 <= w22 * w16 = a^(2^252 - 2^2 + 1) = a^(2^252 - 3) */
  bn.mov  w23, w16
  jal     x1, fe_mul

  ret

/**
 * Trigger a fault if the FG0.Z flag is 0.
 *
 * If the flag is 0, then this routine will trigger an `ILLEGAL_INSN` error and
 * abort the OTBN program. If the flag is 1, the routine will essentially do
 * nothing.
 *
 * NOTE: Be careful when calling this routine that the FG0.Z flag is not
 * sensitive; since aborting the program will be quicker than completing it,
 * the flag's value is likely clearly visible to an attacker through timing.
 *
 * @param[in]  FG0.Z: boolean indicating fault condition when 0
 *
 * clobbered registers: x2, w31
 * clobbered flag groups: none
 */
trigger_fault_if_fg0_not_z:
  /* Read the FG0.Z flag (position 3).
       x2 <= FG0.Z */
  csrrw     x2, FG0, x0
  andi      x2, x2, 8
  xori      x2, x2, 8
  addi      x2, x2, 31

  /* The `bn.lid` instruction causes an `ILLEGAL_INSN` error if the index of the
     bignum register (stored in x2 in this case) is invalid. Therefore, if FG0.Z
     is 0, this instruction causes an error, but if FG0.Z is 1 it simply loads
     the word at address 0 into w31. */
  bn.lid    x2, 0(x0)

  /* If we get here, the flag must have been 1. Restore w31 to zero and return.
       w31 <= 0 */
  bn.xor    w31, w31, w31

  ret

/**
 * Check that the x25519 public key u is valid for the Montgomery-to-Edwards map.
 *
 * The Montgomery-to-Edwards conversion y = (u-1)/(u+1) has a zero denominator
 * at u = p-1. fe_inv(0) = 0, so the conversion silently produces y = 0,
 * which decodes as a valid Edwards point and bypasses the twist check.
 *
 * @param[in]  w9:  Montgomery u-coordinate (reduced mod p, MSB cleared)
 * @param[in]  w31: all-zero
 * @param[out] x2:  0 if u is acceptable, non-zero if u = p-1
 *
 * clobbered registers: x2, w10
 * clobbered flag groups: FG0
 */
x25519_check_denominator:
  bn.addi  w10, w31, 1
  bn.addm  w10, w9, w10
  bn.cmp   w10, w31
  csrrs    x2, FG0, x0
  andi     x2, x2, 8
  ret

/**
 * Convert Montgomery u-coordinate to Twisted Edwards y-coordinate.
 * Formula: y = (u - 1) * (u + 1)^-1 mod p
 *
 * @param[in]  w9: Montgomery u
 * @param[in]  w31: all-zero
 * @param[out] w11: Twisted Edwards y
 *
 * clobbered registers: w6, w10, w16, w22, w23
 */
x25519_mont_u_to_ed_y:
  bn.addi  w6, w31, 1
  /* w10 = u - 1 */
  bn.subm  w10, w9, w6
  /* w11 = u + 1 */
  bn.addm  w11, w9, w6

  /* Invert (u + 1) */
  bn.mov   w16, w11
  jal      x1, fe_inv

  /* y = (u - 1) * (u + 1)^-1 */
  bn.mov   w23, w10
  jal      x1, fe_mul

  /* Store y in w11 */
  bn.mov   w11, w22
  ret

/**
 * Convert Twisted Edwards extended projective coordinates to a masked Montgomery u-coordinate.
 *
 * Maps the resulting Ed25519 point from extended projective coordinates
 * to its affine Curve25519 (Montgomery) u-coordinate equivalent.
 * To prevent unmasking the shared secret in registers, a random
 * arithmetic mask 'r' is applied during the projective conversion:
 * u_masked = u - r mod p
 * = ((Z + Y) - r * (Z - Y)) / (Z - Y) mod p
 * = (U - r * W) * W^-1 mod p
 *
 * @param[in]  w11: Y coordinate
 * @param[in]  w12: Z coordinate
 * @param[in]  w31: all-zero
 * @param[out] w19: r, the random arithmetic mask applied to the output
 * @param[out] w22: u_masked, the arithmetically masked X25519 result
 * @param[out] x2:  0 if successful, 8 if U = Z + Y = 0 mod p (invalid point)
 *
 * clobbered registers: x2, x3, w16, w19, w22 to w25
 * clobbered flag groups: FG0
 */
x25519_ed_ext_to_mont_u_masked:
  /* Initialize error accumulator in x4 */
  add      x4, x0, x0

  /* W = (Z - Y) mod p */
  bn.subm  w23, w12, w11

  /* U = (Z + Y) mod p  */
  /* Note that this value is still masked by the coord rand. */
  bn.addm  w24, w12, w11

  /* Check if U == 0 mod p */
  bn.cmp   w24, w31
  csrrs    x2, FG0, x0
  andi     x2, x2, 8      /* Extract the Z flag (bit 3) from FG0 */

  /* Accumulate U=0 error locally */
  or       x4, x4, x2

  /* Fetch random mask r and reduce it modulo p. */
  bn.wsrr  w25, URND
  bn.addm  w25, w25, w31

  /* Compute T1 = (r * W) mod p. */
  bn.mov   w22, w25
  jal      x1, fe_mul

  /* U_masked = U - (r * W) mod p */
  bn.subm  w24, w24, w22

  bn.mov   w16, w23

  /* Check if W == 0 mod p */
  bn.cmp   w16, w31
  csrrs    x3, FG0, x0
  andi     x3, x3, 8      /* Extract the Z flag */

  /* Accumulate W=0 error locally */
  or       x4, x4, x3

  /* Compute W^-1 mod p. */
  jal      x1, fe_inv

  /* Compute u_masked = U_masked * W^-1 mod p. */
  bn.mov   w23, w24
  jal      x1, fe_mul

  /* Output mask 'r' in w19. */
  bn.mov   w19, w25

  /* Move the error accumulator into x2 */
  add      x2, x4, x0

  ret

/**
 * Checks if a point in extended twisted Edwards coordinates is on the curve.
 *
 * Computes lhs = -X^2 + Y^2 mod p and rhs = Z^2 + d * T^2 mod p
 * and sets the FG0.Z flag if they are equal.
 *
 * @param[in]  w10: X coordinate
 * @param[in]  w11: Y coordinate
 * @param[in]  w12: Z coordinate
 * @param[in]  w13: T coordinate
 * @param[in]  w31: all-zero
 * @param[in]  MOD: p, modulus = 2^255 - 19
 * @param[out] FG0.Z: 1 if point is on curve, 0 otherwise
 *
 * clobbered registers: x2, x3, w14 to w17, w22, w23
 * clobbered flag groups: FG0
 */
ed25519_isoncurve_ext:
  /* Compute X^2 mod p */
  bn.mov   w22, w10
  jal      x1, fe_square
  bn.mov   w14, w22

  /* Compute Y^2 mod p */
  bn.mov   w22, w11
  jal      x1, fe_square
  bn.mov   w15, w22

  /* Compute lhs = -X^2 + Y^2 mod p */
  bn.subm  w14, w15, w14

  /* Compute Z^2 mod p */
  bn.mov   w22, w12
  jal      x1, fe_square
  bn.mov   w15, w22

  /* Compute T^2 mod p */
  bn.mov   w22, w13
  jal      x1, fe_square
  /* w22 is now T^2 */

  /* Load curve constant d into w16 */
  li       x2, 16
  la       x3, ed25519_d
  bn.lid   x2, 0(x3)

  /* Compute d * T^2 mod p */
  bn.mov   w23, w16
  jal      x1, fe_mul
  /* w22 is now d * T^2 */

  /* Compute rhs = Z^2 + d * T^2 mod p */
  bn.addm  w15, w15, w22

  /* Compare lhs and rhs. Sets FG0.Z to 1 if equal. */
  bn.cmp   w14, w15, FG0

  ret

/**
 * Top-level X25519 function using Twisted Edwards scalar multiplication.
 *
 * This routine saves instruction memory by reusing the Ed25519 point arithmetic.
 * It maps the Montgomery u-coordinate to a Twisted Edwards y-coordinate,
 * performs a masked scalar multiplication, and maps the result back.
 *
 * To prevent side-channel leakage, the return mapping is done inline using
 * projective coordinates. The result is returned arithmetically masked
 * (u_masked = u - r mod p).
 *
 * @param[in]  w2: s0, first share of the scalar
 * @param[in]  w4: s1, second share of the scalar
 * @param[in]  w9: Montgomery u-coordinate (public key or base point 9)
 * @param[out] w19: r, the random arithmetic mask applied to the output
 * @param[out] w22: u_masked, the arithmetically masked X25519 result
 * @param[out] x20: SUCCESS if the public key decoding passed,
 * FAILURE if the public key decoding failed or u=0
 *
 * clobbered registers: x2, x3, x5, x21, x24, w2, w6 to w30
 * clobbered flag groups: FG0
 */
x25519:
  /* Initialize field arithmetic (MOD <= p, w19 <= 19) */
  jal      x1, fe_init
  bn.xor   w31, w31, w31
  bn.addi  w30, w31, 38

  /* Initialize global error accumulator */
  add      x26, x0, x0

  /* Mask MSB of u and reduce modulo p */
  bn.not   w7, w31
  bn.rshi  w7, w31, w7 >> 1
  bn.and   w9, w9, w7
  bn.addm  w9, w9, w31

  /* Reject u = p-1 before the Montgomery-to-Edwards conversion. */
  jal      x1, x25519_check_denominator
  or       x26, x26, x2     /* Accumulate error */

  /* Convert Montgomery u to Edwards y */
  jal      x1, x25519_mont_u_to_ed_y

  /* Load curve constant d into w29 for decoding */
  li       x2, 29
  la       x3, ed25519_d
  bn.lid   x2, 0(x3)

  /* Decode x coordinate and verify the point lies on the Ed25519 curve.
     Points on the quadratic twist of Curve25519 do not map to valid Ed25519
     points, so affine_decode_var will fail for them. */
  jal      x1, affine_decode_var

  /* Check if the point was on the Ed25519 curve (i.e. points on twisted curve). */
  li       x21, 0x739
  sub      x5, x20, x21     /* x5 = 0 if success, != 0 if fail */
  or       x26, x26, x5     /* Accumulate error */

  /* Convert affine (x, y) to extended (X, Y, Z, T) */
  bn.mov   w6, w10
  bn.mov   w7, w11
  jal      x1, affine_to_ext

  /* Double w29 so it equals (2*d) mod p */
  bn.addm  w29, w29, w29

  /* Perform masked scalar multiplication: [w13:w10] = (w2 - w4) * [w9:w6] */
  li       x5, 1  /* X25519 mode: use 8 * rnd * L */
  jal      x1, ext_scmul_sca

  /* Verify the resulting projective point is a valid curve point */
  jal      x1, ed25519_isoncurve_ext

  /* Accumulate curve check error (x2 = 0 on curve, 8 off curve) */
  csrrs    x2, FG0, x0
  andi     x2, x2, 8
  xori     x2, x2, 8
  or       x26, x26, x2

  /* Map Ed25519 extended projective back to masked Curve25519 Montgomery u */
  jal      x1, x25519_ed_ext_to_mont_u_masked
  or       x26, x26, x2     /* Accumulate the returned error from x2 */

  /* Calculate return mask: 0xFFFFFFFF if SUCCESS, 0x00000000 if ERROR */
  sub      x27, x0, x26     /* x27 = -x26 */
  or       x27, x27, x26    /* x27 = -x26 | x26. MSB is 1 if x26 != 0 */
  srai     x27, x27, 31     /* x27 = (x26 != 0) ? 0xFFFFFFFF : 0x00000000 */
  xori     x27, x27, -1     /* x27 = (x26 != 0) ? 0x00000000 : 0xFFFFFFFF */

  /* Load DIFF and FAILURE */
  li       x20, 0x1d4       /* FAILURE */
  li       x28, 0x6ED       /* XOR difference */

  /* Apply the difference ONLY if the mask says success */
  and      x28, x28, x27    /* x28 = DIFF if success, 0 if error */
  xor      x20, x20, x28    /* x20 = SUCCESS if success, FAILURE if error */

  /* Fetch 256 bits of true randomness into a scratch register (w28) */
  bn.wsrr  w28, URND

  /* Map the success mask into a flag. */
  andi     x29, x27, 8
  csrrw    x0, FG0, x29

  /* Shred the output if there was an error. */
  bn.sel   w22, w22, w28, FG0.Z

  ret

.bss

/* Temporary storage for R during sign checks (128 bytes). */
.balign 32
ed25519_temp_R:
  .zero 128

/* Verification result code (32 bits). Output for verify.
   If verification is successful, this will be SUCCESS = 0x739.
   Otherwise, this will be FAILURE = 0x1d4. */
.balign 32
.weak ed25519_verify_result
ed25519_verify_result:
  .zero 4

/* Signature point R (256 bits). Input for verify and output for sign. */
.balign 32
.weak ed25519_sig_R
ed25519_sig_R:
  .zero 32

/* Signature scalar S (253 bits). Input for verify and output for sign. */
.balign 32
.weak ed25519_sig_S
ed25519_sig_S:
  .zero 32

/* Encoded public key A_ (256 bits). Input for verify. */
.balign 32
.weak ed25519_public_key
ed25519_public_key:
  .zero 32

/* Precomputed hash k (512 bits). Input for verify and sign. */
.balign 32
.weak ed25519_hash_k
ed25519_hash_k:
  .zero 64

/* Encoded LHS for verification (256 bits). */
.balign 32
.globl ed25519_verify_lhs
ed25519_verify_lhs:
  .zero 32

/* Encoded RHS for verification (256 bits). */
.balign 32
.globl ed25519_verify_rhs
ed25519_verify_rhs:
  .zero 32

/* Precomputed arithmetic shares of the clamped integer s (256 bits embedded in
   384 bits). See RFC 8032, section 5.1.6, step 1 or the docstring of
   ed25519_sign. Input for sign. */
.balign 32
.weak ed25519_s0
ed25519_s0:
  .zero 64

.balign 32
.weak ed25519_s1
ed25519_s1:
  .zero 64

/* Precomputed arithmetic shares of r (512 bits embedded in 640 bits). See
   RFC 8032, section 5.1.6, step 2 or the docstring of ed25519_sign. Input for
   sign. */
.balign 32
.weak ed25519_r0
ed25519_r0:
  .zero 96

.balign 32
.weak ed25519_r1
ed25519_r1:
  .zero 96

.data

/* Affine x coordinate of base point B (see RFC 8032, section 5.1). */
.balign 32
ed25519_Bx:
  .word 0x8f25d51a
  .word 0xc9562d60
  .word 0x9525a7b2
  .word 0x692cc760
  .word 0xfdd6dc5c
  .word 0xc0a4e231
  .word 0xcd6e53fe
  .word 0x216936d3

/* Affine y coordinate of base point B (see RFC 8032, section 5.1). */
.balign 32
ed25519_By:
  .word 0x66666658
  .word 0x66666666
  .word 0x66666666
  .word 0x66666666
  .word 0x66666666
  .word 0x66666666
  .word 0x66666666
  .word 0x66666666

/* Square root of -1 modulo p=2^255-19.
   Equal to (2^((p-1)/4)) mod p. */
.balign 32
ed25519_sqrt_m1:
  .word 0x4a0ea0b0
  .word 0xc4ee1b27
  .word 0xad2fe478
  .word 0x2f431806
  .word 0x3dfbd7a7
  .word 0x2b4d0099
  .word 0x4fc1df0b
  .word 0x2b832480

/* Constant d where d=(-121665/121666) mod p (from RFC 8032 section 5.1) */
.balign 32
ed25519_d:
  .word 0x135978a3
  .word 0x75eb4dca
  .word 0x4141d8ab
  .word 0x00700a4d
  .word 0x7779e898
  .word 0x8cc74079
  .word 0x2b6ffe73
  .word 0x52036cee

/* Constant a where a=(-1) mod p (from RFC 8032 section 5.1) */
.balign 32
ed25519_a:
  .word 0xffffffec
  .word 0xffffffff
  .word 0xffffffff
  .word 0xffffffff
  .word 0xffffffff
  .word 0xffffffff
  .word 0xffffffff
  .word 0x7fffffff
