-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  64-bit lane helpers, `bv_decide` algebraic proofs for all SHA-384 masked
  gadgets (including `sec_add64` carry-propagation over 32-bit MAI `SECADD`),
  and `DataIntact384` read-only `.data` getters for `hkdf384Prog`.
-/
import OtbnHkdf.OtbnISA
import OtbnHkdf.Lemmas
import OtbnHkdf384.Spec
import OtbnHkdf384.Program

namespace OtbnHkdf384.Lemmas
open OtbnHkdf.ISA
open OtbnHkdf.Lemmas
open OtbnHkdf384.Spec
open OtbnHkdf384.Program

/-- Extract 64-bit lane `k ∈ 0..3` from a 256-bit WDR. -/
@[inline] def getLane64 (v : Word256) (k : Nat) : Word64 :=
  (v >>> (k * 64)).truncate 64

/-- Pack four 64-bit lanes `(l0, l1, l2, l3)` into a 256-bit WDR (`l0` in bits 63..0). -/
@[inline] def packLanes64 (l0 l1 l2 l3 : Word64) : Word256 :=
  (l0.zeroExtend 256) |||
  (l1.zeroExtend 256 <<< 64) |||
  (l2.zeroExtend 256 <<< 128) |||
  (l3.zeroExtend 256 <<< 192)

/-- 4×64-bit modular vector addition (mod 2^64 per 64-bit lane). -/
@[inline] def vecAdd64 (a b : Word256) : Word256 :=
  packLanes64
    (getLane64 a 0 + getLane64 b 0)
    (getLane64 a 1 + getLane64 b 1)
    (getLane64 a 2 + getLane64 b 2)
    (getLane64 a 3 + getLane64 b 3)

/-- 64-bit byte-swap (reverses the 8 bytes of a 64-bit word). -/
@[inline] def bswap64 (x : Word64) : Word64 :=
  ((x &&& 0x00000000000000ff#64) <<< 56) |||
  ((x &&& 0x000000000000ff00#64) <<< 40) |||
  ((x &&& 0x0000000000ff0000#64) <<< 24) |||
  ((x &&& 0x00000000ff000000#64) <<< 8)  |||
  ((x &&& 0x000000ff00000000#64) >>> 8)  |||
  ((x &&& 0x0000ff0000000000#64) >>> 24) |||
  ((x &&& 0x00ff000000000000#64) >>> 40) |||
  ((x &&& 0xff00000000000000#64) >>> 56)

/-- Pack `bswap64` across all four 64-bit lanes of a 256-bit WDR. -/
@[inline] def bswap64Wdr (v : Word256) : Word256 :=
  packLanes64
    (bswap64 (getLane64 v 0))
    (bswap64 (getLane64 v 1))
    (bswap64 (getLane64 v 2))
    (bswap64 (getLane64 v 3))

/-- Pack the `efgh` half of `Sha384State`: `(h, g, f, e)` in lanes `(0, 1, 2, 3)`. -/
@[inline] def packSha384Efgh (st : Sha384State) : Word256 :=
  packLanes64 st.h st.g st.f st.e

/-- Pack the `abcd` half of `Sha384State`: `(d, c, b, a)` in lanes `(0, 1, 2, 3)`. -/
@[inline] def packSha384Abcd (st : Sha384State) : Word256 :=
  packLanes64 st.d st.c st.b st.a

/-- Constants loaded into WDRs by `sha384_masked`. -/
def lane64Mask : Word256 := 0x000000000000000000000000000000000000000000000000ffffffffffffffff#256
def swap32In64MaskVal : Word256 :=
  packLanes64 0x00000000ffffffff#64 0x00000000ffffffff#64 0x00000000ffffffff#64 0x00000000ffffffff#64
def carry64MaskVal : Word256 :=
  packLanes64 0x0000000100000000#64 0x0000000100000000#64 0x0000000100000000#64 0x0000000100000000#64

-- ============================================================================
-- 1. Basic 64-bit lane & WDR algebraic lemmas
-- ============================================================================

theorem getLane64_xor (a b : Word256) (k : Nat) :
    getLane64 (a ^^^ b) k = getLane64 a k ^^^ getLane64 b k := by
  unfold getLane64
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp [BitVec.truncate, BitVec.getElem_setWidth, BitVec.getElem_xor]

theorem getLane64_packLanes64_0 (l0 l1 l2 l3 : Word64) :
    getLane64 (packLanes64 l0 l1 l2 l3) 0 = l0 := by
  unfold getLane64 packLanes64; bv_decide
theorem getLane64_packLanes64_1 (l0 l1 l2 l3 : Word64) :
    getLane64 (packLanes64 l0 l1 l2 l3) 1 = l1 := by
  unfold getLane64 packLanes64; bv_decide
theorem getLane64_packLanes64_2 (l0 l1 l2 l3 : Word64) :
    getLane64 (packLanes64 l0 l1 l2 l3) 2 = l2 := by
  unfold getLane64 packLanes64; bv_decide
theorem getLane64_packLanes64_3 (l0 l1 l2 l3 : Word64) :
    getLane64 (packLanes64 l0 l1 l2 l3) 3 = l3 := by
  unfold getLane64 packLanes64; bv_decide

theorem packLanes64_getLane64 (v : Word256) :
    packLanes64 (getLane64 v 0) (getLane64 v 1) (getLane64 v 2) (getLane64 v 3) = v := by
  unfold getLane64 packLanes64; bv_decide

theorem bswap64Wdr_xor (a b : Word256) :
    bswap64Wdr (a ^^^ b) = bswap64Wdr a ^^^ bswap64Wdr b := by
  unfold bswap64Wdr bswap64 getLane64 packLanes64; bv_decide

theorem lane64Mask_eq :
    bnRshiOp 0#256 (~~~(0#256 : Word256)) 192 = lane64Mask := by
  decide

theorem init_chk384_eq :
    bnRshiOp 0#256 bswap32MaskVal 224 = (lane64Mask &&& (swap32In64MaskVal >>> 216)) := by
  decide

-- ============================================================================
-- 2. `bswap64_w0` exact algebraic equivalence
-- ============================================================================

theorem bswap64_w0_alg (w0 : Word256) :
    let m8 := bswap32MaskVal
    let m9 := swap32In64MaskVal
    let w4 := m8 &&& w0
    let w5 := m8 &&& (w0 >>> 8)
    let w6 := m8 &&& (w0 >>> 16)
    let w7 := m8 &&& (w0 >>> 24)
    let t1 := w5 ||| (w4 <<< 8)
    let t2 := w6 ||| (t1 <<< 8)
    let t3 := w7 ||| (t2 <<< 8)
    let u4 := m9 &&& t3
    let u5 := m9 &&& (t3 >>> 32)
    (u5 ||| (u4 <<< 32)) = bswap64Wdr w0 := by
  dsimp only
  unfold bswap32MaskVal swap32In64MaskVal bswap64Wdr bswap64 getLane64 packLanes64 packLanes32
  bv_decide

-- ============================================================================
-- 3. `sec_add64` algebraic proof: 2-pass 32-bit MAI SECADD + masked carry = vecAdd64!
-- ============================================================================

/-- Core 64-bit carry-extraction identity for a single 64-bit lane:
    adding two 32-bit halves with `carry = Maj(x_lo[31], y_lo[31], ~s_lo[31])`
    added into the upper 32-bit half equals 64-bit addition mod 2^64. -/
theorem add64_via_add32_carry (x y : Word64) :
    let x_lo : Word32 := x.truncate 32
    let x_hi : Word32 := (x >>> 32).truncate 32
    let y_lo : Word32 := y.truncate 32
    let y_hi : Word32 := (y >>> 32).truncate 32
    let s_lo : Word32 := x_lo + y_lo
    let s_hi : Word32 := x_hi + y_hi
    let c31 : Word32 := x_lo ^^^ ((x_lo ^^^ y_lo) &&& (y_lo ^^^ s_lo))
    let carry : Word32 := (c31 >>> 31)
    let r_hi : Word32 := s_hi + carry
    ((s_lo.zeroExtend 64) ||| (r_hi.zeroExtend 64 <<< 32)) = x + y := by
  dsimp only
  bv_decide

private theorem getLane64_vecAdd32_carry (x y : Word256) (k : Fin 4) :
    let s := vecAdd32 x y
    let c := x ^^^ ((x ^^^ y) &&& (y ^^^ s))
    let kk := carry64MaskVal &&& bnRshiOp c c 255
    getLane64 (vecAdd32 s kk) k.val = getLane64 x k.val + getLane64 y k.val := by
  match k with
  | ⟨0, _⟩ =>
    dsimp only
    have h := add64_via_add32_carry (getLane64 x 0) (getLane64 y 0)
    have hl : getLane64 (vecAdd32 (vecAdd32 x y)
        (carry64MaskVal &&& bnRshiOp (x ^^^ (x ^^^ y) &&& (y ^^^ vecAdd32 x y))
                                     (x ^^^ (x ^^^ y) &&& (y ^^^ vecAdd32 x y)) 255)) 0 =
        ((((getLane64 x 0).truncate 32 + (getLane64 y 0).truncate 32).zeroExtend 64) |||
         ((((getLane64 x 0 >>> 32).truncate 32 + (getLane64 y 0 >>> 32).truncate 32) +
           ((((getLane64 x 0).truncate 32 ^^^
              (((getLane64 x 0).truncate 32 ^^^ (getLane64 y 0).truncate 32) &&&
               ((getLane64 y 0).truncate 32 ^^^ ((getLane64 x 0).truncate 32 + (getLane64 y 0).truncate 32)))) >>> 31))).zeroExtend 64 <<< 32)) := by
      unfold vecAdd32 carry64MaskVal bnRshiOp getLane64 getLane32 packLanes64 packLanes32
      bv_decide
    rw [hl]; exact h
  | ⟨1, _⟩ =>
    dsimp only
    have h := add64_via_add32_carry (getLane64 x 1) (getLane64 y 1)
    have hl : getLane64 (vecAdd32 (vecAdd32 x y)
        (carry64MaskVal &&& bnRshiOp (x ^^^ (x ^^^ y) &&& (y ^^^ vecAdd32 x y))
                                     (x ^^^ (x ^^^ y) &&& (y ^^^ vecAdd32 x y)) 255)) 1 =
        ((((getLane64 x 1).truncate 32 + (getLane64 y 1).truncate 32).zeroExtend 64) |||
         ((((getLane64 x 1 >>> 32).truncate 32 + (getLane64 y 1 >>> 32).truncate 32) +
           ((((getLane64 x 1).truncate 32 ^^^
              (((getLane64 x 1).truncate 32 ^^^ (getLane64 y 1).truncate 32) &&&
               ((getLane64 y 1).truncate 32 ^^^ ((getLane64 x 1).truncate 32 + (getLane64 y 1).truncate 32)))) >>> 31))).zeroExtend 64 <<< 32)) := by
      unfold vecAdd32 carry64MaskVal bnRshiOp getLane64 getLane32 packLanes64 packLanes32
      bv_decide
    rw [hl]; exact h
  | ⟨2, _⟩ =>
    dsimp only
    have h := add64_via_add32_carry (getLane64 x 2) (getLane64 y 2)
    have hl : getLane64 (vecAdd32 (vecAdd32 x y)
        (carry64MaskVal &&& bnRshiOp (x ^^^ (x ^^^ y) &&& (y ^^^ vecAdd32 x y))
                                     (x ^^^ (x ^^^ y) &&& (y ^^^ vecAdd32 x y)) 255)) 2 =
        ((((getLane64 x 2).truncate 32 + (getLane64 y 2).truncate 32).zeroExtend 64) |||
         ((((getLane64 x 2 >>> 32).truncate 32 + (getLane64 y 2 >>> 32).truncate 32) +
           ((((getLane64 x 2).truncate 32 ^^^
              (((getLane64 x 2).truncate 32 ^^^ (getLane64 y 2).truncate 32) &&&
               ((getLane64 y 2).truncate 32 ^^^ ((getLane64 x 2).truncate 32 + (getLane64 y 2).truncate 32)))) >>> 31))).zeroExtend 64 <<< 32)) := by
      unfold vecAdd32 carry64MaskVal bnRshiOp getLane64 getLane32 packLanes64 packLanes32
      bv_decide
    rw [hl]; exact h
  | ⟨3, _⟩ =>
    dsimp only
    have h := add64_via_add32_carry (getLane64 x 3) (getLane64 y 3)
    have hl : getLane64 (vecAdd32 (vecAdd32 x y)
        (carry64MaskVal &&& bnRshiOp (x ^^^ (x ^^^ y) &&& (y ^^^ vecAdd32 x y))
                                     (x ^^^ (x ^^^ y) &&& (y ^^^ vecAdd32 x y)) 255)) 3 =
        ((((getLane64 x 3).truncate 32 + (getLane64 y 3).truncate 32).zeroExtend 64) |||
         ((((getLane64 x 3 >>> 32).truncate 32 + (getLane64 y 3 >>> 32).truncate 32) +
           ((((getLane64 x 3).truncate 32 ^^^
              (((getLane64 x 3).truncate 32 ^^^ (getLane64 y 3).truncate 32) &&&
               ((getLane64 y 3).truncate 32 ^^^ ((getLane64 x 3).truncate 32 + (getLane64 y 3).truncate 32)))) >>> 31))).zeroExtend 64 <<< 32)) := by
      unfold vecAdd32 carry64MaskVal bnRshiOp getLane64 getLane32 packLanes64 packLanes32
      bv_decide
    rw [hl]; exact h

/-- Exact 256-bit algebraic identity of `sec_add64` across all 4×64-bit lanes
    and arbitrary shares / URND masks / MAI masks! -/
theorem sec_add64_alg (x0 x1 y0 y1 r1 r2 r6 r7 r4 : Word256) :
    let s1_0 := vecAdd32 (x0 ^^^ x1) (y0 ^^^ y1) ^^^ r1
    let s1_1 := r1
    let w10 := s1_0 ^^^ r6
    let w11 := s1_1 ^^^ r6
    let w4 := x0 ^^^ y0
    let w5 := x1 ^^^ y1
    let w6 := y0 ^^^ w10
    let w2 := y1 ^^^ w11
    let c0 := (((x0 ^^^ r7) ^^^ (w4 &&& w6)) ^^^ (w4 &&& w2))
    let c1 := (((x1 ^^^ r7) ^^^ (w5 &&& w2)) ^^^ (w5 &&& w6))
    let k0 := carry64MaskVal &&& bnRshiOp c0 c0 255
    let k1 := carry64MaskVal &&& bnRshiOp c1 c1 255
    let s2_0 := vecAdd32 (w10 ^^^ w11) (k0 ^^^ k1) ^^^ r2
    let s2_1 := r2
    let out0 := s2_0 ^^^ r4
    let out1 := s2_1 ^^^ r4
    out0 ^^^ out1 = vecAdd64 (x0 ^^^ x1) (y0 ^^^ y1) := by
  have hcarry : ∀ x y : Word256,
      let s := vecAdd32 x y
      let c := x ^^^ ((x ^^^ y) &&& (y ^^^ s))
      let k := carry64MaskVal &&& bnRshiOp c c 255
      vecAdd32 s k = vecAdd64 x y := by
    intro x y
    dsimp only
    rw [← packLanes64_getLane64 (vecAdd32 (vecAdd32 x y)
      (carry64MaskVal &&& bnRshiOp (x ^^^ (x ^^^ y) &&& (y ^^^ vecAdd32 x y))
                                   (x ^^^ (x ^^^ y) &&& (y ^^^ vecAdd32 x y)) 255))]
    unfold vecAdd64
    rw [getLane64_vecAdd32_carry x y ⟨0, by decide⟩,
        getLane64_vecAdd32_carry x y ⟨1, by decide⟩,
        getLane64_vecAdd32_carry x y ⟨2, by decide⟩,
        getLane64_vecAdd32_carry x y ⟨3, by decide⟩]
  have hmask :
      let s1_0 := vecAdd32 (x0 ^^^ x1) (y0 ^^^ y1) ^^^ r1
      let s1_1 := r1
      let w10 := s1_0 ^^^ r6
      let w11 := s1_1 ^^^ r6
      let w4 := x0 ^^^ y0
      let w5 := x1 ^^^ y1
      let w6 := y0 ^^^ w10
      let w2 := y1 ^^^ w11
      let c0 := (((x0 ^^^ r7) ^^^ (w4 &&& w6)) ^^^ (w4 &&& w2))
      let c1 := (((x1 ^^^ r7) ^^^ (w5 &&& w2)) ^^^ (w5 &&& w6))
      let k0 := carry64MaskVal &&& bnRshiOp c0 c0 255
      let k1 := carry64MaskVal &&& bnRshiOp c1 c1 255
      w10 ^^^ w11 = vecAdd32 (x0 ^^^ x1) (y0 ^^^ y1) ∧
      k0 ^^^ k1 = carry64MaskVal &&& bnRshiOp
        ((x0 ^^^ x1) ^^^ (((x0 ^^^ x1) ^^^ (y0 ^^^ y1)) &&& ((y0 ^^^ y1) ^^^ vecAdd32 (x0 ^^^ x1) (y0 ^^^ y1))))
        ((x0 ^^^ x1) ^^^ (((x0 ^^^ x1) ^^^ (y0 ^^^ y1)) &&& ((y0 ^^^ y1) ^^^ vecAdd32 (x0 ^^^ x1) (y0 ^^^ y1)))) 255 := by
    dsimp only
    generalize vecAdd32 (x0 ^^^ x1) (y0 ^^^ y1) = s
    unfold carry64MaskVal bnRshiOp packLanes64
    constructor <;> bv_decide
  dsimp only
  rw [hmask.1, hmask.2]
  have hx : ∀ a b c : Word256, (a ^^^ b ^^^ c) ^^^ (b ^^^ c) = a := by intro a b c; bv_decide
  rw [hx]
  exact hcarry (x0 ^^^ x1) (y0 ^^^ y1)

-- ============================================================================
-- 4. SHA-384 Boolean gadgets, Σ/σ rotations, 3-pass round, and state serialization
-- ============================================================================

theorem sha384_ch_alg (efgh0 efgh1 r : Word256) :
    let e0_ := lane64Mask &&& (efgh0 >>> 192)
    let e1_ := lane64Mask &&& (efgh1 >>> 192)
    let f0 := lane64Mask &&& (efgh0 >>> 128)
    let g0 := lane64Mask &&& (efgh0 >>> 64)
    let f1 := lane64Mask &&& (efgh1 >>> 128)
    let g1 := lane64Mask &&& (efgh1 >>> 64)
    let z0 := ((e0_ &&& (f0 ^^^ g0)) ^^^ r) ^^^ (e0_ &&& (f1 ^^^ g1))
    let z1 := ((e1_ &&& (f1 ^^^ g1)) ^^^ r) ^^^ (e1_ &&& (f0 ^^^ g0))
    let out0 := (z0 &&& lane64Mask) ^^^ g0
    let out1 := (z1 &&& lane64Mask) ^^^ g1
    out0 ^^^ out1 = (sha512Ch (getLane64 (efgh0 ^^^ efgh1) 3)
                              (getLane64 (efgh0 ^^^ efgh1) 2)
                              (getLane64 (efgh0 ^^^ efgh1) 1)).zeroExtend 256 := by
  dsimp only
  unfold lane64Mask sha512Ch getLane64
  bv_decide

theorem sha384_maj_alg (abcd0 abcd1 r : Word256) :
    let a0 := lane64Mask &&& (abcd0 >>> 192)
    let a1 := lane64Mask &&& (abcd1 >>> 192)
    let b0 := lane64Mask &&& (abcd0 >>> 128)
    let c0 := lane64Mask &&& (abcd0 >>> 64)
    let b1 := lane64Mask &&& (abcd1 >>> 128)
    let c1 := lane64Mask &&& (abcd1 >>> 64)
    let x0 := a0 ^^^ b0
    let y0 := a0 ^^^ c0
    let x1 := a1 ^^^ b1
    let y1 := a1 ^^^ c1
    let z0 := ((x0 &&& y0) ^^^ r) ^^^ (x0 &&& y1)
    let z1 := ((x1 &&& y1) ^^^ r) ^^^ (x1 &&& y0)
    let out0 := (z0 &&& lane64Mask) ^^^ a0
    let out1 := (z1 &&& lane64Mask) ^^^ a1
    out0 ^^^ out1 = (sha512Maj (getLane64 (abcd0 ^^^ abcd1) 3)
                               (getLane64 (abcd0 ^^^ abcd1) 2)
                               (getLane64 (abcd0 ^^^ abcd1) 1)).zeroExtend 256 := by
  dsimp only
  unfold lane64Mask sha512Maj getLane64
  bv_decide

theorem sha384_bigSigma1_alg (efgh : Word256) :
    let e := lane64Mask &&& (efgh >>> 192)
    let r14 := bnRshiOp e efgh 14
    let r18 := bnRshiOp e efgh 18
    let r41 := bnRshiOp e efgh 41
    let s1 := (r41 ^^^ r14) ^^^ r18
    getLane64 s1 3 = sha512BigSigma1 (getLane64 efgh 3) := by
  dsimp only
  unfold lane64Mask bnRshiOp getLane64 sha512BigSigma1 rotr64
  bv_decide

theorem sha384_bigSigma0_alg (abcd : Word256) :
    let a := lane64Mask &&& (abcd >>> 192)
    let r28 := bnRshiOp a abcd 28
    let r34 := bnRshiOp a abcd 34
    let r39 := bnRshiOp a abcd 39
    let s0 := (r39 ^^^ r28) ^^^ r34
    getLane64 s0 3 = sha512BigSigma0 (getLane64 abcd 3) := by
  dsimp only
  unfold lane64Mask bnRshiOp getLane64 sha512BigSigma0 rotr64
  bv_decide

theorem sha384_smallSigma1_alg (w24 : Word256) :
    let x := lane64Mask &&& (w24 >>> 128)
    let xhi := bnRshiOp x 0#256 64
    let r19 := bnRshiOp x xhi 19
    let r61 := bnRshiOp x xhi 61
    let sh6 := bnRshiOp 0#256 x 6
    let out := (sh6 ^^^ (r19 >>> 192)) ^^^ (r61 >>> 192)
    out = (sha512SmallSigma1 (getLane64 w24 2)).zeroExtend 256 := by
  dsimp only
  unfold lane64Mask bnRshiOp getLane64 sha512SmallSigma1 rotr64
  bv_decide

theorem sha384_smallSigma0_alg (w21 : Word256) :
    let x := lane64Mask &&& (w21 >>> 64)
    let xhi := bnRshiOp x 0#256 64
    let r1 := bnRshiOp x xhi 1
    let r8 := bnRshiOp x xhi 8
    let sh7 := bnRshiOp 0#256 x 7
    let out := (sh7 ^^^ (r1 >>> 192)) ^^^ (r8 >>> 192)
    out = (sha512SmallSigma0 (getLane64 w21 1)).zeroExtend 256 := by
  dsimp only
  unfold lane64Mask bnRshiOp getLane64 sha512SmallSigma0 rotr64
  bv_decide

theorem sha384_expand_w_alg (w21 w23 w24 : Word256) :
    let wt   := getLane64 w21 0
    let wt1  := getLane64 w21 1
    let wt9  := getLane64 w23 1
    let wt14 := getLane64 w24 2
    let s1 := (sha512SmallSigma1 wt14).zeroExtend 256
    let s0 := (sha512SmallSigma0 wt1).zeroExtend 256
    let a := (lane64Mask &&& w21) ||| (s0 <<< 64)
    let b := s1 ||| ((lane64Mask &&& (w23 >>> 64)) <<< 64)
    let p1 := vecAdd64 a b
    let p2 := vecAdd64 p1 (bnRshiOp 0#256 p1 64)
    (p2 &&& lane64Mask) = (sha512SmallSigma1 wt14 + wt9 + sha512SmallSigma0 wt1 + wt).zeroExtend 256 := by
  dsimp only
  generalize sha512SmallSigma1 (getLane64 w24 2) = s1v
  generalize sha512SmallSigma0 (getLane64 w21 1) = s0v
  unfold vecAdd64 lane64Mask bnRshiOp getLane64 packLanes64
  bv_decide

theorem sha384_3pass_eq_round (a b c d e f g h kt wt : Word64) :
    let s1 := sha512BigSigma1 e
    let s0 := sha512BigSigma0 a
    let ch := sha512Ch e f g
    let mj := sha512Maj a b c
    let p1a := packLanes64 h wt d mj
    let p1b := packLanes64 s1 ch kt s0
    let p1 := vecAdd64 p1a p1b
    let p2b := packLanes64 (getLane64 p1 1) (getLane64 p1 0) 0#64 kt
    let p2 := vecAdd64 p1 p2b
    let p3a := packLanes64 (getLane64 p2 0) (getLane64 p2 0) (getLane64 p2 1) (getLane64 p2 1)
    let p3b := packLanes64 (getLane64 p2 2) (getLane64 p2 3) (getLane64 p2 2) (getLane64 p2 3)
    let p3 := vecAdd64 p3a p3b
    let st' := sha384Round { a, b, c, d, e, f, g, h } kt wt
    p3 = packLanes64 st'.e st'.a st'.e st'.a := by
  dsimp only [sha384Round]
  generalize sha512BigSigma1 e = s1
  generalize sha512BigSigma0 a = s0
  generalize sha512Ch e f g = ch
  generalize sha512Maj a b c = mj
  unfold vecAdd64 getLane64 packLanes64
  bv_decide

theorem sha384_chk_dup_alg (w8 w9 w0 w1 : Word256)
    (heq : w8 = w9)
    (hdup : getLane64 (w0 ^^^ w1) 0 = getLane64 (w0 ^^^ w1) 2 ∧
            getLane64 (w0 ^^^ w1) 1 = getLane64 (w0 ^^^ w1) 3) :
    let w8' := bnRshiOp w8 w8 7 ^^^ ((w0 ^^^ (w0 >>> 128)) <<< 128)
    let w9' := bnRshiOp w9 w9 7 ^^^ ((w1 ^^^ (w1 >>> 128)) <<< 128)
    w8' = w9' := by
  rcases hdup with ⟨h02, h13⟩
  dsimp only
  unfold bnRshiOp getLane64 at *
  bv_decide

theorem vecAdd64_packSha384 (s1 s2 : Sha384State) :
    vecAdd64 (packSha384Efgh s1) (packSha384Efgh s2) =
      packSha384Efgh { a := s1.a + s2.a, b := s1.b + s2.b, c := s1.c + s2.c, d := s1.d + s2.d,
                       e := s1.e + s2.e, f := s1.f + s2.f, g := s1.g + s2.g, h := s1.h + s2.h } ∧
    vecAdd64 (packSha384Abcd s1) (packSha384Abcd s2) =
      packSha384Abcd { a := s1.a + s2.a, b := s1.b + s2.b, c := s1.c + s2.c, d := s1.d + s2.d,
                       e := s1.e + s2.e, f := s1.f + s2.f, g := s1.g + s2.g, h := s1.h + s2.h } := by
  cases s1; cases s2
  unfold vecAdd64 packSha384Efgh packSha384Abcd getLane64 packLanes64
  constructor <;> bv_decide

theorem reverse_and_bswap64_alg (w0 w24 : Word256) :
    let step (p : Word256 × Word256) :=
      let w0' := bnRshiOp p.1 p.1 192
      (w0', bnRshiOp w0' p.2 64)
    let final := step (step (step (step (w0, w24))))
    bswap64Wdr final.2 =
      packLanes64 (bswap64 (getLane64 w0 3)) (bswap64 (getLane64 w0 2))
                  (bswap64 (getLane64 w0 1)) (bswap64 (getLane64 w0 0)) := by
  dsimp only
  unfold bnRshiOp bswap64Wdr bswap64 getLane64 packLanes64
  bv_decide

theorem mask_ef_zero_hi_alg (e0 e1 r : Word256) :
    let out0 := bnRshiOp r (bnRshiOp e0 0#256 128) 128
    let out1 := bnRshiOp r (bnRshiOp e1 0#256 128) 128
    out0 ^^^ out1 =
      packLanes64 (getLane64 (e0 ^^^ e1) 0) (getLane64 (e0 ^^^ e1) 1) 0#64 0#64 := by
  dsimp only
  unfold bnRshiOp getLane64 packLanes64
  bv_decide

-- ============================================================================
-- 5. `DataIntact384` and verified `.data` getters for `hkdf384Prog`
-- ============================================================================

/-- Read-only `.data` region (`words 0..231`) of `hkdf384Prog` is intact in DMEM. -/
def DataIntact384 (dm : Dmem) : Prop :=
  ∀ i, i < 232 → roDataWord i = some (dm i)

theorem dataIntact384_loadInitData (base : Dmem) : DataIntact384 (loadInitData base) := by
  intro i hi
  unfold loadInitData
  have hsome : (roDataWord i).isSome = true := by
    have h0 : ∀ k : Fin 64, (roDataWord k.val).isSome = true := by decide
    have h1 : ∀ k : Fin 64, (roDataWord (64 + k.val)).isSome = true := by decide
    have h2 : ∀ k : Fin 64, (roDataWord (128 + k.val)).isSome = true := by decide
    have h3 : ∀ k : Fin 40, (roDataWord (192 + k.val)).isSome = true := by decide
    by_cases c0 : i < 64
    · exact h0 ⟨i, c0⟩
    · by_cases c1 : i < 128
      · have := h1 ⟨i - 64, by omega⟩; rwa [show 64 + (i - 64) = i by omega] at this
      · by_cases c2 : i < 192
        · have := h2 ⟨i - 128, by omega⟩; rwa [show 128 + (i - 128) = i by omega] at this
        · have := h3 ⟨i - 192, by omega⟩; rwa [show 192 + (i - 192) = i by omega] at this
  cases h : roDataWord i with
  | none => simp [h] at hsome
  | some v => simp

theorem dataIntact384_word (dm : Dmem) (h : DataIntact384 dm) (i : Nat) (v : Word32)
    (hi : i < 232) (hv : roDataWord i = some v) : dm i = v := by
  have h1 := h i hi
  rw [hv] at h1
  exact Option.some.inj h1.symm

theorem dataIntact384_writeWord {dm : Dmem} (h : DataIntact384 dm) (w : Nat) (v : Word32)
    (hge : 232 ≤ w) : DataIntact384 (dmemWriteWord dm w v) := by
  intro i hi
  rw [dmemWriteWord_ne dm w i v (by omega)]
  exact h i hi

private theorem dataIntact384_wdr_eq (dm : Dmem) (h : DataIntact384 dm) (base : Nat) (v : Word256)
    (hbase : base + 8 ≤ 232)
    (h0 : roDataWord base = some (getLane32 v 0))
    (h1 : roDataWord (base + 1) = some (getLane32 v 1))
    (h2 : roDataWord (base + 2) = some (getLane32 v 2))
    (h3 : roDataWord (base + 3) = some (getLane32 v 3))
    (h4 : roDataWord (base + 4) = some (getLane32 v 4))
    (h5 : roDataWord (base + 5) = some (getLane32 v 5))
    (h6 : roDataWord (base + 6) = some (getLane32 v 6))
    (h7 : roDataWord (base + 7) = some (getLane32 v 7)) :
    dmemReadWdr dm base = v := by
  unfold dmemReadWdr
  rw [dataIntact384_word dm h base _ (by omega) h0,
      dataIntact384_word dm h (base + 1) _ (by omega) h1,
      dataIntact384_word dm h (base + 2) _ (by omega) h2,
      dataIntact384_word dm h (base + 3) _ (by omega) h3,
      dataIntact384_word dm h (base + 4) _ (by omega) h4,
      dataIntact384_word dm h (base + 5) _ (by omega) h5,
      dataIntact384_word dm h (base + 6) _ (by omega) h6,
      dataIntact384_word dm h (base + 7) _ (by omega) h7]
  exact packLanes32_getLane32 v

theorem dataIntact384_sha384_iv_efgh {dm : Dmem} (h : DataIntact384 dm) :
    dmemReadWdr dm word_sha384_iv = packSha384Efgh initSha384State :=
  dataIntact384_wdr_eq dm h word_sha384_iv _ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem dataIntact384_sha384_iv_abcd {dm : Dmem} (h : DataIntact384 dm) :
    dmemReadWdr dm (word_sha384_iv + 8) = packSha384Abcd initSha384State :=
  dataIntact384_wdr_eq dm h (word_sha384_iv + 8) _ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem dataIntact384_ipad_const {dm : Dmem} (h : DataIntact384 dm) :
    dmemReadWdr dm word_ipad_const =
      packLanes32 0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32
                  0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32 :=
  dataIntact384_wdr_eq dm h word_ipad_const _ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem dataIntact384_opad_const {dm : Dmem} (h : DataIntact384 dm) :
    dmemReadWdr dm word_opad_const =
      packLanes32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32
                  0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 :=
  dataIntact384_wdr_eq dm h word_opad_const _ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem dataIntact384_outer_pad_wdr2 {dm : Dmem} (h : DataIntact384 dm) :
    dmemReadWdr dm word_hmac384_outer_pad_wdr2 = 0#256 :=
  dataIntact384_wdr_eq dm h word_hmac384_outer_pad_wdr2 _ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem dataIntact384_outer_pad_wdr3 {dm : Dmem} (h : DataIntact384 dm) :
    dmemReadWdr dm word_hmac384_outer_pad_wdr3 =
      packLanes32 0x00000000#32 0x00000000#32 0x00000000#32 0x00000000#32
                  0x00000000#32 0x00000000#32 0x00000000#32 0x80050000#32 :=
  dataIntact384_wdr_eq dm h word_hmac384_outer_pad_wdr3 _ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem dataIntact384_bswap32_mask {dm : Dmem} (h : DataIntact384 dm) :
    dmemReadWdr dm word_bswap32_mask = bswap32MaskVal :=
  dataIntact384_wdr_eq dm h word_bswap32_mask _ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem dataIntact384_swap32_in_64_mask {dm : Dmem} (h : DataIntact384 dm) :
    dmemReadWdr dm word_swap32_in_64_mask = swap32In64MaskVal :=
  dataIntact384_wdr_eq dm h word_swap32_in_64_mask _ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem dataIntact384_carry64_mask {dm : Dmem} (h : DataIntact384 dm) :
    dmemReadWdr dm word_carry64_mask = carry64MaskVal :=
  dataIntact384_wdr_eq dm h word_carry64_mask _ (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every 256-bit WDR of `sha512_K` (20 WDRs = 80 round constants) matches `sha512K`. -/
theorem dataIntact384_sha512_K {dm : Dmem} (h : DataIntact384 dm) (m : Nat) (hm : m < 20) :
    dmemReadWdr dm (word_sha512_K + 8 * m) =
      packLanes64 (sha512K.getD (4 * m) 0#64) (sha512K.getD (4 * m + 1) 0#64)
                  (sha512K.getD (4 * m + 2) 0#64) (sha512K.getD (4 * m + 3) 0#64) := by
  have hall : ∀ k : Fin 20, ∀ j : Fin 8,
      roDataWord (word_sha512_K + 8 * k.val + j.val) =
      some (getLane32 (packLanes64 (sha512K.getD (4 * k.val) 0#64) (sha512K.getD (4 * k.val + 1) 0#64)
                                   (sha512K.getD (4 * k.val + 2) 0#64) (sha512K.getD (4 * k.val + 3) 0#64)) j.val) := by
    decide
  exact dataIntact384_wdr_eq dm h (word_sha512_K + 8 * m) _ (by unfold word_sha512_K; omega)
    (hall ⟨m, hm⟩ ⟨0, by decide⟩) (hall ⟨m, hm⟩ ⟨1, by decide⟩)
    (hall ⟨m, hm⟩ ⟨2, by decide⟩) (hall ⟨m, hm⟩ ⟨3, by decide⟩)
    (hall ⟨m, hm⟩ ⟨4, by decide⟩) (hall ⟨m, hm⟩ ⟨5, by decide⟩)
    (hall ⟨m, hm⟩ ⟨6, by decide⟩) (hall ⟨m, hm⟩ ⟨7, by decide⟩)

end OtbnHkdf384.Lemmas
