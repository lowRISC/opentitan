-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  Core BitVec 256 / 8x32-lane algebra and SHA-256 gadget equivalence theorems (proved via bv_decide).
-/
import Std.Tactic.BVDecide
import OtbnHkdf.Spec
import OtbnHkdf.OtbnISA
import OtbnHkdf.Program

namespace OtbnHkdf.Lemmas
open OtbnHkdf.ISA
open OtbnHkdf.Spec hiding Word32

-- ============================================================================
-- 1. Register / DMEM simplification lemmas
-- ============================================================================

@[simp] theorem setW_self (w : RegIdx → Word256) (r : RegIdx) (v : Word256) :
    setW w r v r = v := by simp [setW]

@[simp] theorem setW_ne (w : RegIdx → Word256) (r1 r2 : RegIdx) (v : Word256) (h : r2 ≠ r1) :
    setW w r1 v r2 = w r2 := by simp [setW, h]

@[simp] theorem setX_ne_zero_self (g : RegIdx → Word32) (r : RegIdx) (v : Word32) (h : r.val ≠ 0) :
    setX g r v r = v := by simp [setX, h]

@[simp] theorem setX_ne (g : RegIdx → Word32) (r1 r2 : RegIdx) (v : Word32) (h : r2 ≠ r1) :
    setX g r1 v r2 = g r2 := by
  unfold setX
  split <;> simp [h]

@[simp] theorem dmemWriteWord_ne (dm : Dmem) (i j : Nat) (v : Word32) (h : j ≠ i) :
    dmemWriteWord dm i v j = dm j := by simp [dmemWriteWord, h]

theorem dmemWriteWdr_in_range (dm : Dmem) (base i : Nat) (v : Word256)
    (h1 : base ≤ i) (h2 : i < base + 8) :
    dmemWriteWdr dm base v i = getLane32 v (i - base) := by
  simp [dmemWriteWdr, h1, h2]

theorem dmemWriteWdr_out_range (dm : Dmem) (base i : Nat) (v : Word256)
    (h : i < base ∨ base + 8 ≤ i) :
    dmemWriteWdr dm base v i = dm i := by
  unfold dmemWriteWdr
  split
  · omega
  · rfl

-- ============================================================================
-- 2. 8x32-bit Lane Packing & Extensionality
-- ============================================================================

@[simp] theorem getLane32_packLanes32_0 (w0 w1 w2 w3 w4 w5 w6 w7 : Word32) :
    getLane32 (packLanes32 w0 w1 w2 w3 w4 w5 w6 w7) 0 = w0 := by
  unfold getLane32 packLanes32; bv_decide

@[simp] theorem getLane32_packLanes32_1 (w0 w1 w2 w3 w4 w5 w6 w7 : Word32) :
    getLane32 (packLanes32 w0 w1 w2 w3 w4 w5 w6 w7) 1 = w1 := by
  unfold getLane32 packLanes32; bv_decide

@[simp] theorem getLane32_packLanes32_2 (w0 w1 w2 w3 w4 w5 w6 w7 : Word32) :
    getLane32 (packLanes32 w0 w1 w2 w3 w4 w5 w6 w7) 2 = w2 := by
  unfold getLane32 packLanes32; bv_decide

@[simp] theorem getLane32_packLanes32_3 (w0 w1 w2 w3 w4 w5 w6 w7 : Word32) :
    getLane32 (packLanes32 w0 w1 w2 w3 w4 w5 w6 w7) 3 = w3 := by
  unfold getLane32 packLanes32; bv_decide

@[simp] theorem getLane32_packLanes32_4 (w0 w1 w2 w3 w4 w5 w6 w7 : Word32) :
    getLane32 (packLanes32 w0 w1 w2 w3 w4 w5 w6 w7) 4 = w4 := by
  unfold getLane32 packLanes32; bv_decide

@[simp] theorem getLane32_packLanes32_5 (w0 w1 w2 w3 w4 w5 w6 w7 : Word32) :
    getLane32 (packLanes32 w0 w1 w2 w3 w4 w5 w6 w7) 5 = w5 := by
  unfold getLane32 packLanes32; bv_decide

@[simp] theorem getLane32_packLanes32_6 (w0 w1 w2 w3 w4 w5 w6 w7 : Word32) :
    getLane32 (packLanes32 w0 w1 w2 w3 w4 w5 w6 w7) 6 = w6 := by
  unfold getLane32 packLanes32; bv_decide

@[simp] theorem getLane32_packLanes32_7 (w0 w1 w2 w3 w4 w5 w6 w7 : Word32) :
    getLane32 (packLanes32 w0 w1 w2 w3 w4 w5 w6 w7) 7 = w7 := by
  unfold getLane32 packLanes32; bv_decide

theorem packLanes32_getLane32 (w : Word256) :
    packLanes32 (getLane32 w 0) (getLane32 w 1) (getLane32 w 2) (getLane32 w 3)
                (getLane32 w 4) (getLane32 w 5) (getLane32 w 6) (getLane32 w 7) = w := by
  unfold packLanes32 getLane32; bv_decide

@[simp] theorem dmemReadWdr_writeWdr (dm : Dmem) (base : Nat) (v : Word256) :
    dmemReadWdr (dmemWriteWdr dm base v) base = v := by
  unfold dmemReadWdr
  simp only [dmemWriteWdr_in_range dm base base v (by omega) (by omega),
             dmemWriteWdr_in_range dm base (base + 1) v (by omega) (by omega),
             dmemWriteWdr_in_range dm base (base + 2) v (by omega) (by omega),
             dmemWriteWdr_in_range dm base (base + 3) v (by omega) (by omega),
             dmemWriteWdr_in_range dm base (base + 4) v (by omega) (by omega),
             dmemWriteWdr_in_range dm base (base + 5) v (by omega) (by omega),
             dmemWriteWdr_in_range dm base (base + 6) v (by omega) (by omega),
             dmemWriteWdr_in_range dm base (base + 7) v (by omega) (by omega),
             Nat.sub_self, Nat.add_sub_cancel_left]
  exact packLanes32_getLane32 v

theorem dmemReadWdr_writeWdr_disjoint (dm : Dmem) (b1 b2 : Nat) (v : Word256)
    (h : b2 + 8 ≤ b1 ∨ b1 + 8 ≤ b2) :
    dmemReadWdr (dmemWriteWdr dm b1 v) b2 = dmemReadWdr dm b2 := by
  unfold dmemReadWdr
  have hdisj : ∀ k < 8, b2 + k < b1 ∨ b1 + 8 ≤ b2 + k := fun k hk => by omega
  simp only [dmemWriteWdr_out_range dm b1 b2 v (by omega),
             dmemWriteWdr_out_range dm b1 (b2 + 1) v (hdisj 1 (by omega)),
             dmemWriteWdr_out_range dm b1 (b2 + 2) v (hdisj 2 (by omega)),
             dmemWriteWdr_out_range dm b1 (b2 + 3) v (hdisj 3 (by omega)),
             dmemWriteWdr_out_range dm b1 (b2 + 4) v (hdisj 4 (by omega)),
             dmemWriteWdr_out_range dm b1 (b2 + 5) v (hdisj 5 (by omega)),
             dmemWriteWdr_out_range dm b1 (b2 + 6) v (hdisj 6 (by omega)),
             dmemWriteWdr_out_range dm b1 (b2 + 7) v (hdisj 7 (by omega))]

@[simp] theorem getLane32_xor (a b : Word256) (i : Nat) :
    getLane32 (a ^^^ b) i = getLane32 a i ^^^ getLane32 b i := by
  ext k hk; simp [getLane32]

-- ============================================================================
-- 3. SHA-256 WDR Layout & Byte-Swap Algebra (proved via bv_decide!)
-- ============================================================================

def packShaState (st : ShaState) : Word256 :=
  packLanes32 st.h st.g st.f st.e st.d st.c st.b st.a

def unpackShaState (w : Word256) : ShaState :=
  { a := getLane32 w 7, b := getLane32 w 6, c := getLane32 w 5, d := getLane32 w 4
  , e := getLane32 w 3, f := getLane32 w 2, g := getLane32 w 1, h := getLane32 w 0 }

@[simp] theorem unpackShaState_packShaState (st : ShaState) :
    unpackShaState (packShaState st) = st := by
  cases st; simp [unpackShaState, packShaState]

theorem vecAdd32_packShaState (s1 s2 : ShaState) :
    vecAdd32 (packShaState s1) (packShaState s2) = packShaState (addShaState s1 s2) := by
  simp [vecAdd32, packShaState, addShaState]

def bswap32 (x : Word32) : Word32 :=
  ((x &&& 0x000000ff#32) <<< 24) |||
  ((x &&& 0x0000ff00#32) <<< 8)  |||
  ((x &&& 0x00ff0000#32) >>> 8)  |||
  ((x &&& 0xff000000#32) >>> 24)

def bswap32Lanes (w : Word256) : Word256 :=
  packLanes32
    (bswap32 (getLane32 w 0)) (bswap32 (getLane32 w 1))
    (bswap32 (getLane32 w 2)) (bswap32 (getLane32 w 3))
    (bswap32 (getLane32 w 4)) (bswap32 (getLane32 w 5))
    (bswap32 (getLane32 w 6)) (bswap32 (getLane32 w 7))

def bswap32MaskVal : Word256 :=
  packLanes32 0x000000ff#32 0x000000ff#32 0x000000ff#32 0x000000ff#32
              0x000000ff#32 0x000000ff#32 0x000000ff#32 0x000000ff#32

theorem bswap32_w23_alg (x : Word256) :
    let m := bswap32MaskVal
    let w24 := m &&& x
    let w25 := m &&& (x >>> 8)
    let w24 := w25 ||| (w24 <<< 8)
    let w25 := m &&& (x >>> 16)
    let w24 := w25 ||| (w24 <<< 8)
    let w25 := m &&& (x >>> 24)
    let w24 := w25 ||| (w24 <<< 8)
    w24 = bswap32Lanes x := by
  dsimp only
  unfold bswap32MaskVal bswap32Lanes bswap32 packLanes32 getLane32
  bv_decide

theorem bswap32Lanes_xor (a b : Word256) :
    bswap32Lanes (a ^^^ b) = bswap32Lanes a ^^^ bswap32Lanes b := by
  unfold bswap32Lanes bswap32 packLanes32 getLane32
  bv_decide

theorem isw_and_alg (x0 x1 y0 y1 r : Word256) :
    (((x0 &&& y0) ^^^ r) ^^^ (x0 &&& y1)) ^^^ (((x1 &&& y1) ^^^ r) ^^^ (x1 &&& y0)) =
      (x0 ^^^ x1) &&& (y0 ^^^ y1) := by
  bv_decide

def lane0Mask : Word256 := 0x00000000000000000000000000000000000000000000000000000000ffffffff#256

theorem lane0Mask_from_not_rshi :
    bnRshiOp 0#256 (~~~0#256) 224 = lane0Mask := by
  unfold bnRshiOp lane0Mask; bv_decide

theorem otbn_bigSigma1_alg (w : Word256) :
    let e := lane0Mask &&& (w >>> 96)
    let t5 := bnRshiOp e 0#256 32
    let t6 := bnRshiOp e t5 6
    let t7 := bnRshiOp e t5 11
    let t8 := bnRshiOp e t5 25
    let s1 := (t8 ^^^ t6) ^^^ t7
    (s1 >>> 224) = (bigSigma1 (getLane32 w 3)).zeroExtend 256 := by
  dsimp only
  unfold lane0Mask bnRshiOp bigSigma1 rotr32 getLane32
  bv_decide

theorem otbn_bigSigma0_alg (w : Word256) :
    let a := lane0Mask &&& (w >>> 224)
    let t5 := bnRshiOp a w 2
    let t7 := bnRshiOp a w 13
    let t8 := bnRshiOp a w 22
    let t8' := bnRshiOp 0#256 t8 224
    let t8'' := t8' ^^^ (t5 >>> 224)
    let s0 := t8'' ^^^ (t7 >>> 224)
    s0 = (bigSigma0 (getLane32 w 7)).zeroExtend 256 := by
  dsimp only
  unfold lane0Mask bnRshiOp bigSigma0 rotr32 getLane32
  bv_decide

theorem otbn_smallSigma1_alg (w22 : Word256) :
    let x := lane0Mask &&& (w22 >>> 192)
    let t5 := bnRshiOp x 0#256 32
    let t6 := bnRshiOp x t5 17
    let t2 := bnRshiOp x t5 19
    let t5' := bnRshiOp 0#256 x 10
    let r := (t5' ^^^ (t6 >>> 224)) ^^^ (t2 >>> 224)
    r = (smallSigma1 (getLane32 w22 6)).zeroExtend 256 := by
  dsimp only
  unfold lane0Mask bnRshiOp smallSigma1 rotr32 getLane32
  bv_decide

theorem otbn_smallSigma0_alg (w21 : Word256) :
    let x := lane0Mask &&& (w21 >>> 32)
    let t5 := bnRshiOp x 0#256 32
    let t6 := bnRshiOp x t5 7
    let t2 := bnRshiOp x t5 18
    let t5' := bnRshiOp 0#256 x 3
    let r := (t5' ^^^ (t6 >>> 224)) ^^^ (t2 >>> 224)
    r = (smallSigma0 (getLane32 w21 1)).zeroExtend 256 := by
  dsimp only
  unfold lane0Mask bnRshiOp smallSigma0 rotr32 getLane32
  bv_decide

theorem sha256_expand_w_mai_alg
    (w21 w11 w22 w12 s1_0 s1_1 s0_0 s0_1 r1 r2 : Word256)
    (hs1_0 : s1_0 &&& lane0Mask = s1_0) (hs1_1 : s1_1 &&& lane0Mask = s1_1)
    (hs0_0 : s0_0 &&& lane0Mask = s0_0) (hs0_1 : s0_1 &&& lane0Mask = s0_1) :
    let in0_0 := s1_0 ||| (s0_0 <<< 32)
    let in2_0 := (lane0Mask &&& (w22 >>> 32)) ||| (w21 <<< 32)
    let in0_1 := s1_1 ||| (s0_1 <<< 32)
    let in2_1 := (lane0Mask &&& (w12 >>> 32)) ||| (w11 <<< 32)
    let p1 := vecAdd32 (in0_0 ^^^ in0_1) (in2_0 ^^^ in2_1)
    let p1_0 := p1 ^^^ r1
    let p1_1 := r1
    let in2_0' := bnRshiOp 0#256 p1_0 32
    let in2_1' := bnRshiOp 0#256 p1_1 32
    let p2 := vecAdd32 (p1_0 ^^^ p1_1) (in2_0' ^^^ in2_1')
    let out0 := p2 ^^^ r2
    let out1 := r2
    getLane32 (out0 ^^^ out1) 0 =
      getLane32 (s1_0 ^^^ s1_1) 0 + getLane32 (w22 ^^^ w12) 1 +
      getLane32 (s0_0 ^^^ s0_1) 0 + getLane32 (w21 ^^^ w11) 0 := by
  dsimp only
  unfold vecAdd32 packLanes32 getLane32 bnRshiOp lane0Mask at *
  bv_decide

/-- Pass 1 of 3-pass MAI SIMD round (lines 397-457):
    Computes 4x32 additions duplicated in lanes 0..3 and 4..7:
      Lane 0, 4: h + S1(e)
      Lane 1, 5: W[t] + Ch(e,f,g)
      Lane 2, 6: S0(a) + K[t]
      Lane 3, 7: d + K[t]
-/
theorem sha256_pass1_alg
    (s0 s1 w21 w11 kreg s1e0_hi s1e1_hi ch0 ch1 s0a0 s0a1 rK : Word256)
    (hch0  : ch0  &&& lane0Mask = ch0)  (hch1  : ch1  &&& lane0Mask = ch1)
    (hs0a0 : s0a0 &&& lane0Mask = s0a0) (hs0a1 : s0a1 &&& lane0Mask = s0a1) :
    let pk0     := bnRshiOp ch0 s1e0_hi 224
    let pk1     := bnRshiOp ch1 s1e1_hi 224
    let p1_w0_a := (lane0Mask &&& s0) ||| ((lane0Mask &&& w21) <<< 32) ||| (s0a0 <<< 64) ||| ((s0 &&& (lane0Mask <<< 128)) >>> 32)
    let p1_w0   := p1_w0_a ||| (p1_w0_a <<< 128)
    let k0      := lane0Mask &&& kreg
    let rK64    := bnRshiOp 0#256 rK 192
    let p1_w2_a := (pk0 ||| (k0 <<< 64) ||| (k0 <<< 96)) ^^^ (rK64 <<< 64)
    let p1_w2   := p1_w2_a ||| (p1_w2_a <<< 128)
    let p1_w1_a := (lane0Mask &&& s1) ||| ((lane0Mask &&& w11) <<< 32) ||| (s0a1 <<< 64) ||| ((s1 &&& (lane0Mask <<< 128)) >>> 32)
    let p1_w1   := p1_w1_a ||| (p1_w1_a <<< 128)
    let p1_w3_a := pk1 ||| (rK64 <<< 64)
    let p1_w3   := p1_w3_a ||| (p1_w3_a <<< 128)
    let u0 := getLane32 (s0 ^^^ s1) 0 + getLane32 (s1e0_hi ^^^ s1e1_hi) 7
    let u1 := getLane32 (w21 ^^^ w11) 0 + getLane32 (ch0 ^^^ ch1) 0
    let u2 := getLane32 (s0a0 ^^^ s0a1) 0 + getLane32 kreg 0
    let u3 := getLane32 (s0 ^^^ s1) 4 + getLane32 kreg 0
    vecAdd32 (p1_w0 ^^^ p1_w1) (p1_w2 ^^^ p1_w3) =
      packLanes32 u0 u1 u2 u3 u0 u1 u2 u3 := by
  dsimp only
  unfold vecAdd32 packLanes32 getLane32 bnRshiOp lane0Mask at *
  bv_decide

/-- Pass 2 of 3-pass MAI SIMD round (lines 464-497):
    Computes duplicated 4x32 additions AND proves the redundancy checksum `chk0' = chk1'`! -/
theorem sha256_pass2_alg
    (u0 u1 u2 u3 : Word32) (maj0 maj1 rP1 rP2 chk : Word256)
    (hmaj0 : maj0 &&& lane0Mask = maj0) (hmaj1 : maj1 &&& lane0Mask = maj1) :
    let p1_sum := packLanes32 u0 u1 u2 u3 u0 u1 u2 u3
    let p1_0   := p1_sum ^^^ rP1
    let p1_1   := rP1
    let p2_w2_a := (lane0Mask &&& (p1_0 >>> 32)) ||| (maj0 <<< 64)
    let p2_w2   := p2_w2_a ||| (p2_w2_a <<< 128)
    let p2_w3_a := (lane0Mask &&& (p1_1 >>> 32)) ||| (maj1 <<< 64)
    let p2_w3   := p2_w3_a ||| (p2_w3_a <<< 128)
    let p2_sum  := vecAdd32 (p1_0 ^^^ p1_1) (p2_w2 ^^^ p2_w3)
    let p2_0    := p2_sum ^^^ rP2
    let p2_1    := rP2
    let chk_rot := bnRshiOp chk chk 7
    let chk0'   := chk_rot ^^^ ((p2_0 ^^^ (p2_0 >>> 128)) <<< 128)
    let chk1'   := chk_rot ^^^ ((p2_1 ^^^ (p2_1 >>> 128)) <<< 128)
    let maj := getLane32 (maj0 ^^^ maj1) 0
    (p2_sum = packLanes32 (u0 + u1) u1 (u2 + maj) u3 (u0 + u1) u1 (u2 + maj) u3) ∧
    (chk0' = chk1') := by
  dsimp only
  constructor
  · unfold vecAdd32 packLanes32 getLane32 lane0Mask at *; bv_decide
  · unfold vecAdd32 packLanes32 getLane32 bnRshiOp lane0Mask at *; bv_decide

/-- Pass 3 of 3-pass MAI SIMD round (lines 475-509):
    Combines Pass 2 outputs with shifted state registers to produce the exact next SHA-256 round state! -/
theorem sha256_pass3_alg
    (s0 s1 rP2 : Word256) (v0 v1 v2 v3 : Word32) :
    let p2_sum := packLanes32 v0 v1 v2 v3 v0 v1 v2 v3
    let p2_0   := p2_sum ^^^ rP2
    let p2_1   := rP2
    let w24    := (s0 ^^^ (s0 &&& (lane0Mask <<< 128))) ||| ((p2_0 &&& (lane0Mask <<< 96)) <<< 32)
    let w25    := p2_0 &&& lane0Mask
    let w26    := p2_0 &&& (lane0Mask <<< 64)
    let p3_w2  := bnRshiOp w26 0#256 96 ||| (w25 <<< 96)
    let p3_w0  := bnRshiOp w25 w24 32
    let w14    := (s1 ^^^ (s1 &&& (lane0Mask <<< 128))) ||| ((p2_1 &&& (lane0Mask <<< 96)) <<< 32)
    let w15    := p2_1 &&& lane0Mask
    let w16    := p2_1 &&& (lane0Mask <<< 64)
    let p3_w3  := bnRshiOp w16 0#256 96 ||| (w15 <<< 96)
    let p3_w1  := bnRshiOp w15 w14 32
    let st     := unpackShaState (s0 ^^^ s1)
    vecAdd32 (p3_w0 ^^^ p3_w1) (p3_w2 ^^^ p3_w3) =
      packShaState { a := v0 + v2, b := st.a, c := st.b, d := st.c
                   , e := v3 + v0, f := st.e, g := st.f, h := st.g } := by
  dsimp only
  unfold vecAdd32 packShaState unpackShaState packLanes32 getLane32 bnRshiOp lane0Mask
  bv_decide

/-- Connect Pass 1 + Pass 2 + Pass 3 algebraic result to FIPS 180-4 `sha256Round`! -/
theorem sha256_3pass_eq_round (st : ShaState) (k w : Word32) :
    let u0 := st.h + bigSigma1 st.e
    let u1 := w + ch32 st.e st.f st.g
    let u2 := bigSigma0 st.a + k
    let u3 := st.d + k
    let v0 := u0 + u1
    let v2 := u2 + maj32 st.a st.b st.c
    ({ a := v0 + v2, b := st.a, c := st.b, d := st.c
     , e := u3 + v0, f := st.e, g := st.f, h := st.g } : ShaState) =
    sha256Round st k w := by
  dsimp only [sha256Round]
  congr 1 <;> bv_decide

theorem reverse_and_bswap_state_alg (st : ShaState) :
    let rev := packLanes32 st.a st.b st.c st.d st.e st.f st.g st.h
    let be := bswap32Lanes rev
    (List.range 32).map (fun i =>
      ((getLane32 be (i / 4)) >>> ((i % 4) * 8)).truncate 8) = shaStateToBeBytes st := by
  rcases st with ⟨a, b, c, d, e, f, g, h⟩
  dsimp only [shaStateToBeBytes, word32ToBeBytes, List.range, List.range.loop, List.map,
              List.append_assoc, List.cons_append, List.nil_append]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold bswap32Lanes bswap32 packLanes32 getLane32; bv_decide

end OtbnHkdf.Lemmas
