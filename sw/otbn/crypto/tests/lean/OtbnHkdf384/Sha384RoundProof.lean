-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  Machine-checked Hoare specification of 1 masked SHA-384 inner round
  (`pc 683..794` of `sha384_masked.s` in `hkdf384Prog`):
    - 654 instructions when `t < 64` (`x28 = 64 - t > 0`, calls `sha384_expand_w_word`)
    - 433 instructions when `64 ≤ t < 80` (`x28 = 0`, skips expansion)
  Proves both functional equivalence to `sha384Round` + `sha384ScheduleWord`
  and preservation of the FI checksum invariant `w8 = w9`.
-/
import OtbnHkdf.OtbnISA
import OtbnHkdf.Lemmas
import OtbnHkdf.SymExec
import OtbnHkdf.SymExecExtra
import OtbnHkdf384.Spec
import OtbnHkdf384.Program
import OtbnHkdf384.Lemmas
import OtbnHkdf384.Sha384Subroutines

namespace OtbnHkdf384.Sha384RoundProof
open OtbnHkdf.ISA
open OtbnHkdf.Lemmas
open OtbnHkdf.SymExec
open OtbnHkdf.SymExec.StepRules
open OtbnHkdf384.Spec
open OtbnHkdf384.Program
open OtbnHkdf384.Lemmas
open OtbnHkdf384.Sha384Subroutines

/-- Extract the `k`-th 64-bit word (`k ∈ 0..15`) from the masked 16-word sliding window
    held in `(w21..w24)` XOR `(w12..w15)`. -/
def winLane384 (s : State) (k : Nat) : Word64 :=
  if k < 4 then getLane64 (s.wregs 21 ^^^ s.wregs 12) k
  else if k < 8 then getLane64 (s.wregs 22 ^^^ s.wregs 13) (k - 4)
  else if k < 12 then getLane64 (s.wregs 23 ^^^ s.wregs 14) (k - 8)
  else getLane64 (s.wregs 24 ^^^ s.wregs 15) (k - 12)

/-- Sliding-window invariant at round `t`: every live slot `t + k < 80` matches `W (t + k)`. -/
def WindowMatches384 (W : Nat → Word64) (t : Nat) (s : State) : Prop :=
  ∀ k, k < 16 → t + k < 80 → winLane384 s k = W (t + k)

/-- Instruction count of one SHA-384 inner round at round index `t`. -/
def roundInsns384 (t : Nat) : Nat :=
  if t < 64 then 654 else 433

-- ============================================================================
-- Bitvector helper lemmas for the 3-pass packing & state/window shifts
-- ============================================================================

private theorem bigSigma1_xor_lane3 (efgh0 efgh1 : Word256) :
    let e0 := lane64Mask &&& (efgh0 >>> 192)
    let e1 := lane64Mask &&& (efgh1 >>> 192)
    let s1_0 := (bnRshiOp e0 efgh0 41 ^^^ bnRshiOp e0 efgh0 14) ^^^ bnRshiOp e0 efgh0 18
    let s1_1 := (bnRshiOp e1 efgh1 41 ^^^ bnRshiOp e1 efgh1 14) ^^^ bnRshiOp e1 efgh1 18
    getLane64 (s1_0 ^^^ s1_1) 3 = sha512BigSigma1 (getLane64 (efgh0 ^^^ efgh1) 3) := by
  dsimp only
  rw [getLane64_xor, sha384_bigSigma1_alg, sha384_bigSigma1_alg, getLane64_xor]
  generalize getLane64 efgh0 3 = a
  generalize getLane64 efgh1 3 = b
  unfold sha512BigSigma1 rotr64
  bv_decide

private theorem bigSigma0_xor_lane3 (abcd0 abcd1 : Word256) :
    let a0 := lane64Mask &&& (abcd0 >>> 192)
    let a1 := lane64Mask &&& (abcd1 >>> 192)
    let s0_0 := (bnRshiOp a0 abcd0 39 ^^^ bnRshiOp a0 abcd0 28) ^^^ bnRshiOp a0 abcd0 34
    let s0_1 := (bnRshiOp a1 abcd1 39 ^^^ bnRshiOp a1 abcd1 28) ^^^ bnRshiOp a1 abcd1 34
    getLane64 (s0_0 ^^^ s0_1) 3 = sha512BigSigma0 (getLane64 (abcd0 ^^^ abcd1) 3) := by
  dsimp only
  rw [getLane64_xor, sha384_bigSigma0_alg, sha384_bigSigma0_alg, getLane64_xor]
  generalize getLane64 abcd0 3 = a
  generalize getLane64 abcd1 3 = b
  unfold sha512BigSigma0 rotr64
  bv_decide

private theorem pass1_pack_alg (mj0 mj1 efgh0 efgh1 w21 w12 abcd0 abcd1 ch0 ch1 s1_0 s1_1 w18 s0_0 s0_1 : Word256)
    (hmj0 : mj0 &&& lane64Mask = mj0) (hmj1 : mj1 &&& lane64Mask = mj1)
    (hch0 : ch0 &&& lane64Mask = ch0) (hch1 : ch1 &&& lane64Mask = ch1) :
    let w27 := bnRshiOp ch0 s1_0 192
    let w30 := bnRshiOp ch1 s1_1 192
    let a0 := (((bnRshiOp mj0 0#256 64 ||| (lane64Mask &&& efgh0)) ||| ((lane64Mask &&& w21) <<< 64)) ||| ((lane64Mask &&& abcd0) <<< 128))
    let a1 := (((bnRshiOp mj1 0#256 64 ||| (lane64Mask &&& efgh1)) ||| ((lane64Mask &&& w12) <<< 64)) ||| ((lane64Mask &&& abcd1) <<< 128))
    let b0 := ((w27 ||| ((lane64Mask &&& w18) <<< 128)) ||| (s0_0 &&& (lane64Mask <<< 192)))
    let b1 := (w30 ||| (s0_1 &&& (lane64Mask <<< 192)))
    a0 ^^^ a1 = packLanes64 (getLane64 (efgh0 ^^^ efgh1) 0)
                            (getLane64 (w21 ^^^ w12) 0)
                            (getLane64 (abcd0 ^^^ abcd1) 0)
                            (getLane64 (mj0 ^^^ mj1) 0) ∧
    b0 ^^^ b1 = packLanes64 (getLane64 (s1_0 ^^^ s1_1) 3)
                            (getLane64 (ch0 ^^^ ch1) 0)
                            (getLane64 w18 0)
                            (getLane64 (s0_0 ^^^ s0_1) 3) := by
  dsimp only
  unfold bnRshiOp lane64Mask getLane64 packLanes64 at *
  constructor <;> bv_decide

private theorem pass2_pack_alg (p1_0 p1_1 w18 : Word256) :
    let b0 := (((lane64Mask &&& (p1_0 >>> 64)) ||| ((lane64Mask &&& p1_0) <<< 64)) ||| (w18 <<< 192))
    let b1 := ((lane64Mask &&& (p1_1 >>> 64)) ||| ((lane64Mask &&& p1_1) <<< 64))
    let p1 := p1_0 ^^^ p1_1
    b0 ^^^ b1 = packLanes64 (getLane64 p1 1) (getLane64 p1 0) 0#64 (getLane64 w18 0) := by
  dsimp only
  unfold lane64Mask getLane64 packLanes64
  bv_decide

private theorem pass3_pack_alg (p2_0 p2_1 : Word256) :
    let b0 := bnRshiOp 0#256 p2_0 128 ||| (bnRshiOp 0#256 p2_0 128 <<< 128)
    let b1 := bnRshiOp 0#256 p2_1 128 ||| (bnRshiOp 0#256 p2_1 128 <<< 128)
    let a0 := (((p2_0 &&& lane64Mask) ||| ((p2_0 &&& (lane64Mask <<< 64)) <<< 64)) |||
               (((p2_0 &&& lane64Mask) ||| ((p2_0 &&& (lane64Mask <<< 64)) <<< 64)) <<< 64))
    let a1 := (((p2_1 &&& lane64Mask) ||| ((p2_1 &&& (lane64Mask <<< 64)) <<< 64)) |||
               (((p2_1 &&& lane64Mask) ||| ((p2_1 &&& (lane64Mask <<< 64)) <<< 64)) <<< 64))
    let p2 := p2_0 ^^^ p2_1
    a0 ^^^ a1 = packLanes64 (getLane64 p2 0) (getLane64 p2 0) (getLane64 p2 1) (getLane64 p2 1) ∧
    b0 ^^^ b1 = packLanes64 (getLane64 p2 2) (getLane64 p2 3) (getLane64 p2 2) (getLane64 p2 3) := by
  dsimp only
  unfold bnRshiOp lane64Mask getLane64 packLanes64
  constructor <;> bv_decide

private theorem state_shift_alg (w0 w1 efgh0 efgh1 abcd0 abcd1 : Word256) (st : Sha384State) (e' a' : Word64)
    (hefgh : efgh0 ^^^ efgh1 = packSha384Efgh st)
    (habcd : abcd0 ^^^ abcd1 = packSha384Abcd st)
    (hp3 : w0 ^^^ w1 = packLanes64 e' a' e' a') :
    bnRshiOp w0 efgh0 64 ^^^ bnRshiOp w1 efgh1 64 = packLanes64 st.g st.f st.e e' ∧
    bnRshiOp (bnRshiOp 0#256 w0 64) abcd0 64 ^^^ bnRshiOp (bnRshiOp 0#256 w1 64) abcd1 64 =
      packLanes64 st.c st.b st.a a' := by
  cases st
  unfold packSha384Efgh packSha384Abcd bnRshiOp packLanes64 at *
  constructor <;> bv_decide

private theorem window_shift_lanes (a0 a1 b0 b1 : Word256) :
    getLane64 (bnRshiOp b0 a0 64 ^^^ bnRshiOp b1 a1 64) 0 = getLane64 (a0 ^^^ a1) 1 ∧
    getLane64 (bnRshiOp b0 a0 64 ^^^ bnRshiOp b1 a1 64) 1 = getLane64 (a0 ^^^ a1) 2 ∧
    getLane64 (bnRshiOp b0 a0 64 ^^^ bnRshiOp b1 a1 64) 2 = getLane64 (a0 ^^^ a1) 3 ∧
    getLane64 (bnRshiOp b0 a0 64 ^^^ bnRshiOp b1 a1 64) 3 = getLane64 (b0 ^^^ b1) 0 := by
  unfold bnRshiOp getLane64
  refine ⟨by bv_decide, by bv_decide, by bv_decide, by bv_decide⟩

private theorem getLane64_and_lane64Mask (v : Word256) :
    getLane64 (v &&& lane64Mask) 0 = getLane64 v 0 := by
  unfold lane64Mask getLane64; bv_decide

-- ============================================================================
-- Chunks 1..6 (pc 683..780): shared by both `t < 64` and `t ≥ 64`
-- ============================================================================

private theorem round_chunk1 (o : Oracles) (s : State)
    (hpc : s.pc = 683) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 491 793)
    (hw20 : s.wregs 20 = lane64Mask) :
    let s' := runN hkdf384Prog o 50 s
    let e0 := lane64Mask &&& (s.wregs 25 >>> 192)
    let e1 := lane64Mask &&& (s.wregs 16 >>> 192)
    let s1_0 := (bnRshiOp e0 (s.wregs 25) 41 ^^^ bnRshiOp e0 (s.wregs 25) 14) ^^^ bnRshiOp e0 (s.wregs 25) 18
    let s1_1 := (bnRshiOp e1 (s.wregs 16) 41 ^^^ bnRshiOp e1 (s.wregs 16) 14) ^^^ bnRshiOp e1 (s.wregs 16) 18
    s'.pc = 700 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.insnCnt = s.insnCnt + 50 ∧
    s'.wregs 28 = s1_0 ∧ s'.wregs 11 = s1_1 ∧
    s'.wregs 27 ^^^ s'.wregs 30 =
      (sha512Ch (getLane64 (s.wregs 25 ^^^ s.wregs 16) 3)
                (getLane64 (s.wregs 25 ^^^ s.wregs 16) 2)
                (getLane64 (s.wregs 25 ^^^ s.wregs 16) 1)).zeroExtend 256 ∧
    s'.wregs 27 &&& lane64Mask = s'.wregs 27 ∧
    s'.wregs 30 &&& lane64Mask = s'.wregs 30 ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ≠ 7 → s'.gprs r = s.gprs r) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 →
                   r ≠ 10 → r ≠ 11 → r ≠ 27 → r ≠ 28 → r ≠ 29 → r ≠ 30 → r ≠ 31 →
                   s'.wregs r = s.wregs r) := by
  have hpre :
      let s1 := runN hkdf384Prog o 17 s
      let e0 := lane64Mask &&& (s.wregs 25 >>> 192)
      let e1 := lane64Mask &&& (s.wregs 16 >>> 192)
      s1.pc = pc_sha384_ch ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 700 :: s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.gprs = s.gprs ∧ s1.insnCnt = s.insnCnt + 17 ∧
      s1.wregs 27 = e0 ∧ s1.wregs 10 = e1 ∧
      s1.wregs 28 = (bnRshiOp e0 (s.wregs 25) 41 ^^^ bnRshiOp e0 (s.wregs 25) 14) ^^^ bnRshiOp e0 (s.wregs 25) 18 ∧
      s1.wregs 11 = (bnRshiOp e1 (s.wregs 16) 41 ^^^ bnRshiOp e1 (s.wregs 16) 14) ^^^ bnRshiOp e1 (s.wregs 16) 18 ∧
      (∀ r : RegIdx, r ≠ 4 → r ≠ 5 → r ≠ 10 → r ≠ 11 → r ≠ 27 → r ≠ 28 → s1.wregs r = s.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnAnd hhalt hfault (by rw [hpc]; exact hkdf384Prog_683)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc, hw20]; simp only [Nat.reduceAdd]
    sstep step_bnRshi hkdf384Prog_684 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (25 : RegIdx) ≠ 27 by decide)]
    sstep step_bnRshi hkdf384Prog_685 hls
    simp only [setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (25 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (25 : RegIdx) ≠ 27 by decide), setW_self]
    sstep step_bnRshi hkdf384Prog_686 hls
    simp only [setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (25 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (25 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (25 : RegIdx) ≠ 27 by decide), setW_self]
    sstep step_bnXor hkdf384Prog_687 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 28 by decide),
               setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide)]
    sstep step_bnXor hkdf384Prog_688 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (5 : RegIdx) ≠ 28 by decide)]
    sstep step_bnWsrr_urnd hkdf384Prog_689 hls
    sstep step_bnWsrr_urnd hkdf384Prog_690 hls
    sstep step_bnAnd hkdf384Prog_691 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 28 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 28 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 27 by decide), hw20]
    sstep step_bnRshi hkdf384Prog_692 hls
    simp only [setW_self,
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 10 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 28 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 27 by decide)]
    sstep step_bnRshi hkdf384Prog_693 hls
    simp only [setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 10 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 28 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 27 by decide), setW_self]
    sstep step_bnRshi hkdf384Prog_694 hls
    simp only [setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 10 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 28 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 27 by decide), setW_self]
    sstep step_bnXor hkdf384Prog_695 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 11 by decide),
               setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide)]
    sstep step_bnXor hkdf384Prog_696 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (5 : RegIdx) ≠ 11 by decide)]
    sstep step_bnWsrr_urnd hkdf384Prog_697 hls
    sstep step_bnWsrr_urnd hkdf384Prog_698 hls
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_699)]
    rotate_left
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    rw [runN_zero]; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · intro r h4 h5 h10 h11 h27 h28; simp [h4, h5, h10, h11, h27, h28]
  dsimp only
  rcases (⟨runN hkdf384Prog o 17 s, rfl⟩ : ∃ x, runN hkdf384Prog o 17 s = x) with ⟨s1, hs1⟩
  rw [hs1] at hpre
  rcases hpre with ⟨pc1, hh1, hf1, cs1, ls1, dm1, gp1, ic1, w271, w101, w281, w111, wr1⟩
  have hw20_1 : s1.wregs 20 = lane64Mask := by
    rw [wr1 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw20]
  have hw25_1 : s1.wregs 25 = s.wregs 25 :=
    wr1 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw16_1 : s1.wregs 16 = s.wregs 16 :=
    wr1 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hch := sha384_ch_spec o s1 700 s.callStack pc1 hh1 hf1 cs1 (by decide)
    (loopEndOutside_mono (ls1 ▸ hls) (by decide) (by decide)) hw20_1 (hw25_1 ▸ w271) (hw16_1 ▸ w101)
  rcases hch with ⟨pc2, hh2, hf2, cs2, ls2, dm2, ic2, ch2, ch0m, ch1m, w312, gp2, wr2⟩
  have htot : runN hkdf384Prog o 50 s = runN hkdf384Prog o 33 s1 := by
    rw [show (50 : Nat) = 17 + 33 by decide, runN_add, hs1]
  rw [htot]
  refine ⟨pc2, hh2, hf2, cs2, ls2.trans ls1, dm2.trans dm1, by omega,
    by rw [wr2 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w281],
    by rw [wr2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w111],
    by rw [ch2, hw25_1, hw16_1], ch0m, ch1m, w312,
    fun r hr => by rw [gp2 r hr, gp1],
    fun r h0 h1' h2' h3' h4' h5' h6' h7' h10' h11' h27' h28' h29' h30' h31' => by
      rw [wr2 r h0 h1' h2' h3' h4' h5' h6' h7' h27' h29' h30' h31', wr1 r h4' h5' h10' h11' h27' h28']⟩

private theorem round_chunk2 (o : Oracles) (s : State)
    (hpc : s.pc = 700) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 491 793)
    (hw20 : s.wregs 20 = lane64Mask) :
    let s' := runN hkdf384Prog o 55 s
    let a0 := lane64Mask &&& (s.wregs 26 >>> 192)
    let a1 := lane64Mask &&& (s.wregs 17 >>> 192)
    let s0_0 := (bnRshiOp a0 (s.wregs 26) 39 ^^^ bnRshiOp a0 (s.wregs 26) 28) ^^^ bnRshiOp a0 (s.wregs 26) 34
    let s0_1 := (bnRshiOp a1 (s.wregs 17) 39 ^^^ bnRshiOp a1 (s.wregs 17) 28) ^^^ bnRshiOp a1 (s.wregs 17) 34
    s'.pc = 720 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.insnCnt = s.insnCnt + 55 ∧
    s'.wregs 27 = bnRshiOp (s.wregs 27) (s.wregs 28) 192 ∧
    s'.wregs 30 = bnRshiOp (s.wregs 30) (s.wregs 11) 192 ∧
    s'.wregs 29 = s0_0 ∧ s'.wregs 11 = s0_1 ∧
    s'.wregs 0 ^^^ s'.wregs 1 =
      (sha512Maj (getLane64 (s.wregs 26 ^^^ s.wregs 17) 3)
                 (getLane64 (s.wregs 26 ^^^ s.wregs 17) 2)
                 (getLane64 (s.wregs 26 ^^^ s.wregs 17) 1)).zeroExtend 256 ∧
    s'.wregs 0 &&& lane64Mask = s'.wregs 0 ∧
    s'.wregs 1 &&& lane64Mask = s'.wregs 1 ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ≠ 7 → s'.gprs r = s.gprs r) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 →
                   r ≠ 10 → r ≠ 11 → r ≠ 27 → r ≠ 28 → r ≠ 29 → r ≠ 30 → r ≠ 31 →
                   s'.wregs r = s.wregs r) := by
  have hpre :
      let s1 := runN hkdf384Prog o 20 s
      let a0 := lane64Mask &&& (s.wregs 26 >>> 192)
      let a1 := lane64Mask &&& (s.wregs 17 >>> 192)
      s1.pc = pc_sha384_maj ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 720 :: s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.gprs = s.gprs ∧ s1.insnCnt = s.insnCnt + 20 ∧
      s1.wregs 27 = bnRshiOp (s.wregs 27) (s.wregs 28) 192 ∧
      s1.wregs 30 = bnRshiOp (s.wregs 30) (s.wregs 11) 192 ∧
      s1.wregs 28 = a0 ∧ s1.wregs 10 = a1 ∧
      s1.wregs 29 = (bnRshiOp a0 (s.wregs 26) 39 ^^^ bnRshiOp a0 (s.wregs 26) 28) ^^^ bnRshiOp a0 (s.wregs 26) 34 ∧
      s1.wregs 11 = (bnRshiOp a1 (s.wregs 17) 39 ^^^ bnRshiOp a1 (s.wregs 17) 28) ^^^ bnRshiOp a1 (s.wregs 17) 34 ∧
      (∀ r : RegIdx, r ≠ 4 → r ≠ 5 → r ≠ 10 → r ≠ 11 → r ≠ 27 → r ≠ 28 → r ≠ 29 → r ≠ 30 → r ≠ 31 → s1.wregs r = s.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnRshi hhalt hfault (by rw [hpc]; exact hkdf384Prog_700)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    sstep step_bnXor hkdf384Prog_701 hls
    sstep step_bnRshi hkdf384Prog_702 hls
    simp only [setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (11 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (11 : RegIdx) ≠ 27 by decide)]
    sstep step_bnAnd hkdf384Prog_703 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 30 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 30 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 27 by decide), hw20]
    sstep step_bnRshi hkdf384Prog_704 hls
    simp only [setW_self,
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 28 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 30 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 27 by decide)]
    sstep step_bnRshi hkdf384Prog_705 hls
    simp only [setW_ne _ _ _ _ (show (28 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 28 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 30 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 27 by decide), setW_self]
    sstep step_bnRshi hkdf384Prog_706 hls
    simp only [setW_ne _ _ _ _ (show (28 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (28 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 28 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 30 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 27 by decide), setW_self]
    sstep step_bnXor hkdf384Prog_707 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 29 by decide),
               setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide)]
    sstep step_bnXor hkdf384Prog_708 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (5 : RegIdx) ≠ 29 by decide)]
    sstep step_bnWsrr_urnd hkdf384Prog_709 hls
    sstep step_bnWsrr_urnd hkdf384Prog_710 hls
    sstep step_bnAnd hkdf384Prog_711 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 29 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 28 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 30 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 29 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 28 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 30 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 27 by decide), hw20]
    sstep step_bnRshi hkdf384Prog_712 hls
    simp only [setW_self,
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 10 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 29 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 28 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 30 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 27 by decide)]
    sstep step_bnRshi hkdf384Prog_713 hls
    simp only [setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 10 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 29 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 28 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 30 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 27 by decide), setW_self]
    sstep step_bnRshi hkdf384Prog_714 hls
    simp only [setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 10 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 29 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 28 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 30 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 27 by decide), setW_self]
    sstep step_bnXor hkdf384Prog_715 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 11 by decide),
               setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide)]
    sstep step_bnXor hkdf384Prog_716 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (5 : RegIdx) ≠ 11 by decide)]
    sstep step_bnWsrr_urnd hkdf384Prog_717 hls
    sstep step_bnWsrr_urnd hkdf384Prog_718 hls
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_719)]
    rotate_left
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    rw [runN_zero]; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · intro r h4 h5 h10 h11 h27 h28 h29 h30 h31; simp [h4, h5, h10, h11, h27, h28, h29, h30, h31]
  dsimp only
  rcases (⟨runN hkdf384Prog o 20 s, rfl⟩ : ∃ x, runN hkdf384Prog o 20 s = x) with ⟨s1, hs1⟩
  rw [hs1] at hpre
  rcases hpre with ⟨pc1, hh1, hf1, cs1, ls1, dm1, gp1, ic1, w271, w301, w281, w101, w291, w111, wr1⟩
  have hw20_1 : s1.wregs 20 = lane64Mask := by
    rw [wr1 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw20]
  have hw26_1 : s1.wregs 26 = s.wregs 26 :=
    wr1 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw17_1 : s1.wregs 17 = s.wregs 17 :=
    wr1 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hmj := sha384_maj_spec o s1 720 s.callStack pc1 hh1 hf1 cs1 (by decide)
    (loopEndOutside_mono (ls1 ▸ hls) (by decide) (by decide)) hw20_1 (hw26_1 ▸ w281) (hw17_1 ▸ w101)
  rcases hmj with ⟨pc2, hh2, hf2, cs2, ls2, dm2, ic2, mj2, mj0m, mj1m, w312, gp2, wr2⟩
  have htot : runN hkdf384Prog o 55 s = runN hkdf384Prog o 35 s1 := by
    rw [show (55 : Nat) = 20 + 35 by decide, runN_add, hs1]
  rw [htot]
  refine ⟨pc2, hh2, hf2, cs2, ls2.trans ls1, dm2.trans dm1, by omega,
    by rw [wr2 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w271],
    by rw [wr2 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w301],
    by rw [wr2 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w291],
    by rw [wr2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w111],
    by rw [mj2, hw26_1, hw17_1], mj0m, mj1m, w312,
    fun r hr => by rw [gp2 r hr, gp1],
    fun r h0 h1' h2' h3' h4' h5' h6' h7' h10' h11' h27' h28' h29' h30' h31' => by
      rw [wr2 r h0 h1' h2' h3' h4' h5' h6' h7' h31', wr1 r h4' h5' h10' h11' h27' h28' h29' h30' h31']⟩

private theorem round_chunk3 (o : Oracles) (s : State)
    (hpc : s.pc = 720) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 491 793)
    (hw19 : s.wregs 19 = carry64MaskVal) (hw20 : s.wregs 20 = lane64Mask) (hw31 : s.wregs 31 = 0#256)
    (hx23 : s.gprs 23 = 0x2F#32) :
    let s' := runN hkdf384Prog o 109 s
    let a0 := (((bnRshiOp (s.wregs 0) 0#256 64 ||| (lane64Mask &&& s.wregs 25)) ||| ((lane64Mask &&& s.wregs 21) <<< 64)) ||| ((lane64Mask &&& s.wregs 26) <<< 128))
    let a1 := (((bnRshiOp (s.wregs 1) 0#256 64 ||| (lane64Mask &&& s.wregs 16)) ||| ((lane64Mask &&& s.wregs 12) <<< 64)) ||| ((lane64Mask &&& s.wregs 17) <<< 128))
    let b0 := ((s.wregs 27 ||| ((lane64Mask &&& s.wregs 18) <<< 128)) ||| (s.wregs 29 &&& (lane64Mask <<< 192)))
    let b1 := (s.wregs 30 ||| (s.wregs 11 &&& (lane64Mask <<< 192)))
    s'.pc = 744 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.insnCnt = s.insnCnt + 109 ∧
    s'.wregs 0 ^^^ s'.wregs 1 = vecAdd64 (a0 ^^^ a1) (b0 ^^^ b1) ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ≠ 20 → s'.gprs r = s.gprs r) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 →
                   r ≠ 10 → r ≠ 11 → r ≠ 31 → s'.wregs r = s.wregs r) := by
  have hpre1 :
      let s1 := runN hkdf384Prog o 13 s
      s1.pc = 733 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.gprs = s.gprs ∧ s1.insnCnt = s.insnCnt + 13 ∧
      s1.wregs 0 = (((bnRshiOp (s.wregs 0) 0#256 64 ||| (lane64Mask &&& s.wregs 25)) ||| ((lane64Mask &&& s.wregs 21) <<< 64)) ||| ((lane64Mask &&& s.wregs 26) <<< 128)) ∧
      s1.wregs 2 = ((s.wregs 27 ||| ((lane64Mask &&& s.wregs 18) <<< 128)) ||| (s.wregs 29 &&& (lane64Mask <<< 192))) ∧
      s1.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ≠ 0 → r ≠ 2 → r ≠ 4 → r ≠ 31 → s1.wregs r = s.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnRshi hhalt hfault (by rw [hpc]; exact hkdf384Prog_720)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc, hw31]; simp only [Nat.reduceAdd]
    sstep step_bnAnd hkdf384Prog_721 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (25 : RegIdx) ≠ 0 by decide), hw20]
    sstep step_bnOr hkdf384Prog_722 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 4 by decide)]
    sstep step_bnAnd hkdf384Prog_723 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (21 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (21 : RegIdx) ≠ 4 by decide), hw20]
    sstep step_bnOr hkdf384Prog_724 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 4 by decide)]
    sstep step_bnAnd hkdf384Prog_725 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 4 by decide), hw20]
    sstep step_bnOr hkdf384Prog_726 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 4 by decide)]
    sstep step_bnAnd hkdf384Prog_727 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (18 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (18 : RegIdx) ≠ 4 by decide), hw20]
    sstep step_bnOr hkdf384Prog_728 hls
    simp only [setW_self,
               setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 0 by decide)]
    sstep step_bnAnd hkdf384Prog_729 hls
    simp only [setW_ne _ _ _ _ (show (29 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (29 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (29 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide), hw20]
    sstep step_bnOr hkdf384Prog_730 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 4 by decide)]
    sstep step_bnWsrr_urnd hkdf384Prog_731 hls
    sstep step_bnXor hkdf384Prog_732 hls
    rw [runN_zero]; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_⟩
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · intro r h0 h2 h4 h31; simp [h0, h2, h4, h31]
  have hpre2 : ∀ s1 : State, s1.pc = 733 → s1.halted = false → s1.faulted = false →
      LoopEndOutside s1.loopStack 491 793 →
      s1.wregs 20 = lane64Mask → s1.wregs 31 = 0#256 →
      let s2 := runN hkdf384Prog o 11 s1
      s2.pc = pc_sec_add64 ∧ s2.halted = false ∧ s2.faulted = false ∧
      s2.callStack = 744 :: s1.callStack ∧ s2.loopStack = s1.loopStack ∧
      s2.dmem = s1.dmem ∧ s2.gprs = s1.gprs ∧ s2.insnCnt = s1.insnCnt + 11 ∧
      s2.wregs 1 = (((bnRshiOp (s1.wregs 1) 0#256 64 ||| (lane64Mask &&& s1.wregs 16)) ||| ((lane64Mask &&& s1.wregs 12) <<< 64)) ||| ((lane64Mask &&& s1.wregs 17) <<< 128)) ∧
      s2.wregs 3 = (s1.wregs 30 ||| (s1.wregs 11 &&& (lane64Mask <<< 192))) ∧
      (∀ r : RegIdx, r ≠ 1 → r ≠ 3 → r ≠ 4 → s2.wregs r = s1.wregs r) := by
    intro s1 h1 hh1 hf1 hls1 hw20_1 hw31_1
    dsimp only
    rw [runN_succ, step_bnRshi hh1 hf1 (by rw [h1]; exact hkdf384Prog_733)
        (loopEndNe_of_outside hls1 (by rw [h1]; decide) (by rw [h1]; decide))]
    dsimp only [advanceMai]; rw [h1, hw31_1]; simp only [Nat.reduceAdd]
    sstep step_bnAnd hkdf384Prog_734 hls1
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 1 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 1 by decide), hw20_1]
    sstep step_bnOr hkdf384Prog_735 hls1
    simp only [setW_self, setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 4 by decide)]
    sstep step_bnAnd hkdf384Prog_736 hls1
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 1 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 1 by decide),
               setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 4 by decide), hw20_1]
    sstep step_bnOr hkdf384Prog_737 hls1
    simp only [setW_self, setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 4 by decide)]
    sstep step_bnAnd hkdf384Prog_738 hls1
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 1 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 1 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 4 by decide), hw20_1]
    sstep step_bnOr hkdf384Prog_739 hls1
    simp only [setW_self, setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 4 by decide)]
    sstep step_bnAnd hkdf384Prog_740 hls1
    simp only [setW_ne _ _ _ _ (show (11 : RegIdx) ≠ 1 by decide),
               setW_ne _ _ _ _ (show (11 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 1 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 4 by decide), hw20_1]
    sstep step_bnOr hkdf384Prog_741 hls1
    simp only [setW_self,
               setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 1 by decide)]
    sstep step_bnWsrr_urnd hkdf384Prog_742 hls1
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_743)]
    rotate_left
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls1 (by decide) (by decide)
    rw [runN_zero]; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_⟩
    · simp [setW]
    · simp [setW]
    · intro r h1' h3 h4; simp [h1', h3, h4]
  dsimp only
  rcases (⟨runN hkdf384Prog o 13 s, rfl⟩ : ∃ x, runN hkdf384Prog o 13 s = x) with ⟨s1, hs1⟩
  rw [hs1] at hpre1
  rcases hpre1 with ⟨pc1, hh1, hf1, cs1, ls1, dm1, gp1, ic1, w01, w21, w311, wr1⟩
  have hw20_1 : s1.wregs 20 = lane64Mask := by
    rw [wr1 20 (by decide) (by decide) (by decide) (by decide), hw20]
  have h2 := hpre2 s1 pc1 hh1 hf1 (ls1 ▸ hls) hw20_1 w311
  rcases (⟨runN hkdf384Prog o 11 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 11 s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at h2
  rcases h2 with ⟨pc2, hh2, hf2, cs2, ls2, dm2, gp2, ic2, w12, w32, wr2⟩
  have hw19_2 : s2.wregs 19 = carry64MaskVal := by
    rw [wr2 19 (by decide) (by decide) (by decide), wr1 19 (by decide) (by decide) (by decide) (by decide), hw19]
  have hx23_2 : s2.gprs 23 = 0x2F#32 := by rw [gp2, gp1, hx23]
  have h3 := sec_add64_spec o s2 744 s1.callStack pc2 hh2 hf2 cs2 (by decide)
    (loopEndOutside_mono (ls2 ▸ ls1 ▸ hls) (by decide) (by decide)) hw19_2 hx23_2
  rcases h3 with ⟨pc3, hh3, hf3, cs3, ls3, dm3, ic3, sum3, w313, gp3, wr3⟩
  have htot : runN hkdf384Prog o 109 s = runN hkdf384Prog o 85 s2 := by
    rw [show (109 : Nat) = 13 + (11 + 85) by decide, runN_add, hs1, runN_add, hs2]
  rw [htot]
  refine ⟨pc3, hh3, hf3, cs3.trans cs1, ls3.trans (ls2.trans ls1), dm3.trans (dm2.trans dm1), by omega, ?_, w313,
    fun r hr => by rw [gp3 r hr, gp2, gp1],
    fun r h0 h1' h2' h3' h4' h5' h6' h7' h10' h11' h31' => by
      rw [wr3 r h0 h1' h2' h3' h4' h5' h6' h7' h10' h11' h31', wr2 r h1' h3' h4', wr1 r h0 h2' h4' h31']⟩
  · have hw02 : s2.wregs 0 = s1.wregs 0 := wr2 0 (by decide) (by decide) (by decide)
    have hw22 : s2.wregs 2 = s1.wregs 2 := wr2 2 (by decide) (by decide) (by decide)
    rw [sum3, hw02, hw22, w01, w21, w12, w32,
        wr1 1 (by decide) (by decide) (by decide) (by decide),
        wr1 16 (by decide) (by decide) (by decide) (by decide),
        wr1 12 (by decide) (by decide) (by decide) (by decide),
        wr1 17 (by decide) (by decide) (by decide) (by decide),
        wr1 30 (by decide) (by decide) (by decide) (by decide),
        wr1 11 (by decide) (by decide) (by decide) (by decide)]

private theorem round_chunk4 (o : Oracles) (s : State)
    (hpc : s.pc = 744) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 491 793)
    (hw19 : s.wregs 19 = carry64MaskVal) (hw20 : s.wregs 20 = lane64Mask)
    (hx23 : s.gprs 23 = 0x2F#32) :
    let s' := runN hkdf384Prog o 94 s
    let p1 := s.wregs 0 ^^^ s.wregs 1
    s'.pc = 753 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.insnCnt = s.insnCnt + 94 ∧
    s'.wregs 0 ^^^ s'.wregs 1 =
      vecAdd64 p1 (packLanes64 (getLane64 p1 1) (getLane64 p1 0) 0#64 (getLane64 (s.wregs 18) 0)) ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ≠ 20 → s'.gprs r = s.gprs r) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 →
                   r ≠ 10 → r ≠ 11 → r ≠ 27 → r ≠ 30 → r ≠ 31 → s'.wregs r = s.wregs r) := by
  have hpre :
      let s1 := runN hkdf384Prog o 9 s
      s1.pc = pc_sec_add64 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 753 :: s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.gprs = s.gprs ∧ s1.insnCnt = s.insnCnt + 9 ∧
      s1.wregs 0 = s.wregs 0 ∧ s1.wregs 1 = s.wregs 1 ∧
      s1.wregs 2 = (((lane64Mask &&& (s.wregs 0 >>> 64)) ||| ((lane64Mask &&& s.wregs 0) <<< 64)) ||| (s.wregs 18 <<< 192)) ∧
      s1.wregs 3 = ((lane64Mask &&& (s.wregs 1 >>> 64)) ||| ((lane64Mask &&& s.wregs 1) <<< 64)) ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 27 → r ≠ 30 → r ≠ 31 → s1.wregs r = s.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnAnd hhalt hfault (by rw [hpc]; exact hkdf384Prog_744)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc, hw20]; simp only [Nat.reduceAdd]
    sstep step_bnAnd hkdf384Prog_745 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 2 by decide), hw20]
    sstep step_bnOr hkdf384Prog_746 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 27 by decide)]
    sstep step_bnOr hkdf384Prog_747 hls
    simp only [setW_self,
               setW_ne _ _ _ _ (show (18 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (18 : RegIdx) ≠ 27 by decide)]
    sstep step_bnXor hkdf384Prog_748 hls
    sstep step_bnAnd hkdf384Prog_749 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 27 by decide), hw20]
    sstep step_bnAnd hkdf384Prog_750 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 3 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 3 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 27 by decide), hw20]
    sstep step_bnOr hkdf384Prog_751 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (3 : RegIdx) ≠ 30 by decide)]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_752)]
    rotate_left
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    rw [runN_zero]; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · intro r h2 h3 h27 h30 h31; simp [h2, h3, h27, h30, h31]
  dsimp only
  rcases (⟨runN hkdf384Prog o 9 s, rfl⟩ : ∃ x, runN hkdf384Prog o 9 s = x) with ⟨s1, hs1⟩
  rw [hs1] at hpre
  rcases hpre with ⟨pc1, hh1, hf1, cs1, ls1, dm1, gp1, ic1, w01, w11, w21, w31, wr1⟩
  have hw19_1 : s1.wregs 19 = carry64MaskVal := by
    rw [wr1 19 (by decide) (by decide) (by decide) (by decide) (by decide), hw19]
  have h2 := sec_add64_spec o s1 753 s.callStack pc1 hh1 hf1 cs1 (by decide)
    (loopEndOutside_mono (ls1 ▸ hls) (by decide) (by decide)) hw19_1 (gp1 ▸ hx23)
  rcases h2 with ⟨pc2, hh2, hf2, cs2, ls2, dm2, ic2, sum2, w312, gp2, wr2⟩
  have htot : runN hkdf384Prog o 94 s = runN hkdf384Prog o 85 s1 := by
    rw [show (94 : Nat) = 9 + 85 by decide, runN_add, hs1]
  rw [htot]
  refine ⟨pc2, hh2, hf2, cs2, ls2.trans ls1, dm2.trans dm1, by omega, ?_, w312,
    fun r hr => by rw [gp2 r hr, gp1],
    fun r h0 h1' h2' h3' h4' h5' h6' h7' h10' h11' h27' h30' h31' => by
      rw [wr2 r h0 h1' h2' h3' h4' h5' h6' h7' h10' h11' h31', wr1 r h2' h3' h27' h30' h31']⟩
  · rw [sum2, w01, w11, w21, w31, pass2_pack_alg]

private theorem round_chunk5 (o : Oracles) (s : State)
    (hpc : s.pc = 753) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 491 793)
    (hw19 : s.wregs 19 = carry64MaskVal) (hw20 : s.wregs 20 = lane64Mask) (hw31 : s.wregs 31 = 0#256)
    (hx23 : s.gprs 23 = 0x2F#32) :
    let s' := runN hkdf384Prog o 99 s
    let p2 := s.wregs 0 ^^^ s.wregs 1
    s'.pc = 767 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.insnCnt = s.insnCnt + 99 ∧
    s'.wregs 0 ^^^ s'.wregs 1 =
      vecAdd64 (packLanes64 (getLane64 p2 0) (getLane64 p2 0) (getLane64 p2 1) (getLane64 p2 1))
               (packLanes64 (getLane64 p2 2) (getLane64 p2 3) (getLane64 p2 2) (getLane64 p2 3)) ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ≠ 20 → s'.gprs r = s.gprs r) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 →
                   r ≠ 10 → r ≠ 11 → r ≠ 27 → r ≠ 30 → r ≠ 31 → s'.wregs r = s.wregs r) := by
  have hpre :
      let s1 := runN hkdf384Prog o 14 s
      let p2_0 := s.wregs 0
      let p2_1 := s.wregs 1
      s1.pc = pc_sec_add64 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 767 :: s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.gprs = s.gprs ∧ s1.insnCnt = s.insnCnt + 14 ∧
      s1.wregs 0 = (((p2_0 &&& lane64Mask) ||| ((p2_0 &&& (lane64Mask <<< 64)) <<< 64)) |||
                    (((p2_0 &&& lane64Mask) ||| ((p2_0 &&& (lane64Mask <<< 64)) <<< 64)) <<< 64)) ∧
      s1.wregs 1 = (((p2_1 &&& lane64Mask) ||| ((p2_1 &&& (lane64Mask <<< 64)) <<< 64)) |||
                    (((p2_1 &&& lane64Mask) ||| ((p2_1 &&& (lane64Mask <<< 64)) <<< 64)) <<< 64)) ∧
      s1.wregs 2 = (bnRshiOp 0#256 p2_0 128 ||| (bnRshiOp 0#256 p2_0 128 <<< 128)) ∧
      s1.wregs 3 = (bnRshiOp 0#256 p2_1 128 ||| (bnRshiOp 0#256 p2_1 128 <<< 128)) ∧
      (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 27 → r ≠ 30 → r ≠ 31 → s1.wregs r = s.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnRshi hhalt hfault (by rw [hpc]; exact hkdf384Prog_753)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc, hw31]; simp only [Nat.reduceAdd]
    sstep step_bnOr hkdf384Prog_754 hls
    simp only [setW_self]
    sstep step_bnAnd hkdf384Prog_755 hls
    simp only [setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide), hw20]
    sstep step_bnAnd hkdf384Prog_756 hls
    simp only [setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide), hw20]
    sstep step_bnOr hkdf384Prog_757 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 0 by decide)]
    sstep step_bnOr hkdf384Prog_758 hls
    simp only [setW_self]
    sstep step_bnXor hkdf384Prog_759 hls
    sstep step_bnRshi hkdf384Prog_760 hls
    simp only [setW_self, BitVec.xor_self,
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 2 by decide)]
    sstep step_bnOr hkdf384Prog_761 hls
    simp only [setW_self]
    sstep step_bnAnd hkdf384Prog_762 hls
    simp only [setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 3 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 3 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide), hw20]
    sstep step_bnAnd hkdf384Prog_763 hls
    simp only [setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 30 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 3 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 30 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 3 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide), hw20]
    sstep step_bnOr hkdf384Prog_764 hls
    simp only [setW_self, setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 1 by decide)]
    sstep step_bnOr hkdf384Prog_765 hls
    simp only [setW_self]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_766)]
    rotate_left
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    rw [runN_zero]; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · intro r h0 h1 h2 h3 h27 h30 h31; simp [h0, h1, h2, h3, h27, h30, h31]
  dsimp only
  rcases (⟨runN hkdf384Prog o 14 s, rfl⟩ : ∃ x, runN hkdf384Prog o 14 s = x) with ⟨s1, hs1⟩
  rw [hs1] at hpre
  rcases hpre with ⟨pc1, hh1, hf1, cs1, ls1, dm1, gp1, ic1, w01, w11, w21, w31, wr1⟩
  have hw19_1 : s1.wregs 19 = carry64MaskVal := by
    rw [wr1 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw19]
  have h2 := sec_add64_spec o s1 767 s.callStack pc1 hh1 hf1 cs1 (by decide)
    (loopEndOutside_mono (ls1 ▸ hls) (by decide) (by decide)) hw19_1 (gp1 ▸ hx23)
  rcases h2 with ⟨pc2, hh2, hf2, cs2, ls2, dm2, ic2, sum2, w312, gp2, wr2⟩
  have htot : runN hkdf384Prog o 99 s = runN hkdf384Prog o 85 s1 := by
    rw [show (99 : Nat) = 14 + 85 by decide, runN_add, hs1]
  rw [htot]
  refine ⟨pc2, hh2, hf2, cs2, ls2.trans ls1, dm2.trans dm1, by omega, ?_, w312,
    fun r hr => by rw [gp2 r hr, gp1],
    fun r h0 h1' h2' h3' h4' h5' h6' h7' h10' h11' h27' h30' h31' => by
      rw [wr2 r h0 h1' h2' h3' h4' h5' h6' h7' h10' h11' h31', wr1 r h0 h1' h2' h3' h27' h30' h31']⟩
  · have hp3 := pass3_pack_alg (s.wregs 0) (s.wregs 1)
    rw [sum2, w01, w11, w21, w31, hp3.1, hp3.2]

private theorem round_chunk6 (o : Oracles) (s : State)
    (hpc : s.pc = 767) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 491 793)
    (hw31 : s.wregs 31 = 0#256) :
    let s' := runN hkdf384Prog o 14 s
    s'.pc = 781 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.gprs = s.gprs ∧ s'.insnCnt = s.insnCnt + 14 ∧
    s'.wregs 8 = bnRshiOp (s.wregs 8) (s.wregs 8) 7 ^^^ ((s.wregs 0 ^^^ (s.wregs 0 >>> 128)) <<< 128) ∧
    s'.wregs 9 = bnRshiOp (s.wregs 9) (s.wregs 9) 7 ^^^ ((s.wregs 1 ^^^ (s.wregs 1 >>> 128)) <<< 128) ∧
    s'.wregs 25 = bnRshiOp (s.wregs 0) (s.wregs 25) 64 ∧
    s'.wregs 26 = bnRshiOp (bnRshiOp 0#256 (s.wregs 0) 64) (s.wregs 26) 64 ∧
    s'.wregs 16 = bnRshiOp (s.wregs 1) (s.wregs 16) 64 ∧
    s'.wregs 17 = bnRshiOp (bnRshiOp 0#256 (s.wregs 1) 64) (s.wregs 17) 64 ∧
    s'.wregs 18 = bnRshiOp 0#256 (s.wregs 18) 64 ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 8 → r ≠ 9 → r ≠ 16 → r ≠ 17 → r ≠ 18 →
                   r ≠ 25 → r ≠ 26 → r ≠ 27 → r ≠ 30 → r ≠ 31 → s'.wregs r = s.wregs r) := by
  dsimp only
  rw [runN_succ, step_bnRshi hhalt hfault (by rw [hpc]; exact hkdf384Prog_767)
      (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  sstep step_bnXor hkdf384Prog_768 hls
  simp only [setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 8 by decide)]
  sstep step_bnXor hkdf384Prog_769 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (8 : RegIdx) ≠ 27 by decide)]
  sstep step_bnRshi hkdf384Prog_770 hls
  simp only [setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 8 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 27 by decide),
             setW_ne _ _ _ _ (show (25 : RegIdx) ≠ 8 by decide),
             setW_ne _ _ _ _ (show (25 : RegIdx) ≠ 27 by decide)]
  sstep step_bnRshi hkdf384Prog_771 hls
  simp only [setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 25 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 8 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 27 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 25 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 8 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 27 by decide), hw31]
  sstep step_bnRshi hkdf384Prog_772 hls
  simp only [setW_self,
             setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 25 by decide),
             setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 8 by decide),
             setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 27 by decide)]
  sstep step_bnRshi hkdf384Prog_773 hls
  simp only [setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 26 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 25 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 8 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 27 by decide),
             setW_ne _ _ _ _ (show (18 : RegIdx) ≠ 26 by decide),
             setW_ne _ _ _ _ (show (18 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (18 : RegIdx) ≠ 25 by decide),
             setW_ne _ _ _ _ (show (18 : RegIdx) ≠ 8 by decide),
             setW_ne _ _ _ _ (show (18 : RegIdx) ≠ 27 by decide), hw31]
  sstep step_bnXor hkdf384Prog_774 hls
  sstep step_bnRshi hkdf384Prog_775 hls
  simp only [setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 18 by decide),
             setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 26 by decide),
             setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 25 by decide),
             setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 8 by decide),
             setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 27 by decide)]
  sstep step_bnXor hkdf384Prog_776 hls
  simp only [setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 9 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 18 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 26 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 25 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 8 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 27 by decide)]
  sstep step_bnXor hkdf384Prog_777 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 30 by decide)]
  sstep step_bnRshi hkdf384Prog_778 hls
  simp only [setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 9 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 30 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 18 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 26 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 25 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 8 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 27 by decide),
             setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 9 by decide),
             setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 30 by decide),
             setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 18 by decide),
             setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 26 by decide),
             setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 25 by decide),
             setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 8 by decide),
             setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 27 by decide)]
  sstep step_bnRshi hkdf384Prog_779 hls
  simp only [setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 16 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 9 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 30 by decide),
             setW_self, BitVec.xor_self,
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 16 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 9 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 30 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 18 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 26 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 25 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 8 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 27 by decide)]
  sstep step_bnRshi hkdf384Prog_780 hls
  simp only [setW_self,
             setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 1 by decide),
             setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 16 by decide),
             setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 9 by decide),
             setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 30 by decide),
             setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 18 by decide),
             setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 26 by decide),
             setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 25 by decide),
             setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 8 by decide),
             setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 27 by decide)]
  rw [runN_zero]; dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [setW]
  · simp [setW]
  · simp [setW]
  · simp [setW]
  · simp [setW]
  · simp [setW]
  · simp [setW]
  · simp [setW]
  · intro r h0 h1 h8 h9 h16 h17 h18 h25 h26 h27 h30 h31
    simp [h0, h1, h8, h9, h16, h17, h18, h25, h26, h27, h30, h31]

-- ============================================================================
-- Chunk 7b (pc 784..794, 11 insns): shift sliding W-window + inner loop end
-- ============================================================================

private theorem ite_pos {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]
private theorem ite_neg {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

private theorem round_shift_w (o : Oracles) (s : State) (iters : Nat) (lsRest : List LoopFrame)
    (hpc : s.pc = 784) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : s.loopStack = { startPc := 683, endPc := 794, itersLeft := iters } :: lsRest)
    (hiters : iters ≥ 1)
    (hw20 : s.wregs 20 = lane64Mask) :
    let s' := runN hkdf384Prog o 11 s
    s'.pc = (if iters > 1 then 683 else 795) ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    s'.loopStack = (if iters > 1 then { startPc := 683, endPc := 794, itersLeft := iters - 1 } :: lsRest else lsRest) ∧
    s'.dmem = s.dmem ∧ s'.gprs = s.gprs ∧ s'.insnCnt = s.insnCnt + 11 ∧
    s'.wregs 21 = bnRshiOp (s.wregs 22) (s.wregs 21) 64 ∧
    s'.wregs 22 = bnRshiOp (s.wregs 23) (s.wregs 22) 64 ∧
    s'.wregs 23 = bnRshiOp (s.wregs 24) (s.wregs 23) 64 ∧
    s'.wregs 24 = bnRshiOp (s.wregs 0 &&& lane64Mask) (s.wregs 24) 64 ∧
    s'.wregs 12 = bnRshiOp (s.wregs 13) (s.wregs 12) 64 ∧
    s'.wregs 13 = bnRshiOp (s.wregs 14) (s.wregs 13) 64 ∧
    s'.wregs 14 = bnRshiOp (s.wregs 15) (s.wregs 14) 64 ∧
    s'.wregs 15 = bnRshiOp (s.wregs 1 &&& lane64Mask) (s.wregs 15) 64 ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 →
                   r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → r ≠ 31 → s'.wregs r = s.wregs r) := by
  have hout : LoopEndOutside s.loopStack 491 793 := by
    rw [hls]; dsimp only [LoopEndOutside]; exact Or.inr (by omega)
  dsimp only
  rw [runN_succ, step_bnAnd hhalt hfault (by rw [hpc]; exact hkdf384Prog_784)
      (loopEndNe_of_outside hout (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc, hw20]; simp only [BitVec.shiftLeft_zero, Nat.reduceAdd]
  sstep step_bnRshi hkdf384Prog_785 hout
  simp only [setW_ne _ _ _ _ (show (22 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (21 : RegIdx) ≠ 0 by decide)]
  sstep step_bnRshi hkdf384Prog_786 hout
  simp only [setW_ne _ _ _ _ (show (23 : RegIdx) ≠ 21 by decide),
             setW_ne _ _ _ _ (show (23 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (22 : RegIdx) ≠ 21 by decide),
             setW_ne _ _ _ _ (show (22 : RegIdx) ≠ 0 by decide)]
  sstep step_bnRshi hkdf384Prog_787 hout
  simp only [setW_ne _ _ _ _ (show (24 : RegIdx) ≠ 22 by decide),
             setW_ne _ _ _ _ (show (24 : RegIdx) ≠ 21 by decide),
             setW_ne _ _ _ _ (show (24 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (23 : RegIdx) ≠ 22 by decide),
             setW_ne _ _ _ _ (show (23 : RegIdx) ≠ 21 by decide),
             setW_ne _ _ _ _ (show (23 : RegIdx) ≠ 0 by decide)]
  sstep step_bnRshi hkdf384Prog_788 hout
  simp only [setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 23 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 22 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 21 by decide), setW_self,
             setW_ne _ _ _ _ (show (24 : RegIdx) ≠ 23 by decide),
             setW_ne _ _ _ _ (show (24 : RegIdx) ≠ 22 by decide),
             setW_ne _ _ _ _ (show (24 : RegIdx) ≠ 21 by decide),
             setW_ne _ _ _ _ (show (24 : RegIdx) ≠ 0 by decide)]
  sstep step_bnXor hkdf384Prog_789 hout
  sstep step_bnAnd hkdf384Prog_790 hout
  simp only [setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 24 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 23 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 22 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 21 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 24 by decide),
             setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 23 by decide),
             setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 22 by decide),
             setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 21 by decide),
             setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide), hw20]
  sstep step_bnRshi hkdf384Prog_791 hout
  simp only [setW_ne _ _ _ _ (show (13 : RegIdx) ≠ 1 by decide),
             setW_ne _ _ _ _ (show (13 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (13 : RegIdx) ≠ 24 by decide),
             setW_ne _ _ _ _ (show (13 : RegIdx) ≠ 23 by decide),
             setW_ne _ _ _ _ (show (13 : RegIdx) ≠ 22 by decide),
             setW_ne _ _ _ _ (show (13 : RegIdx) ≠ 21 by decide),
             setW_ne _ _ _ _ (show (13 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 1 by decide),
             setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 24 by decide),
             setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 23 by decide),
             setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 22 by decide),
             setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 21 by decide),
             setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 0 by decide)]
  sstep step_bnRshi hkdf384Prog_792 hout
  simp only [setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 12 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 1 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 24 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 23 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 22 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 21 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (13 : RegIdx) ≠ 12 by decide),
             setW_ne _ _ _ _ (show (13 : RegIdx) ≠ 1 by decide),
             setW_ne _ _ _ _ (show (13 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (13 : RegIdx) ≠ 24 by decide),
             setW_ne _ _ _ _ (show (13 : RegIdx) ≠ 23 by decide),
             setW_ne _ _ _ _ (show (13 : RegIdx) ≠ 22 by decide),
             setW_ne _ _ _ _ (show (13 : RegIdx) ≠ 21 by decide),
             setW_ne _ _ _ _ (show (13 : RegIdx) ≠ 0 by decide)]
  sstep step_bnRshi hkdf384Prog_793 hout
  simp only [setW_ne _ _ _ _ (show (15 : RegIdx) ≠ 13 by decide),
             setW_ne _ _ _ _ (show (15 : RegIdx) ≠ 12 by decide),
             setW_ne _ _ _ _ (show (15 : RegIdx) ≠ 1 by decide),
             setW_ne _ _ _ _ (show (15 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (15 : RegIdx) ≠ 24 by decide),
             setW_ne _ _ _ _ (show (15 : RegIdx) ≠ 23 by decide),
             setW_ne _ _ _ _ (show (15 : RegIdx) ≠ 22 by decide),
             setW_ne _ _ _ _ (show (15 : RegIdx) ≠ 21 by decide),
             setW_ne _ _ _ _ (show (15 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 13 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 12 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 1 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 24 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 23 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 22 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 21 by decide),
             setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 0 by decide)]
  by_cases hgt : iters > 1
  · rw [runN_succ, step_bnRshi_loopEnd_gt1 (hp := hkdf384Prog_794) (f := { startPc := 683, endPc := 794, itersLeft := iters }) (rest := lsRest)]
    rotate_left
    · rfl
    · rfl
    · exact hls
    · rfl
    · exact hgt
    rw [runN_zero]; dsimp only; rw [ite_pos hgt, ite_pos hgt]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · intro r h0 h1 h12 h13 h14 h15 h21 h22 h23 h24 h31
      simp [h0, h1, h12, h13, h14, h15, h21, h22, h23, h24, h31]
  · have heq : iters = 1 := by omega
    rw [runN_succ, step_bnRshi_loopEnd_eq1 (hp := hkdf384Prog_794) (f := { startPc := 683, endPc := 794, itersLeft := iters }) (rest := lsRest)]
    rotate_left
    · rfl
    · rfl
    · exact hls
    · rfl
    · exact heq
    rw [runN_zero]; dsimp only; rw [ite_neg hgt, ite_neg hgt]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · intro r h0 h1 h12 h13 h14 h15 h21 h22 h23 h24 h31
      simp [h0, h1, h12, h13, h14, h15, h21, h22, h23, h24, h31]

private theorem getLane64_zeroExtend256 (x : Word64) :
    getLane64 (x.zeroExtend 256) 0 = x := by
  unfold getLane64; bv_decide

private theorem windowMatches384_shift (W : Nat → Word64) (t : Nat) (s s' : State)
    (hwin : WindowMatches384 W t s)
    (w0n w1n : Word256)
    (hw21 : s'.wregs 21 = bnRshiOp (s.wregs 22) (s.wregs 21) 64)
    (hw22 : s'.wregs 22 = bnRshiOp (s.wregs 23) (s.wregs 22) 64)
    (hw23 : s'.wregs 23 = bnRshiOp (s.wregs 24) (s.wregs 23) 64)
    (hw24 : s'.wregs 24 = bnRshiOp (w0n &&& lane64Mask) (s.wregs 24) 64)
    (hw12 : s'.wregs 12 = bnRshiOp (s.wregs 13) (s.wregs 12) 64)
    (hw13 : s'.wregs 13 = bnRshiOp (s.wregs 14) (s.wregs 13) 64)
    (hw14 : s'.wregs 14 = bnRshiOp (s.wregs 15) (s.wregs 14) 64)
    (hw15 : s'.wregs 15 = bnRshiOp (w1n &&& lane64Mask) (s.wregs 15) 64)
    (hlast : t + 16 < 80 → getLane64 (w0n ^^^ w1n) 0 = W (t + 16)) :
    WindowMatches384 W (t + 1) s' := by
  intro k hk htk
  have hsh : ∀ a0 a1 b0 b1 : Word256, ∀ j : Nat, j < 4 →
      getLane64 (bnRshiOp b0 a0 64 ^^^ bnRshiOp b1 a1 64) j =
      if j < 3 then getLane64 (a0 ^^^ a1) (j + 1) else getLane64 (b0 ^^^ b1) 0 := by
    intro a0 a1 b0 b1 j hj
    have h := window_shift_lanes a0 a1 b0 b1
    by_cases h0 : j = 0
    · subst h0; exact h.1
    · by_cases h1 : j = 1
      · subst h1; exact h.2.1
      · by_cases h2 : j = 2
        · subst h2; exact h.2.2.1
        · have h3 : j = 3 := by omega
          subst h3; exact h.2.2.2
  have hmx : (w0n &&& lane64Mask) ^^^ (w1n &&& lane64Mask) = (w0n ^^^ w1n) &&& lane64Mask := by bv_decide
  by_cases c1 : k < 4
  · have hstep := hsh (s.wregs 21) (s.wregs 12) (s.wregs 22) (s.wregs 13) k c1
    have hw := hwin (k + 1) (by omega) (by omega)
    unfold winLane384 at hw ⊢
    rw [ite_pos c1, hw21, hw12, hstep]
    by_cases c1a : k < 3
    · rw [ite_pos c1a]; rw [ite_pos (by omega : k + 1 < 4)] at hw; rwa [show t + 1 + k = t + (k + 1) by omega]
    · rw [ite_neg c1a]; rw [ite_neg (by omega : ¬ k + 1 < 4), ite_pos (by omega : k + 1 < 8), show k + 1 - 4 = 0 by omega] at hw
      rwa [show t + 1 + k = t + (k + 1) by omega]
  · by_cases c2 : k < 8
    · have hstep := hsh (s.wregs 22) (s.wregs 13) (s.wregs 23) (s.wregs 14) (k - 4) (by omega)
      have hw := hwin (k + 1) (by omega) (by omega)
      unfold winLane384 at hw ⊢
      rw [ite_neg c1, ite_pos c2, hw22, hw13, hstep]
      by_cases c2a : k - 4 < 3
      · rw [ite_pos c2a]; rw [ite_neg (by omega : ¬ k + 1 < 4), ite_pos (by omega : k + 1 < 8), show k + 1 - 4 = k - 4 + 1 by omega] at hw
        rwa [show t + 1 + k = t + (k + 1) by omega]
      · rw [ite_neg c2a]; rw [ite_neg (by omega : ¬ k + 1 < 4), ite_neg (by omega : ¬ k + 1 < 8), ite_pos (by omega : k + 1 < 12), show k + 1 - 8 = 0 by omega] at hw
        rwa [show t + 1 + k = t + (k + 1) by omega]
    · by_cases c3 : k < 12
      · have hstep := hsh (s.wregs 23) (s.wregs 14) (s.wregs 24) (s.wregs 15) (k - 8) (by omega)
        have hw := hwin (k + 1) (by omega) (by omega)
        unfold winLane384 at hw ⊢
        rw [ite_neg c1, ite_neg c2, ite_pos c3, hw23, hw14, hstep]
        by_cases c3a : k - 8 < 3
        · rw [ite_pos c3a]; rw [ite_neg (by omega : ¬ k + 1 < 4), ite_neg (by omega : ¬ k + 1 < 8), ite_pos (by omega : k + 1 < 12), show k + 1 - 8 = k - 8 + 1 by omega] at hw
          rwa [show t + 1 + k = t + (k + 1) by omega]
        · rw [ite_neg c3a]; rw [ite_neg (by omega : ¬ k + 1 < 4), ite_neg (by omega : ¬ k + 1 < 8), ite_neg (by omega : ¬ k + 1 < 12), show k + 1 - 12 = 0 by omega] at hw
          rwa [show t + 1 + k = t + (k + 1) by omega]
      · have hstep := hsh (s.wregs 24) (s.wregs 15) (w0n &&& lane64Mask) (w1n &&& lane64Mask) (k - 12) (by omega)
        unfold winLane384
        rw [ite_neg c1, ite_neg c2, ite_neg c3, hw24, hw15, hstep]
        by_cases c4a : k - 12 < 3
        · have hw := hwin (k + 1) (by omega) (by omega)
          unfold winLane384 at hw
          rw [ite_pos c4a]
          rw [ite_neg (by omega : ¬ k + 1 < 4), ite_neg (by omega : ¬ k + 1 < 8), ite_neg (by omega : ¬ k + 1 < 12), show k + 1 - 12 = k - 12 + 1 by omega] at hw
          rwa [show t + 1 + k = t + (k + 1) by omega]
        · rw [ite_neg c4a, hmx, getLane64_and_lane64Mask, show t + 1 + k = t + 16 by omega]
          exact hlast (by omega)

-- ============================================================================
-- Complete 1-round Hoare specification (`pc 683..794`, 654 or 433 insns)
-- ============================================================================

private theorem round_body_421 (o : Oracles) (s : State)
    (W : Nat → Word64) (st : Sha384State) (t iters : Nat) (lsRest : List LoopFrame)
    (ht : t < 80)
    (hpc : s.pc = 683) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : s.loopStack = { startPc := 683, endPc := 794, itersLeft := iters } :: lsRest)
    (hw19 : s.wregs 19 = carry64MaskVal)
    (hw20 : s.wregs 20 = lane64Mask)
    (hx23 : s.gprs 23 = 0x2F#32)
    (hx28 : s.gprs 28 = BitVec.ofNat 32 (64 - t))
    (hchk : s.wregs 8 = s.wregs 9)
    (hefgh : s.wregs 25 ^^^ s.wregs 16 = packSha384Efgh st)
    (habcd : s.wregs 26 ^^^ s.wregs 17 = packSha384Abcd st)
    (hwin : WindowMatches384 W t s) :
    let kt := getLane64 (s.wregs 18) 0
    let st' := sha384Round st kt (W t)
    let s6 := runN hkdf384Prog o 421 s
    s6.pc = 781 ∧ s6.halted = false ∧ s6.faulted = false ∧
    s6.callStack = s.callStack ∧ s6.loopStack = s.loopStack ∧
    s6.dmem = s.dmem ∧ s6.insnCnt = s.insnCnt + 421 ∧
    s6.wregs 8 = s6.wregs 9 ∧
    s6.wregs 19 = carry64MaskVal ∧
    s6.wregs 20 = lane64Mask ∧
    s6.wregs 31 = 0#256 ∧
    s6.wregs 18 = bnRshiOp 0#256 (s.wregs 18) 64 ∧
    s6.wregs 25 ^^^ s6.wregs 16 = packSha384Efgh st' ∧
    s6.wregs 26 ^^^ s6.wregs 17 = packSha384Abcd st' ∧
    s6.gprs 23 = 0x2F#32 ∧
    s6.gprs 28 = BitVec.ofNat 32 (64 - t) ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 20 → s6.gprs r = s.gprs r) ∧
    (∀ r : RegIdx, r ∈ ([12, 13, 14, 15, 21, 22, 23, 24] : List RegIdx) → s6.wregs r = s.wregs r) := by
  have hout : LoopEndOutside s.loopStack 491 793 := by rw [hls]; dsimp only [LoopEndOutside]; exact Or.inr (by omega)
  dsimp only
  have hc1 := round_chunk1 o s hpc hhalt hfault hout hw20
  rcases (⟨runN hkdf384Prog o 50 s, rfl⟩ : ∃ x, runN hkdf384Prog o 50 s = x) with ⟨s1, hs1⟩
  rw [hs1] at hc1
  rcases hc1 with ⟨pc1, hh1, hf1, cs1, ls1, dm1, ic1, w281, w111, ch1, ch0m, ch1m, w311, gp1, wr1⟩
  have hw20_1 : s1.wregs 20 = lane64Mask := by
    rw [wr1 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw20]
  have hc2 := round_chunk2 o s1 pc1 hh1 hf1 (ls1 ▸ hout) hw20_1
  rcases (⟨runN hkdf384Prog o 55 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 55 s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at hc2
  rcases hc2 with ⟨pc2, hh2, hf2, cs2, ls2, dm2, ic2, w272, w302, w292, w112, mj2, mj0m, mj1m, w312, gp2, wr2⟩
  have hw19_2 : s2.wregs 19 = carry64MaskVal := by
    rw [wr2 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        wr1 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw19]
  have hw20_2 : s2.wregs 20 = lane64Mask := by
    rw [wr2 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw20_1]
  have hx23_2 : s2.gprs 23 = 0x2F#32 := by rw [gp2 23 (by decide), gp1 23 (by decide), hx23]
  have hc3 := round_chunk3 o s2 pc2 hh2 hf2 (ls2 ▸ ls1 ▸ hout) hw19_2 hw20_2 w312 hx23_2
  rcases (⟨runN hkdf384Prog o 109 s2, rfl⟩ : ∃ x, runN hkdf384Prog o 109 s2 = x) with ⟨s3, hs3⟩
  rw [hs3] at hc3
  rcases hc3 with ⟨pc3, hh3, hf3, cs3, ls3, dm3, ic3, sum3, w313, gp3, wr3⟩
  have hw19_3 : s3.wregs 19 = carry64MaskVal := by
    rw [wr3 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw19_2]
  have hw20_3 : s3.wregs 20 = lane64Mask := by
    rw [wr3 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw20_2]
  have hx23_3 : s3.gprs 23 = 0x2F#32 := by rw [gp3 23 (by decide), hx23_2]
  have hc4 := round_chunk4 o s3 pc3 hh3 hf3 (ls3 ▸ ls2 ▸ ls1 ▸ hout) hw19_3 hw20_3 hx23_3
  rcases (⟨runN hkdf384Prog o 94 s3, rfl⟩ : ∃ x, runN hkdf384Prog o 94 s3 = x) with ⟨s4, hs4⟩
  rw [hs4] at hc4
  rcases hc4 with ⟨pc4, hh4, hf4, cs4, ls4, dm4, ic4, sum4, w314, gp4, wr4⟩
  have hw19_4 : s4.wregs 19 = carry64MaskVal := by
    rw [wr4 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw19_3]
  have hw20_4 : s4.wregs 20 = lane64Mask := by
    rw [wr4 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw20_3]
  have hx23_4 : s4.gprs 23 = 0x2F#32 := by rw [gp4 23 (by decide), hx23_3]
  have hc5 := round_chunk5 o s4 pc4 hh4 hf4 (ls4 ▸ ls3 ▸ ls2 ▸ ls1 ▸ hout) hw19_4 hw20_4 w314 hx23_4
  rcases (⟨runN hkdf384Prog o 99 s4, rfl⟩ : ∃ x, runN hkdf384Prog o 99 s4 = x) with ⟨s5, hs5⟩
  rw [hs5] at hc5
  rcases hc5 with ⟨pc5, hh5, hf5, cs5, ls5, dm5, ic5, sum5, w315, gp5, wr5⟩
  have hc6 := round_chunk6 o s5 pc5 hh5 hf5 (ls5 ▸ ls4 ▸ ls3 ▸ ls2 ▸ ls1 ▸ hout) w315
  rcases (⟨runN hkdf384Prog o 14 s5, rfl⟩ : ∃ x, runN hkdf384Prog o 14 s5 = x) with ⟨s6, hs6⟩
  rw [hs6] at hc6
  rcases hc6 with ⟨pc6, hh6, hf6, cs6, ls6, dm6, gp6, ic6, w86, w96, w256, w266, w166, w176, w186, w316, wr6⟩
  have h421 : runN hkdf384Prog o 421 s = s6 := by
    rw [show (421 : Nat) = 50 + (55 + (109 + (94 + (99 + 14)))) by omega,
        runN_add, hs1, runN_add, hs2, runN_add, hs3, runN_add, hs4, runN_add, hs5, hs6]
  rw [h421]
  have hpres_s5 : ∀ r : RegIdx,
      r ∈ ([8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] : List RegIdx) →
      s5.wregs r = s.wregs r := by
    intro r hr
    have hneq : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧
                r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 27 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30 ∧ r ≠ 31 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rcases hneq with ⟨n0,n1,n2,n3,n4,n5,n6,n7,n10,n11,n27,n28,n29,n30,n31⟩
    rw [wr5 r n0 n1 n2 n3 n4 n5 n6 n7 n10 n11 n27 n30 n31,
        wr4 r n0 n1 n2 n3 n4 n5 n6 n7 n10 n11 n27 n30 n31,
        wr3 r n0 n1 n2 n3 n4 n5 n6 n7 n10 n11 n31,
        wr2 r n0 n1 n2 n3 n4 n5 n6 n7 n10 n11 n27 n28 n29 n30 n31,
        wr1 r n0 n1 n2 n3 n4 n5 n6 n7 n10 n11 n27 n28 n29 n30 n31]
  have hpres_s2 : ∀ r : RegIdx,
      r ∈ ([12, 16, 17, 18, 21, 25, 26] : List RegIdx) → s2.wregs r = s.wregs r := by
    intro r hr
    have hneq : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧
                r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 27 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30 ∧ r ≠ 31 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rcases hneq with ⟨n0,n1,n2,n3,n4,n5,n6,n7,n10,n11,n27,n28,n29,n30,n31⟩
    rw [wr2 r n0 n1 n2 n3 n4 n5 n6 n7 n10 n11 n27 n28 n29 n30 n31,
        wr1 r n0 n1 n2 n3 n4 n5 n6 n7 n10 n11 n27 n28 n29 n30 n31]
  have hp3_eq : s5.wregs 0 ^^^ s5.wregs 1 =
      packLanes64 (sha384Round st (getLane64 (s.wregs 18) 0) (W t)).e
                  (sha384Round st (getLane64 (s.wregs 18) 0) (W t)).a
                  (sha384Round st (getLane64 (s.wregs 18) 0) (W t)).e
                  (sha384Round st (getLane64 (s.wregs 18) 0) (W t)).a := by
    have hwt : getLane64 (s.wregs 21 ^^^ s.wregs 12) 0 = W t := by
      have := hwin 0 (by omega) (by omega)
      simpa [winLane384] using this
    have hp1_eq : s3.wregs 0 ^^^ s3.wregs 1 =
        vecAdd64 (packLanes64 st.h (W t) st.d (sha512Maj st.a st.b st.c))
                 (packLanes64 (sha512BigSigma1 st.e) (sha512Ch st.e st.f st.g)
                              (getLane64 (s.wregs 18) 0) (sha512BigSigma0 st.a)) := by
      have hmjl : getLane64 (s2.wregs 0 ^^^ s2.wregs 1) 0 = sha512Maj st.a st.b st.c := by
        rw [mj2, wr1 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            wr1 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            habcd]
        unfold packSha384Abcd; rw [getLane64_packLanes64_3, getLane64_packLanes64_2, getLane64_packLanes64_1, getLane64_zeroExtend256]
      have hchl : getLane64 (s1.wregs 27 ^^^ s1.wregs 30) 0 = sha512Ch st.e st.f st.g := by
        rw [ch1, hefgh]
        unfold packSha384Efgh; rw [getLane64_packLanes64_3, getLane64_packLanes64_2, getLane64_packLanes64_1, getLane64_zeroExtend256]
      have hpp := pass1_pack_alg (s2.wregs 0) (s2.wregs 1) (s.wregs 25) (s.wregs 16)
        (s.wregs 21) (s.wregs 12) (s.wregs 26) (s.wregs 17)
        (s1.wregs 27) (s1.wregs 30) (s1.wregs 28) (s1.wregs 11) (s.wregs 18) (s2.wregs 29) (s2.wregs 11)
        mj0m mj1m ch0m ch1m
      rw [sum3,
          hpres_s2 25 (by decide), hpres_s2 21 (by decide), hpres_s2 26 (by decide),
          hpres_s2 16 (by decide), hpres_s2 12 (by decide), hpres_s2 17 (by decide),
          hpres_s2 18 (by decide), w272, w302, hpp.1, hpp.2]
      rw [hefgh, habcd, hwt, hmjl, hchl, w281, w111, w292, w112,
          wr1 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr1 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      rw [bigSigma1_xor_lane3, bigSigma0_xor_lane3, hefgh, habcd]
      unfold packSha384Efgh packSha384Abcd
      rw [getLane64_packLanes64_0, getLane64_packLanes64_0, getLane64_packLanes64_3, getLane64_packLanes64_3]
    have hw18_3 : s3.wregs 18 = s.wregs 18 := by
      rw [wr3 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hpres_s2 18 (by decide)]
    rw [sum5, sum4, hw18_3, hp1_eq]
    exact sha384_3pass_eq_round st.a st.b st.c st.d st.e st.f st.g st.h (getLane64 (s.wregs 18) 0) (W t)
  have hst6 := state_shift_alg (s5.wregs 0) (s5.wregs 1) (s5.wregs 25) (s5.wregs 16) (s5.wregs 26) (s5.wregs 17)
    st (sha384Round st (getLane64 (s.wregs 18) 0) (W t)).e (sha384Round st (getLane64 (s.wregs 18) 0) (W t)).a
    (by rw [hpres_s5 25 (by decide), hpres_s5 16 (by decide), hefgh])
    (by rw [hpres_s5 26 (by decide), hpres_s5 17 (by decide), habcd])
    hp3_eq
  refine ⟨pc6, hh6, hf6,
    cs6.trans (cs5.trans (cs4.trans (cs3.trans (cs2.trans cs1)))),
    ls6.trans (ls5.trans (ls4.trans (ls3.trans (ls2.trans ls1)))),
    dm6.trans (dm5.trans (dm4.trans (dm3.trans (dm2.trans dm1)))),
    by omega, ?_, ?_, ?_, w316, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w86, w96]
    apply sha384_chk_dup_alg (s5.wregs 8) (s5.wregs 9) (s5.wregs 0) (s5.wregs 1)
    · rw [hpres_s5 8 (by decide), hpres_s5 9 (by decide), hchk]
    · rw [hp3_eq]
      exact ⟨by rw [getLane64_packLanes64_0, getLane64_packLanes64_2],
             by rw [getLane64_packLanes64_1, getLane64_packLanes64_3]⟩
  · rw [wr6 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hpres_s5 19 (by decide), hw19]
  · rw [wr6 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hpres_s5 20 (by decide), hw20]
  · rw [w186, hpres_s5 18 (by decide)]
  · rw [w256, w166, hst6.1]; rfl
  · rw [w266, w176, hst6.2]; rfl
  · rw [gp6, gp5 23 (by decide), hx23_4]
  · rw [gp6, gp5 28 (by decide), gp4 28 (by decide), gp3 28 (by decide), gp2 28 (by decide), gp1 28 (by decide), hx28]
  · intro r h7 h20; rw [gp6, gp5 r h20, gp4 r h20, gp3 r h20, gp2 r h7, gp1 r h7]
  · intro r hr
    have hneq : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 18 ∧
                r ≠ 25 ∧ r ≠ 26 ∧ r ≠ 27 ∧ r ≠ 30 ∧ r ≠ 31 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rcases hneq with ⟨n0,n1,n8,n9,n16,n17,n18,n25,n26,n27,n30,n31⟩
    rw [wr6 r n0 n1 n8 n9 n16 n17 n18 n25 n26 n27 n30 n31]
    exact hpres_s5 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)

private theorem bv32_add_neg1 (n : Nat) :
    BitVec.ofNat 32 (n + 1) + 0xffffffff#32 = BitVec.ofNat 32 n := by
  have h : ∀ x : Word32, (x + 1#32) + 0xffffffff#32 = x := by intro x; bv_decide
  have h1 : BitVec.ofNat 32 (n + 1) = BitVec.ofNat 32 n + 1#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  rw [h1, h]

theorem sha384_round_spec (o : Oracles) (s : State)
    (W : Nat → Word64) (st : Sha384State) (t iters : Nat) (lsRest : List LoopFrame)
    (ht : t < 80)
    (hsched : ∀ j, 16 ≤ j → j < 80 →
      W j = sha512SmallSigma1 (W (j - 2)) + W (j - 7) + sha512SmallSigma0 (W (j - 15)) + W (j - 16))
    (hpc : s.pc = 683) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : s.loopStack = { startPc := 683, endPc := 794, itersLeft := iters } :: lsRest)
    (hiters : iters ≥ 1)
    (hw19 : s.wregs 19 = carry64MaskVal)
    (hw20 : s.wregs 20 = lane64Mask)
    (hx23 : s.gprs 23 = 0x2F#32)
    (hx28 : s.gprs 28 = BitVec.ofNat 32 (64 - t))
    (hchk : s.wregs 8 = s.wregs 9)
    (hefgh : s.wregs 25 ^^^ s.wregs 16 = packSha384Efgh st)
    (habcd : s.wregs 26 ^^^ s.wregs 17 = packSha384Abcd st)
    (hwin : WindowMatches384 W t s) :
    let kt := getLane64 (s.wregs 18) 0
    let st' := sha384Round st kt (W t)
    let s' := runN hkdf384Prog o (roundInsns384 t) s
    s'.pc = (if iters > 1 then 683 else 795) ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    s'.loopStack = (if iters > 1 then { startPc := 683, endPc := 794, itersLeft := iters - 1 } :: lsRest else lsRest) ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + roundInsns384 t ∧
    s'.wregs 8 = s'.wregs 9 ∧
    s'.wregs 19 = carry64MaskVal ∧
    s'.wregs 20 = lane64Mask ∧
    s'.wregs 31 = 0#256 ∧
    s'.wregs 18 = bnRshiOp 0#256 (s.wregs 18) 64 ∧
    s'.wregs 25 ^^^ s'.wregs 16 = packSha384Efgh st' ∧
    s'.wregs 26 ^^^ s'.wregs 17 = packSha384Abcd st' ∧
    WindowMatches384 W (t + 1) s' ∧
    s'.gprs 28 = BitVec.ofNat 32 (64 - (t + 1)) ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 20 → r ≠ 28 → s'.gprs r = s.gprs r) := by
  dsimp only
  have hsteps_gen : roundInsns384 t = 421 + (if t < 64 then 3 + 219 + 11 else 1 + 11) := by
    unfold roundInsns384; split <;> omega
  rw [hsteps_gen, runN_add (a := 421)]
  have hb := round_body_421 o s W st t iters lsRest ht hpc hhalt hfault hls hw19 hw20 hx23 hx28 hchk hefgh habcd hwin
  dsimp only at hb
  generalize hs6_eq : runN hkdf384Prog o 421 s = s6 at hb ⊢
  rcases hb with ⟨pc6, hh6, hf6, cs6, ls6, dm6, ic6, hchk6, hw19_6, hw20_6, w316, hw18_6, hefgh6, habcd6, hx23_6, hx28_6, gp6, hwin6⟩
  have hls6 : s6.loopStack = { startPc := 683, endPc := 794, itersLeft := iters } :: lsRest := ls6.trans hls
  have hout6 : LoopEndOutside s6.loopStack 491 793 := by rw [hls6]; dsimp only [LoopEndOutside]; exact Or.inr (by omega)
  by_cases hlt : t < 64
  · rw [ite_pos hlt]
    rw [runN_add (a := 3 + 219), runN_add (a := 3)]
    have hnz : (BitVec.ofNat 32 (64 - t) == 0#32) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    have hbr :
        let s7 := runN hkdf384Prog o 3 s6
        s7.pc = pc_sha384_expand_w_word ∧ s7.halted = false ∧ s7.faulted = false ∧
        s7.callStack = 784 :: s6.callStack ∧ s7.loopStack = s6.loopStack ∧
        s7.dmem = s6.dmem ∧ s7.wregs = s6.wregs ∧ s7.insnCnt = s6.insnCnt + 3 ∧
        s7.gprs 28 = BitVec.ofNat 32 (64 - (t + 1)) ∧
        (∀ r : RegIdx, r ≠ 28 → s7.gprs r = s6.gprs r) := by
      dsimp only
      rw [runN_succ, step_beq_zero hh6 hf6 (by rw [pc6]; exact hkdf384Prog_781) (by decide) (by decide)
          (loopEndNe_of_outside hout6 (by rw [pc6]; decide) (by rw [pc6]; decide))]
      dsimp only [advanceMai]; rw [pc6, hx28_6, hnz]; simp only [Bool.false_eq_true, ite_false, Nat.reduceAdd]
      rw [runN_succ, step_addi_reg (hp := hkdf384Prog_782)]
      rotate_left
      · rfl
      · rfl
      · decide
      · decide
      · decide
      · dsimp only; exact loopEndNe_of_outside hout6 (by decide) (by decide)
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_jal_call (hp := hkdf384Prog_783)]
      rotate_left
      · rfl
      · rfl
      · dsimp only; decide
      · dsimp only; exact loopEndNe_of_outside hout6 (by decide) (by decide)
      rw [runN_zero]; dsimp only
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_⟩
      · rw [setX_self _ 28 _ (by decide), hx28_6, show 64 - t = (64 - (t + 1)) + 1 by omega]
        exact bv32_add_neg1 (64 - (t + 1))
      · intro r hr; simp [setX, hr]
    dsimp only at hbr
    generalize hs7_eq : runN hkdf384Prog o 3 s6 = s7 at hbr ⊢
    rcases hbr with ⟨pc7, hh7, hf7, cs7, ls7, dm7, wr7, ic7, x287, gp7⟩
    have hexp := sha384_expand_w_word_spec o s7 784 s6.callStack pc7 hh7 hf7 cs7 (by decide)
      (loopEndOutside_mono (ls7 ▸ hout6) (by decide) (by decide))
      (wr7 ▸ hw19_6) (wr7 ▸ hw20_6) (wr7 ▸ w316) (by rw [gp7 23 (by decide), hx23_6])
    dsimp only at hexp
    generalize hs8_eq : runN hkdf384Prog o 219 s7 = s8 at hexp ⊢
    rcases hexp with ⟨pc8, hh8, hf8, cs8, ls8, dm8, ic8, newW8, w318, gp8, wr8⟩
    have hw20_8 : s8.wregs 20 = lane64Mask := by
      rw [wr8 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr7, hw20_6]
    have hsh := round_shift_w o s8 iters lsRest pc8 hh8 hf8 (ls8.trans (ls7.trans hls6)) hiters hw20_8
    dsimp only at hsh
    generalize hs9_eq : runN hkdf384Prog o 11 s8 = s9 at hsh ⊢
    rcases hsh with ⟨pc9, hh9, hf9, cs9, ls9, dm9, gp9, ic9, w219, w229, w239, w249, w129, w139, w149, w159, w319, wr9⟩
    have hpres_s8 : ∀ r : RegIdx,
        r ∈ ([8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] : List RegIdx) →
        s8.wregs r = s6.wregs r := by
      intro r hr
      have hneq : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧
                  r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 27 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30 ∧ r ≠ 31 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rcases hneq with ⟨n0,n1,n2,n3,n4,n5,n6,n7,n10,n11,n27,n28,n29,n30,n31⟩
      rw [wr8 r n0 n1 n2 n3 n4 n5 n6 n7 n10 n11 n27 n28 n29 n30 n31, wr7]
    refine ⟨pc9, hh9, hf9, cs9.trans (cs8.trans cs6), ls9, dm9.trans (dm8.trans (dm7.trans dm6)),
      by omega, ?_, ?_, ?_, w319, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [wr9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hpres_s8 8 (by decide), hpres_s8 9 (by decide), hchk6]
    · rw [wr9 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hpres_s8 19 (by decide), hw19_6]
    · rw [wr9 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hw20_8]
    · rw [wr9 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hpres_s8 18 (by decide), hw18_6]
    · rw [wr9 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr9 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hpres_s8 25 (by decide), hpres_s8 16 (by decide), hefgh6]
    · rw [wr9 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr9 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hpres_s8 26 (by decide), hpres_s8 17 (by decide), habcd6]
    · have hw_s8 : ∀ r : RegIdx, r ∈ ([12, 13, 14, 15, 21, 22, 23, 24] : List RegIdx) → s8.wregs r = s.wregs r := by
        intro r hr
        rw [hpres_s8 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)]
        exact hwin6 r hr
      refine windowMatches384_shift W t s s9 hwin (s8.wregs 0) (s8.wregs 1)
        (by rw [w219, hw_s8 22 (by decide), hw_s8 21 (by decide)])
        (by rw [w229, hw_s8 23 (by decide), hw_s8 22 (by decide)])
        (by rw [w239, hw_s8 24 (by decide), hw_s8 23 (by decide)])
        (by rw [w249, hw_s8 24 (by decide)])
        (by rw [w129, hw_s8 13 (by decide), hw_s8 12 (by decide)])
        (by rw [w139, hw_s8 14 (by decide), hw_s8 13 (by decide)])
        (by rw [w149, hw_s8 15 (by decide), hw_s8 14 (by decide)])
        (by rw [w159, hw_s8 15 (by decide)]) ?_
      intro _
      rw [newW8, wr7,
          hwin6 24 (by decide), hwin6 15 (by decide), hwin6 23 (by decide), hwin6 14 (by decide),
          hwin6 21 (by decide), hwin6 12 (by decide)]
      have h14 : getLane64 (s.wregs 24 ^^^ s.wregs 15) 2 = W (t + 14) := by
        have := hwin 14 (by omega) (by omega); simpa [winLane384] using this
      have h9 : getLane64 (s.wregs 23 ^^^ s.wregs 14) 1 = W (t + 9) := by
        have := hwin 9 (by omega) (by omega); simpa [winLane384] using this
      have h1 : getLane64 (s.wregs 21 ^^^ s.wregs 12) 1 = W (t + 1) := by
        have := hwin 1 (by omega) (by omega); simpa [winLane384] using this
      have h0 : getLane64 (s.wregs 21 ^^^ s.wregs 12) 0 = W t := by
        have := hwin 0 (by omega) (by omega); simpa [winLane384] using this
      rw [h14, h9, h1, h0]
      have hs16 := hsched (t + 16) (by omega) (by omega)
      simp only [show t + 16 - 2 = t + 14 by omega, show t + 16 - 7 = t + 9 by omega,
                 show t + 16 - 15 = t + 1 by omega, show t + 16 - 16 = t by omega] at hs16
      exact hs16.symm
    · rw [gp9, gp8 28 (by decide), x287]
    · intro r h7 h20 h28; rw [gp9, gp8 r h20, gp7 r h28, gp6 r h7 h20]
  · rw [ite_neg hlt]
    rw [runN_add (a := 1)]
    have hz : 64 - t = 0 := by omega
    have hz1 : 64 - (t + 1) = 0 := by omega
    have hbr :
        let s7 := runN hkdf384Prog o 1 s6
        s7.pc = 784 ∧ s7.halted = false ∧ s7.faulted = false ∧
        s7.callStack = s6.callStack ∧ s7.loopStack = s6.loopStack ∧
        s7.dmem = s6.dmem ∧ s7.gprs = s6.gprs ∧ s7.wregs = s6.wregs ∧
        s7.insnCnt = s6.insnCnt + 1 := by
      dsimp only
      rw [runN_succ, step_beq_zero hh6 hf6 (by rw [pc6]; exact hkdf384Prog_781) (by decide) (by decide)
          (loopEndNe_of_outside hout6 (by rw [pc6]; decide) (by rw [pc6]; decide))]
      rw [runN_zero]; dsimp only [advanceMai]; rw [pc6, hx28_6, hz]
      exact ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only at hbr
    generalize hs7_eq : runN hkdf384Prog o 1 s6 = s7 at hbr ⊢
    rcases hbr with ⟨pc7, hh7, hf7, cs7, ls7, dm7, gp7, wr7, ic7⟩
    have hsh := round_shift_w o s7 iters lsRest pc7 hh7 hf7 (ls7.trans hls6) hiters (wr7 ▸ hw20_6)
    dsimp only at hsh
    generalize hs9_eq : runN hkdf384Prog o 11 s7 = s9 at hsh ⊢
    rcases hsh with ⟨pc9, hh9, hf9, cs9, ls9, dm9, gp9, ic9, w219, w229, w239, w249, w129, w139, w149, w159, w319, wr9⟩
    refine ⟨pc9, hh9, hf9, cs9.trans (cs7.trans cs6), ls9, dm9.trans (dm7.trans dm6),
      by omega, ?_, ?_, ?_, w319, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [wr9 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr7, hchk6]
    · rw [wr9 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr7, hw19_6]
    · rw [wr9 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr7, hw20_6]
    · rw [wr9 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr7, hw18_6]
    · rw [wr9 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr9 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr7, hefgh6]
    · rw [wr9 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr9 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr7, habcd6]
    · refine windowMatches384_shift W t s s9 hwin (s7.wregs 0) (s7.wregs 1)
        (by rw [w219, wr7, hwin6 22 (by decide), hwin6 21 (by decide)])
        (by rw [w229, wr7, hwin6 23 (by decide), hwin6 22 (by decide)])
        (by rw [w239, wr7, hwin6 24 (by decide), hwin6 23 (by decide)])
        (by rw [w249, wr7, hwin6 24 (by decide)])
        (by rw [w129, wr7, hwin6 13 (by decide), hwin6 12 (by decide)])
        (by rw [w139, wr7, hwin6 14 (by decide), hwin6 13 (by decide)])
        (by rw [w149, wr7, hwin6 15 (by decide), hwin6 14 (by decide)])
        (by rw [w159, wr7, hwin6 15 (by decide)]) (fun h => by omega)
    · rw [gp9, gp7, hx28_6, hz, hz1]
    · intro r h7 h20 _; rw [gp9, gp7, gp6 r h7 h20]

end OtbnHkdf384.Sha384RoundProof
