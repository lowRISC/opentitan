-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  Machine-checked Hoare specification of one inner round (pc 526..636) of
  `sha256_process_block_masked` over `hkdfProg`, factored into 4 small
  modular theorems so each elaborates and kernel-checks in ~2-4 seconds:
    1. `innerRound_p1` (pc 526..588, 126 insns): BigSigma1, Ch, BigSigma0, Pass 1, Maj
    2. `innerRound_p2` (pc 588..606, 41 insns): Pass 1 finish, Pass 2, w19/w9/w10, Pass 2 finish
    3. `innerRound_p3` (pc 606..631/632, 47 insns): checksum w9==w10, Pass 3, state update, x28 branch
    4. `innerRound_p4` (pc 631/632..636, 93 or 4 insns): conditional W expansion + window shift
    5. `sha256_inner_round_spec` (pc 526..636, 308 or 219 insns): full round + pc 636 loop-end.
-/
import OtbnHkdf.Spec
import OtbnHkdf.OtbnISA
import OtbnHkdf.Program
import OtbnHkdf.Lemmas
import OtbnHkdf.SymExec
import OtbnHkdf.SymExecExtra
import OtbnHkdf.Sha256Subroutines

namespace OtbnHkdf.Sha256RoundProof
open OtbnHkdf.ISA
open OtbnHkdf.Program
open OtbnHkdf.Spec hiding Word32
open OtbnHkdf.Lemmas
open OtbnHkdf.SymExec
open OtbnHkdf.SymExec.StepRules
open OtbnHkdf.Sha256Subroutines

theorem mem_of_sub {a : RegIdx} {l1 l2 : List RegIdx}
    (h : l1.all (fun x => l2.contains x) = true) (ha : a ∈ l1) : a ∈ l2 := by
  simp only [List.all_eq_true, List.contains_iff_mem] at h
  exact h a ha

-- ============================================================================
-- Algebraic bridge lemmas for one SHA-256 round & sliding window
-- ============================================================================



theorem bv32_add_neg1 (n : Nat) :
    BitVec.ofNat 32 (n + 1) + 0xFFFFFFFF#32 = BitVec.ofNat 32 n := by
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 32 n = a
  bv_decide

theorem lane0_shr96_xor_alg (a b : Word256) :
    getLane32 ((lane0Mask &&& (a >>> 96)) ^^^ (lane0Mask &&& (b >>> 96))) 0 =
    getLane32 (a ^^^ b) 3 := by
  unfold getLane32 lane0Mask; bv_decide

theorem lane0_shr224_xor_alg (a b : Word256) :
    getLane32 ((lane0Mask &&& (a >>> 224)) ^^^ (lane0Mask &&& (b >>> 224))) 0 =
    getLane32 (a ^^^ b) 7 := by
  unfold getLane32 lane0Mask; bv_decide

theorem chk_dup_alg (v0 v1 v2 v3 : Word32) (r chk : Word256) :
    let d := packLanes32 v0 v1 v2 v3 v0 v1 v2 v3
    chk ^^^ (((d ^^^ r) ^^^ ((d ^^^ r) >>> 128)) <<< 128) =
    chk ^^^ ((r ^^^ (r >>> 128)) <<< 128) := by
  dsimp only; unfold packLanes32; bv_decide

theorem bigSigma1_xor (x y : Word32) :
    bigSigma1 (x ^^^ y) = bigSigma1 x ^^^ bigSigma1 y := by
  unfold bigSigma1 rotr32; bv_decide

theorem bigSigma0_xor (x y : Word32) :
    bigSigma0 (x ^^^ y) = bigSigma0 x ^^^ bigSigma0 y := by
  unfold bigSigma0 rotr32; bv_decide

theorem getLane32_7_of_shr224 (w : Word256) (v : Word32)
    (h : w >>> 224 = v.zeroExtend 256) :
    getLane32 w 7 = v := by
  have h2 : getLane32 (w >>> 224) 0 = getLane32 (v.zeroExtend 256) 0 := congrArg (fun x => getLane32 x 0) h
  have hl : getLane32 (w >>> 224) 0 = getLane32 w 7 := by unfold getLane32; bv_decide
  have hr : getLane32 (v.zeroExtend 256) 0 = v := by unfold getLane32; bv_decide
  rw [hl, hr] at h2; exact h2

theorem getLane32_0_zeroExtend (v : Word32) :
    getLane32 (v.zeroExtend 256) 0 = v := by
  unfold getLane32; bv_decide

theorem getLane32_bnRshi_32_lt7 (a b : Word256) (k : Nat) (hk : k < 7) :
    getLane32 (bnRshiOp a b 32) k = getLane32 b (k + 1) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => unfold getLane32 bnRshiOp; bv_decide
  | n + 7 => omega

theorem getLane32_bnRshi_32_7 (a b : Word256) :
    getLane32 (bnRshiOp a b 32) 7 = getLane32 a 0 := by
  unfold getLane32 bnRshiOp; bv_decide

theorem bnRshiOp_xor (a0 a1 b0 b1 : Word256) (n : Nat) (hn : n = 32) :
    bnRshiOp a0 b0 n ^^^ bnRshiOp a1 b1 n = bnRshiOp (a0 ^^^ a1) (b0 ^^^ b1) n := by
  subst hn; unfold bnRshiOp; bv_decide

theorem getLane32_packShaState_0 (st : ShaState) : getLane32 (packShaState st) 0 = st.h := by
  simp [packShaState, getLane32_packLanes32_0]
theorem getLane32_packShaState_1 (st : ShaState) : getLane32 (packShaState st) 1 = st.g := by
  simp [packShaState, getLane32_packLanes32_1]
theorem getLane32_packShaState_2 (st : ShaState) : getLane32 (packShaState st) 2 = st.f := by
  simp [packShaState, getLane32_packLanes32_2]
theorem getLane32_packShaState_3 (st : ShaState) : getLane32 (packShaState st) 3 = st.e := by
  simp [packShaState, getLane32_packLanes32_3]
theorem getLane32_packShaState_4 (st : ShaState) : getLane32 (packShaState st) 4 = st.d := by
  simp [packShaState, getLane32_packLanes32_4]
theorem getLane32_packShaState_5 (st : ShaState) : getLane32 (packShaState st) 5 = st.c := by
  simp [packShaState, getLane32_packLanes32_5]
theorem getLane32_packShaState_6 (st : ShaState) : getLane32 (packShaState st) 6 = st.b := by
  simp [packShaState, getLane32_packLanes32_6]
theorem getLane32_packShaState_7 (st : ShaState) : getLane32 (packShaState st) 7 = st.a := by
  simp [packShaState, getLane32_packLanes32_7]

/-- 16-word sliding-window invariant for the SHA-256 message schedule `sched` at round `t`. -/
def WindowAt (w21 w11 w22 w12 : Word256) (sched : Array Word32) (t : Nat) : Prop :=
  (∀ k : Nat, k < 8 → t + k < 64 → getLane32 (w21 ^^^ w11) k = sched[t + k]!) ∧
  (∀ k : Nat, k < 8 → t + 8 + k < 64 → getLane32 (w22 ^^^ w12) k = sched[t + 8 + k]!)

/-- 8-word K-constant sliding-window invariant at outer iteration `outer`, inner index `j`. -/
def KWindowAt (w19 : Word256) (outer j : Nat) : Prop :=
  ∀ k : Nat, k < 8 - j → getLane32 w19 k = sha256K[8 * outer + j + k]!

theorem kWindowAt_shift {w19 : Word256} {outer j : Nat}
    (hk : KWindowAt w19 outer j) :
    KWindowAt (bnRshiOp 0#256 w19 32) outer (j + 1) := by
  intro k hkj
  rw [getLane32_bnRshi_32_lt7 _ _ k (by omega)]
  have := hk (k + 1) (by omega)
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

theorem windowAt_shift {w21 w11 w22 w12 new0 new1 : Word256} {sched : Array Word32} {t : Nat}
    (hw : WindowAt w21 w11 w22 w12 sched t)
    (hnew : t + 16 < 64 → getLane32 (new0 ^^^ new1) 0 = sched[t + 16]!) :
    WindowAt (bnRshiOp w22 w21 32) (bnRshiOp w12 w11 32)
             (bnRshiOp new0 w22 32) (bnRshiOp new1 w12 32) sched (t + 1) := by
  constructor
  · intro k hk hlt
    rw [bnRshiOp_xor _ _ _ _ 32 rfl]
    by_cases hk7 : k < 7
    · rw [getLane32_bnRshi_32_lt7 _ _ k hk7]
      have := hw.1 (k + 1) (by omega) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · have hk_eq : k = 7 := by omega
      subst hk_eq
      rw [getLane32_bnRshi_32_7]
      have := hw.2 0 (by omega) (by omega)
      simpa [Nat.add_assoc] using this
  · intro k hk hlt
    rw [bnRshiOp_xor _ _ _ _ 32 rfl]
    by_cases hk7 : k < 7
    · rw [getLane32_bnRshi_32_lt7 _ _ k hk7]
      have := hw.2 (k + 1) (by omega) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · have hk_eq : k = 7 := by omega
      subst hk_eq
      rw [getLane32_bnRshi_32_7]
      have := hnew (by omega)
      simpa [Nat.add_assoc] using this

def buildScheduleStep (arr : Array Word32) (i : Nat) : Array Word32 :=
  let t := i + 16
  let w := smallSigma1 arr[t - 2]! + arr[t - 7]! + smallSigma0 arr[t - 15]! + arr[t - 16]!
  arr.push w

theorem buildSchedule_foldl (n : Nat) (init : Array Word32) (hsz : init.size = 16) :
    let arr := (List.range n).foldl buildScheduleStep init
    arr.size = 16 + n ∧
    (∀ k < 16, arr[k]! = init[k]!) ∧
    (∀ k < n, arr[k + 16]! = smallSigma1 arr[k + 14]! + arr[k + 9]! + smallSigma0 arr[k + 1]! + arr[k]!) := by
  induction n with
  | zero => simp [hsz]
  | succ m ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases ih with ⟨hszm, hinitm, hrecm⟩
    generalize harr : (List.range m).foldl buildScheduleStep init = arr at hszm hinitm hrecm ⊢
    unfold buildScheduleStep
    dsimp only
    let w := smallSigma1 arr[m + 16 - 2]! + arr[m + 16 - 7]! + smallSigma0 arr[m + 16 - 15]! + arr[m + 16 - 16]!
    have hget : ∀ j < 16 + m, (arr.push w)[j]! = arr[j]! := by
      intro j hj
      have hj1 : j < arr.size := by omega
      have hj2 : j < (arr.push w).size := by simp; omega
      rw [getElem!_pos (arr.push w) j hj2, getElem!_pos arr j hj1, Array.getElem_push_lt]
    have hlast : (arr.push w)[m + 16]! = w := by
      have hlt : m + 16 < (arr.push w).size := by simp; omega
      have heq : m + 16 = arr.size := by omega
      rw [getElem!_pos (arr.push w) (m + 16) hlt]
      simp [heq, Array.getElem_push_eq]
    refine ⟨by simp [hszm]; omega, ?_, ?_⟩
    · intro k hk; rw [hget k (by omega)]; exact hinitm k hk
    · intro k hk
      by_cases hkm : k < m
      · rw [hget (k + 16) (by omega), hget (k + 14) (by omega),
            hget (k + 9) (by omega), hget (k + 1) (by omega), hget k (by omega)]
        exact hrecm k hkm
      · have hkeq : k = m := by omega
        subst hkeq
        rw [hlast, hget (k + 14) (by omega), hget (k + 9) (by omega),
            hget (k + 1) (by omega), hget k (by omega)]
        have e1 : k + 16 - 2 = k + 14 := by omega
        have e2 : k + 16 - 7 = k + 9 := by omega
        have e3 : k + 16 - 15 = k + 1 := by omega
        have e4 : k + 16 - 16 = k := by omega
        simp only [w, e1, e2, e3, e4]

theorem buildSchedule_recurrence (blk : Fin 16 → Word32) (t : Nat) (ht : t < 48) :
    (buildSchedule blk)[t + 16]! =
      smallSigma1 ((buildSchedule blk)[t + 14]!) +
      (buildSchedule blk)[t + 9]! +
      smallSigma0 ((buildSchedule blk)[t + 1]!) +
      (buildSchedule blk)[t]! :=
  (buildSchedule_foldl 48 (Array.ofFn blk) (by simp)).2.2 t ht

theorem buildSchedule_init (blk : Fin 16 → Word32) (k : Nat) (hk : k < 16) :
    (buildSchedule blk)[k]! = blk ⟨k, hk⟩ := by
  have h := (buildSchedule_foldl 48 (Array.ofFn blk) (by simp)).2.1 k hk
  change (List.foldl buildScheduleStep (Array.ofFn blk) (List.range 48))[k]! = blk ⟨k, hk⟩
  rw [h]; simp [getElem!_pos, hk]

-- ============================================================================
-- Part 1 (pc 526..588, 126 insns): BigSigma1, Ch, BigSigma0, Pass 1, Maj
-- ============================================================================
private theorem innerRound_p1 (o : Oracles) (s : State)
    (st : ShaState) (kVal wVal : Word32)
    (hpc : s.pc = 526)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 417 635)
    (hw20 : s.wregs 20 = lane0Mask)
    (hw31 : s.wregs 31 = 0#256)
    (hst : s.wregs 23 ^^^ s.wregs 13 = packShaState st)
    (hw0_lane : getLane32 (s.wregs 21 ^^^ s.wregs 11) 0 = wVal)
    (hk0_lane : getLane32 (s.wregs 19) 0 = kVal)
    (hx21 : s.gprs 21 = 0x2F#32) :
    let s' := runN hkdfProg o 126 s
    let u0 := st.h + bigSigma1 st.e
    let u1 := wVal + ch32 st.e st.f st.g
    let u2 := bigSigma0 st.a + kVal
    let u3 := st.d + kVal
    s'.pc = 588 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + 126 ∧
    (∃ rP1 : Word256,
      s'.mai.resS0 = packLanes32 u0 u1 u2 u3 u0 u1 u2 u3 ^^^ rP1 ∧
      s'.mai.resS1 = rP1) ∧
    s'.mai.busyCycles = 0 ∧
    s'.wregs 26 &&& lane0Mask = s'.wregs 26 ∧
    s'.wregs 16 &&& lane0Mask = s'.wregs 16 ∧
    getLane32 (s'.wregs 26 ^^^ s'.wregs 16) 0 = maj32 st.a st.b st.c ∧
    (∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → s'.wregs r = s.wregs r) ∧
    (∀ r : RegIdx, r ≠ 7 → s'.gprs r = s.gprs r) := by
  have hls_sub : ∀ a b, 417 ≤ a → b ≤ 635 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  have hsplit : (126 : Nat) = 8 + 8 + 29 + 10 + 8 + 6 + 8 + 7 + 6 + 6 + 1 + 29 := rfl
  dsimp only
  rw [hsplit]
  repeat rw [runN_add]

  -- 1a (526..533, 8 insns)
  have h1a :
      let s1a := runN hkdfProg o 8 s
      s1a.pc = 534 ∧ s1a.halted = false ∧ s1a.faulted = false ∧
      s1a.callStack = s.callStack ∧ s1a.loopStack = s.loopStack ∧
      s1a.dmem = s.dmem ∧ s1a.gprs = s.gprs ∧
      s1a.insnCnt = s.insnCnt + 8 ∧
      s1a.wregs 0 = lane0Mask &&& (s.wregs 23 >>> 96) ∧
      getLane32 (s1a.wregs 28) 7 = bigSigma1 (getLane32 (s.wregs 23) 3) ∧
      s1a.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → s1a.wregs r = s.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnAnd hhalt hfault (by rw [hpc]; exact hkdfProg_526)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    sstep step_bnRshi hkdfProg_527 hls
    sstep step_bnRshi hkdfProg_528 hls
    sstep step_bnRshi hkdfProg_529 hls
    sstep step_bnRshi hkdfProg_530 hls
    sstep step_bnXor hkdfProg_531 hls
    sstep step_bnXor hkdfProg_532 hls
    sstep step_bnXor hkdfProg_533 hls
    dsimp only [runN]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, by simp [setW, hw20], ?_, by simp [setW], ?_⟩
    · simp [setW, hw20, hw31]; rw [← getLane32_xor, ← getLane32_xor]
      exact getLane32_7_of_shr224 _ _ (otbn_bigSigma1_alg (s.wregs 23))
    · intro r hr
      have hne : r ≠ 0 ∧ r ≠ 25 ∧ r ≠ 26 ∧ r ≠ 27 ∧ r ≠ 28 ∧ r ≠ 31 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp only [setW_ne _ _ _ _ hne.1, setW_ne _ _ _ _ hne.2.1, setW_ne _ _ _ _ hne.2.2.1,
        setW_ne _ _ _ _ hne.2.2.2.1, setW_ne _ _ _ _ hne.2.2.2.2.1, setW_ne _ _ _ _ hne.2.2.2.2.2]
  generalize hs1a_eq : runN hkdfProg o 8 s = s1a at h1a ⊢
  rcases h1a with ⟨hpc1a, hh1a, hf1a, hcs1a, hls1a, hdm1a, hg1a, hcnt1a, hw0_1a, hs1e0, hw31_1a, hpres1a⟩

  -- 1b (534..541, 8 insns)
  have hls1a' : LoopEndOutside s1a.loopStack 417 635 := by rw [hls1a]; exact hls
  have h1 :
      let s1 := runN hkdfProg o 8 s1a
      s1.pc = pc_sha256_ch ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 542 :: s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.gprs = s.gprs ∧
      s1.insnCnt = s.insnCnt + 16 ∧
      s1.wregs 0 = lane0Mask &&& (s.wregs 23 >>> 96) ∧
      s1.wregs 1 = lane0Mask &&& (s.wregs 13 >>> 96) ∧
      s1.wregs 28 = s1a.wregs 28 ∧
      getLane32 (s1.wregs 18) 7 = bigSigma1 (getLane32 (s.wregs 13) 3) ∧
      s1.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → s1.wregs r = s.wregs r) := by
    have hw20_1a : s1a.wregs 20 = lane0Mask := by rw [hpres1a 20 (by decide), hw20]
    have hw13_1a : s1a.wregs 13 = s.wregs 13 := hpres1a 13 (by decide)
    dsimp only
    rw [runN_succ, step_bnAnd hh1a hf1a (by rw [hpc1a]; exact hkdfProg_534)
          (loopEndNe_of_outside hls1a' (by rw [hpc1a]; decide) (by rw [hpc1a]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc1a]; simp only [Nat.reduceAdd]
    sstep step_bnRshi hkdfProg_535 hls1a'
    sstep step_bnRshi hkdfProg_536 hls1a'
    sstep step_bnRshi hkdfProg_537 hls1a'
    sstep step_bnRshi hkdfProg_538 hls1a'
    sstep step_bnXor hkdfProg_539 hls1a'
    sstep step_bnXor hkdfProg_540 hls1a'
    rw [runN_succ, step_jal_call (hp := hkdfProg_541)]
    · dsimp only [runN, advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcs1a], hls1a, hdm1a, hg1a, by simp only [hcnt1a, Nat.add_assoc],
              by simp [setW, hw0_1a], by simp [setW, hw20_1a, hw13_1a], by simp [setW], ?_,
              by simp [setW, hw31_1a], ?_⟩
      · simp [setW, hw20_1a, hw13_1a, hw31_1a]; rw [← getLane32_xor, ← getLane32_xor]
        exact getLane32_7_of_shr224 _ _ (otbn_bigSigma1_alg (s.wregs 13))
      · intro r hr
        have hne : r ≠ 1 ∧ r ≠ 15 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 18 := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
        simp only [setW_ne _ _ _ _ hne.1, setW_ne _ _ _ _ hne.2.1, setW_ne _ _ _ _ hne.2.2.1,
          setW_ne _ _ _ _ hne.2.2.2.1, setW_ne _ _ _ _ hne.2.2.2.2]
        exact hpres1a r hr
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls1a' (by decide) (by decide)
  generalize hs1_eq : runN hkdfProg o 8 s1a = s1 at h1 ⊢
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hg1, hcnt1, hw0_1, hw1_1, hw28_1, hs1e1, hw31_1, hpres1⟩

  -- Call `sha256_ch` (29 insns)
  have h2 := sha256_ch_spec o s1 542 s.callStack hpc1 hh1 hf1 hcs1 (by decide)
               (by rw [hls1]; exact hls_sub 430 458 (by decide) (by decide))
               (by rw [hpres1 20 (by decide), hw20]) hw31_1
  dsimp only at h2
  generalize hs2_eq : runN hkdfProg o 29 s1 = s2 at h2 ⊢
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hcnt2, _hmai2, hch0_m, hch1_m, hch_xor, hwf2, hgf2⟩
  have hw31_2 : s2.wregs 31 = 0#256 := by
    rw [hwf2 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw31_1]
  have hch_val : getLane32 (s2.wregs 26 ^^^ s2.wregs 16) 0 = ch32 st.e st.f st.g := by
    have h01 : getLane32 (s1.wregs 0 ^^^ s1.wregs 1) 0 = getLane32 (s1.wregs 23 ^^^ s1.wregs 13) 3 := by
      rw [hw0_1, hw1_1, hpres1 23 (by decide), hpres1 13 (by decide)]
      exact lane0_shr96_xor_alg _ _
    rw [hch_xor, getLane32_0_zeroExtend, h01, hpres1 23 (by decide), hpres1 13 (by decide), hst,
        getLane32_packShaState_3, getLane32_packShaState_2, getLane32_packShaState_1]
  have hpres2 : ∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 28, 29, 30] → s2.wregs r = s1.wregs r := by
    intro r hr
    exact hwf2 r (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)
                 (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)
                 (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)
                 (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)
                 (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)
                 (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)

  -- 2a (542..551, 10 insns)
  have hls2' : LoopEndOutside s2.loopStack 417 635 := by rw [hls2, hls1]; exact hls
  have h3a :
      let s3a := runN hkdfProg o 10 s2
      s3a.pc = 552 ∧ s3a.halted = false ∧ s3a.faulted = false ∧
      s3a.callStack = s.callStack ∧ s3a.loopStack = s.loopStack ∧
      s3a.dmem = s.dmem ∧ s3a.gprs = s2.gprs ∧
      s3a.insnCnt = s.insnCnt + 55 ∧
      s3a.wregs 26 = bnRshiOp (s2.wregs 26) (s1a.wregs 28) 224 ∧
      s3a.wregs 16 = bnRshiOp (s2.wregs 16) (s1.wregs 18) 224 ∧
      s3a.wregs 27 = (bigSigma0 (getLane32 (s.wregs 23) 7)).zeroExtend 256 ∧
      s3a.wregs 24 = lane0Mask &&& (s.wregs 23 >>> 224) ∧
      s3a.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → s3a.wregs r = s.wregs r) := by
    have hw20_2 : s2.wregs 20 = lane0Mask := by rw [hpres2 20 (by decide), hpres1 20 (by decide), hw20]
    have hw23_2 : s2.wregs 23 = s.wregs 23 := by rw [hpres2 23 (by decide), hpres1 23 (by decide)]
    have hw28_2 : s2.wregs 28 = s1a.wregs 28 := by rw [hpres2 28 (by decide), hw28_1]
    have hw18_2 : s2.wregs 18 = s1.wregs 18 := hpres2 18 (by decide)
    dsimp only
    rw [runN_succ, step_bnRshi hh2 hf2 (by rw [hpc2]; exact hkdfProg_542)
          (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    dsimp only [advanceMai]; rw [hpc2]; simp only [Nat.reduceAdd]
    sstep step_bnXor hkdfProg_543 hls2'
    sstep step_bnRshi hkdfProg_544 hls2'
    sstep step_bnAnd hkdfProg_545 hls2'
    sstep step_bnRshi hkdfProg_546 hls2'
    sstep step_bnRshi hkdfProg_547 hls2'
    sstep step_bnRshi hkdfProg_548 hls2'
    sstep step_bnRshi hkdfProg_549 hls2'
    sstep step_bnXor hkdfProg_550 hls2'
    sstep step_bnXor hkdfProg_551 hls2'
    dsimp only [runN]
    refine ⟨rfl, rfl, rfl, hcs2, by rw [hls2, hls1], by rw [hdm2, hdm1], rfl,
            by simp only [hcnt2, hcnt1, Nat.add_assoc],
            by simp [setW, hw28_2], by simp [setW, hw18_2], ?_,
            by simp [setW, hw20_2, hw23_2], by simp [setW], ?_⟩
    · simp [setW, hw20_2, hw23_2, hw31_2]
      exact otbn_bigSigma0_alg (s.wregs 23)
    · intro r hr
      have hne : r ≠ 16 ∧ r ≠ 24 ∧ r ≠ 25 ∧ r ≠ 26 ∧ r ≠ 27 ∧ r ≠ 28 ∧ r ≠ 31 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp only [setW_ne _ _ _ _ hne.1, setW_ne _ _ _ _ hne.2.1, setW_ne _ _ _ _ hne.2.2.1,
        setW_ne _ _ _ _ hne.2.2.2.1, setW_ne _ _ _ _ hne.2.2.2.2.1, setW_ne _ _ _ _ hne.2.2.2.2.2.1,
        setW_ne _ _ _ _ hne.2.2.2.2.2.2]
      rw [hpres2 r (mem_of_sub (by decide) hr), hpres1 r hr]
  generalize hs3a_eq : runN hkdfProg o 10 s2 = s3a at h3a ⊢
  rcases h3a with ⟨hpc3a, hh3a, hf3a, hcs3a, hls3a, hdm3a, hg3a, hcnt3a, hw26_3a, hw16_3a, hw27_3a, hw24_3a, hw31_3a, hpres3a⟩

  -- 2b (552..559, 8 insns)
  have hls3a' : LoopEndOutside s3a.loopStack 417 635 := by rw [hls3a]; exact hls
  have h3 :
      let s3 := runN hkdfProg o 8 s3a
      s3.pc = 560 ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = s.callStack ∧ s3.loopStack = s.loopStack ∧
      s3.dmem = s.dmem ∧ s3.gprs = s2.gprs ∧
      s3.insnCnt = s.insnCnt + 63 ∧
      s3.wregs 26 = bnRshiOp (s2.wregs 26) (s1a.wregs 28) 224 ∧
      s3.wregs 16 = bnRshiOp (s2.wregs 16) (s1.wregs 18) 224 ∧
      s3.wregs 27 = (bigSigma0 (getLane32 (s.wregs 23) 7)).zeroExtend 256 ∧
      s3.wregs 17 = (bigSigma0 (getLane32 (s.wregs 13) 7)).zeroExtend 256 ∧
      s3.wregs 24 = lane0Mask &&& (s.wregs 23 >>> 224) ∧
      s3.wregs 14 = lane0Mask &&& (s.wregs 13 >>> 224) ∧
      s3.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → s3.wregs r = s.wregs r) := by
    have hw20_3a : s3a.wregs 20 = lane0Mask := by rw [hpres3a 20 (by decide), hw20]
    have hw13_3a : s3a.wregs 13 = s.wregs 13 := hpres3a 13 (by decide)
    dsimp only
    rw [runN_succ, step_bnXor hh3a hf3a (by rw [hpc3a]; exact hkdfProg_552)
          (loopEndNe_of_outside hls3a' (by rw [hpc3a]; decide) (by rw [hpc3a]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc3a]; simp only [Nat.reduceAdd, BitVec.shiftLeft_zero]
    sstep step_bnAnd hkdfProg_553 hls3a'
    sstep step_bnRshi hkdfProg_554 hls3a'
    sstep step_bnRshi hkdfProg_555 hls3a'
    sstep step_bnRshi hkdfProg_556 hls3a'
    sstep step_bnRshi hkdfProg_557 hls3a'
    sstep step_bnXor hkdfProg_558 hls3a'
    sstep step_bnXor hkdfProg_559 hls3a'
    dsimp only [runN]
    refine ⟨rfl, rfl, rfl, hcs3a, hls3a, hdm3a, hg3a, by simp only [hcnt3a, Nat.add_assoc],
            by simp [setW, hw26_3a], by simp [setW, hw16_3a], by simp [setW, hw27_3a], ?_,
            by simp [setW, hw24_3a], by simp [setW, hw20_3a, hw13_3a], by simp [setW], ?_⟩
    · simp [setW, hw20_3a, hw13_3a, hw31_3a]
      exact otbn_bigSigma0_alg (s.wregs 13)
    · intro r hr
      have hne : r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 17 ∧ r ≠ 18 ∧ r ≠ 31 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp only [setW_ne _ _ _ _ hne.1, setW_ne _ _ _ _ hne.2.1, setW_ne _ _ _ _ hne.2.2.1,
        setW_ne _ _ _ _ hne.2.2.2.1, setW_ne _ _ _ _ hne.2.2.2.2]
      exact hpres3a r hr
  generalize hs3_eq : runN hkdfProg o 8 s3a = s3 at h3 ⊢
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hg3, hcnt3, hw26_3, hw16_3, hw27_3, hw17_3, hw24_3, hw14_3, hw31_3, hpres3⟩

  -- 3a1 (560..565, 6 insns)
  have hls3' : LoopEndOutside s3.loopStack 417 635 := by rw [hls3]; exact hls
  let p1_w0_a := (lane0Mask &&& s.wregs 23) ||| ((lane0Mask &&& s.wregs 21) <<< 32) ||| (s3.wregs 27 <<< 64) ||| ((s.wregs 23 &&& (lane0Mask <<< 128)) >>> 32)
  have h4a :
      let s4a := runN hkdfProg o 6 s3
      s4a.pc = 566 ∧ s4a.halted = false ∧ s4a.faulted = false ∧
      s4a.callStack = s.callStack ∧ s4a.loopStack = s.loopStack ∧
      s4a.dmem = s.dmem ∧ s4a.gprs = s2.gprs ∧ s4a.urndIdx = s3.urndIdx ∧
      s4a.insnCnt = s.insnCnt + 69 ∧
      s4a.wregs 0 = p1_w0_a ∧
      s4a.wregs 26 = s3.wregs 26 ∧ s4a.wregs 16 = s3.wregs 16 ∧
      s4a.wregs 17 = s3.wregs 17 ∧ s4a.wregs 24 = s3.wregs 24 ∧
      s4a.wregs 14 = s3.wregs 14 ∧ s4a.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → s4a.wregs r = s.wregs r) := by
    have hw20_3 : s3.wregs 20 = lane0Mask := by rw [hpres3 20 (by decide), hw20]
    have hw23_3 : s3.wregs 23 = s.wregs 23 := hpres3 23 (by decide)
    have hw21_3 : s3.wregs 21 = s.wregs 21 := hpres3 21 (by decide)
    dsimp only
    rw [runN_succ, step_bnAnd hh3 hf3 (by rw [hpc3]; exact hkdfProg_560)
          (loopEndNe_of_outside hls3' (by rw [hpc3]; decide) (by rw [hpc3]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc3]; simp only [Nat.reduceAdd, BitVec.shiftLeft_zero]
    sstep step_bnAnd hkdfProg_561 hls3'
    sstep step_bnOr hkdfProg_562 hls3'
    sstep step_bnOr hkdfProg_563 hls3'
    sstep step_bnAnd hkdfProg_564 hls3'
    sstep step_bnOr hkdfProg_565 hls3'
    dsimp only [runN]
    refine ⟨rfl, rfl, rfl, hcs3, hls3, hdm3, hg3, rfl, by simp only [hcnt3, Nat.add_assoc],
            by simp [setW, hw20_3, hw23_3, hw21_3, p1_w0_a],
            by simp [setW], by simp [setW], by simp [setW], by simp [setW], by simp [setW],
            by simp [setW, hw31_3], ?_⟩
    intro r hr
    have hne : r ≠ 0 ∧ r ≠ 4 := ⟨by intro h; subst h; simp at hr, by intro h; subst h; simp at hr⟩
    simp only [setW_ne _ _ _ _ hne.1, setW_ne _ _ _ _ hne.2]; exact hpres3 r hr
  generalize hs4a_eq : runN hkdfProg o 6 s3 = s4a at h4a ⊢
  rcases h4a with ⟨hpc4a, hh4a, hf4a, hcs4a, hls4a, hdm4a, hg4a, hurnd4a, hcnt4a,
                   hw0_4a, hw26_4a, hw16_4a, hw17_4a, hw24_4a, hw14_4a, hw31_4a, hpres4a⟩

  -- 3a2 (566..573, 8 insns)
  have hls4a' : LoopEndOutside s4a.loopStack 417 635 := by rw [hls4a]; exact hls
  let rK := o.urnd s3.urndIdx
  let rK64 := bnRshiOp 0#256 rK 192
  let k0 := lane0Mask &&& s.wregs 19
  let p1_w2_a := (s3.wregs 26 ||| (k0 <<< 64) ||| (k0 <<< 96)) ^^^ (rK64 <<< 64)
  have h4b :
      let s4b := runN hkdfProg o 8 s4a
      s4b.pc = 574 ∧ s4b.halted = false ∧ s4b.faulted = false ∧
      s4b.callStack = s.callStack ∧ s4b.loopStack = s.loopStack ∧
      s4b.dmem = s.dmem ∧ s4b.gprs = s2.gprs ∧
      s4b.insnCnt = s.insnCnt + 77 ∧
      s4b.wregs 0 = p1_w0_a ||| (p1_w0_a <<< 128) ∧
      s4b.wregs 2 = p1_w2_a ||| (p1_w2_a <<< 128) ∧
      s4b.wregs 4 = rK64 ∧
      s4b.wregs 16 = s3.wregs 16 ∧ s4b.wregs 17 = s3.wregs 17 ∧
      s4b.wregs 24 = s3.wregs 24 ∧ s4b.wregs 14 = s3.wregs 14 ∧ s4b.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → s4b.wregs r = s.wregs r) := by
    have hw20_4a : s4a.wregs 20 = lane0Mask := by rw [hpres4a 20 (by decide), hw20]
    have hw19_4a : s4a.wregs 19 = s.wregs 19 := hpres4a 19 (by decide)
    dsimp only
    rw [runN_succ, step_bnAnd hh4a hf4a (by rw [hpc4a]; exact hkdfProg_566)
          (loopEndNe_of_outside hls4a' (by rw [hpc4a]; decide) (by rw [hpc4a]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc4a]; simp only [Nat.reduceAdd, BitVec.shiftLeft_zero]
    sstep step_bnOr hkdfProg_567 hls4a'
    sstep step_bnOr hkdfProg_568 hls4a'
    sstep step_bnWsrr_urnd hkdfProg_569 hls4a'
    sstep step_bnRshi hkdfProg_570 hls4a'
    sstep step_bnXor hkdfProg_571 hls4a'
    sstep step_bnOr hkdfProg_572 hls4a'
    sstep step_bnOr hkdfProg_573 hls4a'
    dsimp only [runN]
    refine ⟨rfl, rfl, rfl, hcs4a, hls4a, hdm4a, hg4a, by simp only [hcnt4a, Nat.add_assoc],
            by simp [setW, hw0_4a],
            by simp [setW, hw20_4a, hw19_4a, hw26_4a, hw31_4a, hurnd4a, p1_w2_a, k0, rK64, rK],
            by simp [setW, hw31_4a, hurnd4a, rK64, rK],
            by simp [setW, hw16_4a], by simp [setW, hw17_4a],
            by simp [setW, hw24_4a], by simp [setW, hw14_4a], by simp [setW, hw31_4a], ?_⟩
    intro r hr
    have hne : r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 4 := ⟨by intro h; subst h; simp at hr, by intro h; subst h; simp at hr, by intro h; subst h; simp at hr⟩
    simp only [setW_ne _ _ _ _ hne.1, setW_ne _ _ _ _ hne.2.1, setW_ne _ _ _ _ hne.2.2]; exact hpres4a r hr
  generalize hs4b_eq : runN hkdfProg o 8 s4a = s4b at h4b ⊢
  rcases h4b with ⟨hpc4b, hh4b, hf4b, hcs4b, hls4b, hdm4b, hg4b, hcnt4b,
                   hw0_4b, hw2_4b, hw4_4b, hw16_4b, hw17_4b, hw24_4b, hw14_4b, hw31_4b, hpres4b⟩

  -- 3b1 (574..580, 7 insns)
  have hls4b' : LoopEndOutside s4b.loopStack 417 635 := by rw [hls4b]; exact hls
  let p1_w1_a := (lane0Mask &&& s.wregs 13) ||| ((lane0Mask &&& s.wregs 11) <<< 32) ||| (s3.wregs 17 <<< 64) ||| ((s.wregs 13 &&& (lane0Mask <<< 128)) >>> 32)
  have h4c :
      let s4c := runN hkdfProg o 7 s4b
      s4c.pc = 581 ∧ s4c.halted = false ∧ s4c.faulted = false ∧
      s4c.callStack = s.callStack ∧ s4c.loopStack = s.loopStack ∧
      s4c.dmem = s.dmem ∧ s4c.gprs = s2.gprs ∧
      s4c.insnCnt = s.insnCnt + 84 ∧
      s4c.wregs 0 = s4b.wregs 0 ∧ s4c.wregs 2 = s4b.wregs 2 ∧ s4c.wregs 4 = s4b.wregs 4 ∧
      s4c.wregs 1 = p1_w1_a ∧
      s4c.wregs 16 = s3.wregs 16 ∧ s4c.wregs 24 = s3.wregs 24 ∧
      s4c.wregs 14 = s3.wregs 14 ∧ s4c.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → s4c.wregs r = s.wregs r) := by
    have hw20_4b : s4b.wregs 20 = lane0Mask := by rw [hpres4b 20 (by decide), hw20]
    have hw13_4b : s4b.wregs 13 = s.wregs 13 := hpres4b 13 (by decide)
    have hw11_4b : s4b.wregs 11 = s.wregs 11 := hpres4b 11 (by decide)
    dsimp only
    rw [runN_succ, step_bnXor hh4b hf4b (by rw [hpc4b]; exact hkdfProg_574)
          (loopEndNe_of_outside hls4b' (by rw [hpc4b]; decide) (by rw [hpc4b]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc4b]; simp only [Nat.reduceAdd, BitVec.shiftLeft_zero]
    sstep step_bnAnd hkdfProg_575 hls4b'
    sstep step_bnAnd hkdfProg_576 hls4b'
    sstep step_bnOr hkdfProg_577 hls4b'
    sstep step_bnOr hkdfProg_578 hls4b'
    sstep step_bnAnd hkdfProg_579 hls4b'
    sstep step_bnOr hkdfProg_580 hls4b'
    dsimp only [runN]
    refine ⟨rfl, rfl, rfl, hcs4b, hls4b, hdm4b, hg4b, by simp only [hcnt4b, Nat.add_assoc],
            by simp [setW], by simp [setW], by simp [setW],
            by simp [setW, hw20_4b, hw13_4b, hw11_4b, hw17_4b, p1_w1_a],
            by simp [setW, hw16_4b], by simp [setW, hw24_4b], by simp [setW, hw14_4b],
            by simp [setW], ?_⟩
    intro r hr
    have hne : r ≠ 1 ∧ r ≠ 5 ∧ r ≠ 31 := ⟨by intro h; subst h; simp at hr, by intro h; subst h; simp at hr, by intro h; subst h; simp at hr⟩
    simp only [setW_ne _ _ _ _ hne.1, setW_ne _ _ _ _ hne.2.1, setW_ne _ _ _ _ hne.2.2]; exact hpres4b r hr
  generalize hs4c_eq : runN hkdfProg o 7 s4b = s4c at h4c ⊢
  rcases h4c with ⟨hpc4c, hh4c, hf4c, hcs4c, hls4c, hdm4c, hg4c, hcnt4c,
                   hw0_4c, hw2_4c, hw4_4c, hw1_4c, hw16_4c, hw24_4c, hw14_4c, hw31_4c, hpres4c⟩

  -- 3b2 (581..586, 6 insns)
  have hls4c' : LoopEndOutside s4c.loopStack 417 635 := by rw [hls4c]; exact hls
  have h4 :
      let s4 := runN hkdfProg o 6 s4c
      let u0 := st.h + bigSigma1 st.e
      let u1 := wVal + ch32 st.e st.f st.g
      let u2 := bigSigma0 st.a + kVal
      let u3 := st.d + kVal
      s4.pc = pc_sec_add_start ∧ s4.halted = false ∧ s4.faulted = false ∧
      s4.callStack = 587 :: s.callStack ∧ s4.loopStack = s.loopStack ∧
      s4.dmem = s.dmem ∧ s4.gprs = s2.gprs ∧
      s4.insnCnt = s.insnCnt + 90 ∧
      vecAdd32 (s4.wregs 0 ^^^ s4.wregs 1) (s4.wregs 2 ^^^ s4.wregs 3) =
        packLanes32 u0 u1 u2 u3 u0 u1 u2 u3 ∧
      s4.wregs 31 = 0#256 ∧
      s4.wregs 24 = lane0Mask &&& (s.wregs 23 >>> 224) ∧
      s4.wregs 14 = lane0Mask &&& (s.wregs 13 >>> 224) ∧
      (∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → s4.wregs r = s.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnOr hh4c hf4c (by rw [hpc4c]; exact hkdfProg_581)
          (loopEndNe_of_outside hls4c' (by rw [hpc4c]; decide) (by rw [hpc4c]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc4c]; simp only [Nat.reduceAdd]
    sstep step_bnOr hkdfProg_582 hls4c'
    sstep step_bnOr hkdfProg_583 hls4c'
    sstep step_bnWsrr_urnd hkdfProg_584 hls4c'
    sstep step_bnWsrr_urnd hkdfProg_585 hls4c'
    rw [runN_succ, step_jal_call (hp := hkdfProg_586)]
    · dsimp only [runN, advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcs4c], hls4c, hdm4c, hg4c, by simp only [hcnt4c, Nat.add_assoc], ?_,
              by simp [setW, hw31_4c], by simp [setW, hw24_4c, hw24_3], by simp [setW, hw14_4c, hw14_3], ?_⟩
      · have hp1 := sha256_pass1_alg (s.wregs 23) (s.wregs 13) (s.wregs 21) (s.wregs 11) (s.wregs 19)
                      (s1a.wregs 28) (s1.wregs 18) (s2.wregs 26) (s2.wregs 16)
                      (s3.wregs 27) (s3.wregs 17) rK
                      hch0_m hch1_m
                      (by rw [hw27_3]; exact zeroExtend_and_lane0Mask _)
                      (by rw [hw17_3]; exact zeroExtend_and_lane0Mask _)
        dsimp only at hp1
        have hu0 : getLane32 (s.wregs 23 ^^^ s.wregs 13) 0 + getLane32 (s1a.wregs 28 ^^^ s1.wregs 18) 7 =
            st.h + bigSigma1 st.e := by
          rw [hst, getLane32_packShaState_0, getLane32_xor, hs1e0, hs1e1,
              ← bigSigma1_xor, ← getLane32_xor, hst, getLane32_packShaState_3]
        have hu1 : getLane32 (s.wregs 21 ^^^ s.wregs 11) 0 + getLane32 (s2.wregs 26 ^^^ s2.wregs 16) 0 =
            wVal + ch32 st.e st.f st.g := by rw [hw0_lane, hch_val]
        have hu2 : getLane32 (s3.wregs 27 ^^^ s3.wregs 17) 0 + getLane32 (s.wregs 19) 0 =
            bigSigma0 st.a + kVal := by
          rw [getLane32_xor, hw27_3, hw17_3, getLane32_0_zeroExtend, getLane32_0_zeroExtend,
              ← bigSigma0_xor, ← getLane32_xor, hst, getLane32_packShaState_7, hk0_lane]
        have hu3 : getLane32 (s.wregs 23 ^^^ s.wregs 13) 4 + getLane32 (s.wregs 19) 0 =
            st.d + kVal := by rw [hst, getLane32_packShaState_4, hk0_lane]
        rw [hu0, hu1, hu2, hu3] at hp1
        rw [← hp1]; congr 1
        · simp [setW, hw0_4c, hw0_4b, hw1_4c, p1_w0_a, p1_w1_a]
        · simp [setW, hw2_4c, hw2_4b, hw16_4c, hw4_4c, hw4_4b, p1_w2_a, hw26_3, hw16_3, k0, rK64]
      · intro r hr
        have hne : r ≠ 1 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 5 := ⟨by intro h; subst h; simp at hr, by intro h; subst h; simp at hr, by intro h; subst h; simp at hr, by intro h; subst h; simp at hr⟩
        simp only [setW_ne _ _ _ _ hne.1, setW_ne _ _ _ _ hne.2.1, setW_ne _ _ _ _ hne.2.2.1, setW_ne _ _ _ _ hne.2.2.2]
        exact hpres4c r hr
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls4c' (by decide) (by decide)
  generalize hs4_eq : runN hkdfProg o 6 s4c = s4 at h4 ⊢
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, hg4, hcnt4, hpass1_sum, hw31_4, hw24_4, hw14_4, hpres4⟩

  -- Call `sec_add_start` (6 insns -> pc 587)
  have hx21_4 : s4.gprs 21 = 0x2F#32 := by rw [hg4, hgf2 21 (by decide), hg1, hx21]
  have h5 := sec_add_start_spec o s4 587 s.callStack hpc4 hh4 hf4 hcs4 (by decide)
               (by rw [hls4]; exact hls_sub 417 422 (by decide) (by decide)) hx21_4
  dsimp only at h5
  generalize hs5_eq : runN hkdfProg o 6 s4 = s5 at h5 ⊢
  rcases h5 with ⟨hpc5, hh5, hf5, hcs5, hls5, hdm5, hg5, hw5, hcnt5, hres0_5, hres1_5, hbusy5, _hrand5⟩

  -- Step 587: `jal x1, sha256_maj` (1 insn)
  have hls5' : LoopEndOutside s5.loopStack 417 635 := by rw [hls5, hls4]; exact hls
  have h6 :
      let s6 := runN hkdfProg o 1 s5
      s6.pc = pc_sha256_maj ∧ s6.halted = false ∧ s6.faulted = false ∧
      s6.callStack = 588 :: s.callStack ∧ s6.loopStack = s.loopStack ∧
      s6.dmem = s.dmem ∧ s6.gprs = s2.gprs ∧ s6.wregs = s4.wregs ∧
      s6.insnCnt = s.insnCnt + 97 ∧
      s6.mai = advanceMai s5.mai 2 := by
    dsimp only
    rw [runN_succ, step_jal_call hh5 hf5 (by rw [hpc5]; exact hkdfProg_587) (by rw [hpc5]; decide)
          (loopEndNe_of_outside hls5' (by rw [hpc5]; decide) (by rw [hpc5]; decide))]
    dsimp only [runN, advanceMai]
    refine ⟨rfl, rfl, rfl, by rw [hpc5, hcs5], by rw [hls5, hls4], by rw [hdm5, hdm4],
            by rw [hg5, hg4], hw5, by simp only [hcnt5, hcnt4, Nat.add_assoc], by congr 1⟩
  generalize hs6_eq : runN hkdfProg o 1 s5 = s6 at h6 ⊢
  rcases h6 with ⟨hpc6, hh6, hf6, hcs6, hls6, hdm6, hg6, hw6, hcnt6, hmai6⟩

  -- Call `sha256_maj` (29 insns -> pc 588)
  have h7 := sha256_maj_spec o s6 588 s.callStack hpc6 hh6 hf6 hcs6 (by decide)
               (by rw [hls6]; exact hls_sub 430 471 (by decide) (by decide))
               (by rw [hw6, hpres4 20 (by decide), hw20])
               (by rw [hw6, hw31_4])
  dsimp only at h7
  rcases h7 with ⟨hpc7, hh7, hf7, hcs7, hls7, hdm7, hcnt7, hmai7, hmaj0_m, hmaj1_m, hmaj_xor, hwf7, hgf7⟩
  refine ⟨hpc7, hh7, hf7, hcs7, by rw [hls7, hls6], by rw [hdm7, hdm6],
          by simp only [hcnt7, hcnt6, Nat.add_assoc],
          ⟨o.maiRand s4.mai.randIdx, by rw [hmai7, hmai6]; dsimp only [advanceMai]; rw [hres0_5, hpass1_sum],
                                     by rw [hmai7, hmai6]; dsimp only [advanceMai]; exact hres1_5⟩,
          by rw [hmai7, hmai6]; dsimp only [advanceMai]; rw [hbusy5],
          hmaj0_m, hmaj1_m, ?_, ?_, ?_⟩
  · have h24_14 : getLane32 (s6.wregs 24 ^^^ s6.wregs 14) 0 = getLane32 (s.wregs 23 ^^^ s.wregs 13) 7 := by
      rw [hw6, hw24_4, hw14_4]; exact lane0_shr224_xor_alg _ _
    rw [hmaj_xor, getLane32_0_zeroExtend, h24_14, hw6, hpres4 23 (by decide), hpres4 13 (by decide), hst,
        getLane32_packShaState_7, getLane32_packShaState_6, getLane32_packShaState_5]
  · intro r hr
    rw [hwf7 r (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)
               (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)
               (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)
               (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)
               (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr), hw6]
    exact hpres4 r hr
  · intro r h7; rw [hgf7 r h7, hg6, hgf2 r h7, hg1]

-- ============================================================================
-- Part 2 (pc 588..606, 41 insns): Pass 1 finish, Pass 2, w19/w24/w14/w9/w10, Pass 2 finish
-- ============================================================================
private theorem innerRound_p2 (o : Oracles) (s : State)
    (u0 u1 u2 u3 majVal : Word32) (rP1 : Word256)
    (hpc : s.pc = 588)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 417 635)
    (hw20 : s.wregs 20 = lane0Mask)
    (hchk : s.wregs 9 = s.wregs 10)
    (hres0 : s.mai.resS0 = packLanes32 u0 u1 u2 u3 u0 u1 u2 u3 ^^^ rP1)
    (hres1 : s.mai.resS1 = rP1)
    (hbusy : s.mai.busyCycles = 0)
    (hmaj0 : s.wregs 26 &&& lane0Mask = s.wregs 26)
    (hmaj1 : s.wregs 16 &&& lane0Mask = s.wregs 16)
    (hmajv : getLane32 (s.wregs 26 ^^^ s.wregs 16) 0 = majVal)
    (hx21 : s.gprs 21 = 0x2F#32) :
    let s' := runN hkdfProg o 41 s
    let p2_sum := packLanes32 (u0 + u1) u1 (u2 + majVal) u3 (u0 + u1) u1 (u2 + majVal) u3
    s'.pc = 606 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + 41 ∧
    (∃ rP2 : Word256, s'.wregs 0 = p2_sum ^^^ rP2 ∧ s'.wregs 1 = rP2) ∧
    s'.wregs 19 = bnRshiOp 0#256 (s.wregs 19) 32 ∧
    s'.wregs 24 = (s.wregs 23) ^^^ ((s.wregs 23) &&& (lane0Mask <<< 128)) ∧
    s'.wregs 14 = (s.wregs 13) ^^^ ((s.wregs 13) &&& (lane0Mask <<< 128)) ∧
    s'.wregs 9 = bnRshiOp (s.wregs 9) (s.wregs 9) 7 ∧
    s'.wregs 10 = bnRshiOp (s.wregs 9) (s.wregs 9) 7 ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ∈ [8, 11, 12, 13, 20, 21, 22, 23, 29, 30] → s'.wregs r = s.wregs r) ∧
    (∀ r : RegIdx, r ≠ 20 → s'.gprs r = s.gprs r) := by
  have hls_sub : ∀ a b, 417 ≤ a → b ≤ 635 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  have hsplit : (41 : Nat) = 1 + 7 + 8 + 6 + 9 + 10 := rfl
  dsimp only
  rw [hsplit]
  repeat rw [runN_add]

  -- Step 588: jal sec_add_finish (1 insn)
  have h8 :
      let s8 := runN hkdfProg o 1 s
      s8.pc = pc_sec_add_finish ∧ s8.halted = false ∧ s8.faulted = false ∧
      s8.callStack = 589 :: s.callStack ∧ s8.loopStack = s.loopStack ∧
      s8.dmem = s.dmem ∧ s8.gprs = s.gprs ∧ s8.wregs = s.wregs ∧
      s8.insnCnt = s.insnCnt + 1 ∧
      s8.mai.resS0 = s.mai.resS0 ∧ s8.mai.resS1 = s.mai.resS1 ∧ s8.mai.busyCycles = 0 := by
    dsimp only
    rw [runN_succ, step_jal_call hhalt hfault (by rw [hpc]; exact hkdfProg_588) (by rw [hpc]; decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [runN, advanceMai]
    exact ⟨rfl, rfl, rfl, by rw [hpc], rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hbusy]⟩
  generalize hs8_eq : runN hkdfProg o 1 s = s8 at h8 ⊢
  rcases h8 with ⟨hpc8, hh8, hf8, hcs8, hls8, hdm8, hg8, hw8, hcnt8, hres0_8, hres1_8, hbusy8⟩

  -- Call `sec_add_finish` (7 insns -> pc 589)
  have h9 := sec_add_finish_spec o s8 589 s.callStack hpc8 hh8 hf8 hcs8 (by decide)
               (by rw [hls8]; exact hls_sub 423 429 (by decide) (by decide))
  have hwait9 : 7 + 3 * secAddWaitIters s8.mai.busyCycles = 7 := by rw [hbusy8]; decide
  rw [hwait9] at h9; dsimp only at h9
  generalize hs9_eq : runN hkdfProg o 7 s8 = s9 at h9 ⊢
  rcases h9 with ⟨hpc9, hh9, hf9, hcs9, hls9, hdm9, hcnt9, _hmai9, hw0_9, hw1_9, hw31_9, hwf9, hgf9⟩
  have hw26_9 : s9.wregs 26 = s.wregs 26 := by rw [hwf9 26 (by decide) (by decide) (by decide), hw8]
  have hw16_9 : s9.wregs 16 = s.wregs 16 := by rw [hwf9 16 (by decide) (by decide) (by decide), hw8]

  -- Chunk (589..596, 8 insns): Pass 2 pack + jal sec_add_start
  have hls9' : LoopEndOutside s9.loopStack 417 635 := by rw [hls9, hls8]; exact hls
  have h10 :
      let s10 := runN hkdfProg o 8 s9
      s10.pc = pc_sec_add_start ∧ s10.halted = false ∧ s10.faulted = false ∧
      s10.callStack = 597 :: s.callStack ∧ s10.loopStack = s.loopStack ∧
      s10.dmem = s.dmem ∧ s10.gprs = s9.gprs ∧
      s10.insnCnt = s.insnCnt + 16 ∧
      vecAdd32 (s10.wregs 0 ^^^ s10.wregs 1) (s10.wregs 2 ^^^ s10.wregs 3) =
        packLanes32 (u0 + u1) u1 (u2 + majVal) u3 (u0 + u1) u1 (u2 + majVal) u3 ∧
      s10.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → s10.wregs r = s.wregs r) := by
    have hw20_9 : s9.wregs 20 = lane0Mask := by rw [hwf9 20 (by decide) (by decide) (by decide), hw8, hw20]
    dsimp only
    rw [runN_succ, step_bnAnd hh9 hf9 (by rw [hpc9]; exact hkdfProg_589)
          (loopEndNe_of_outside hls9' (by rw [hpc9]; decide) (by rw [hpc9]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc9]; simp only [Nat.reduceAdd]
    sstep step_bnOr hkdfProg_590 hls9'
    sstep step_bnOr hkdfProg_591 hls9'
    sstep step_bnXor hkdfProg_592 hls9'
    sstep step_bnAnd hkdfProg_593 hls9'
    sstep step_bnOr hkdfProg_594 hls9'
    sstep step_bnOr hkdfProg_595 hls9'
    rw [runN_succ, step_jal_call (hp := hkdfProg_596)]
    · dsimp only [runN, advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcs9], by rw [hls9, hls8], by rw [hdm9, hdm8], rfl,
              by simp only [hcnt9, hcnt8, Nat.add_assoc], ?_, by simp [setW], ?_⟩
      · have hp2 := (sha256_pass2_alg u0 u1 u2 u3 (s.wregs 26) (s.wregs 16) rP1 0#256 0#256 hmaj0 hmaj1).1
        rw [hmajv] at hp2
        rw [← hp2]; congr 1
        · simp [setW, hw0_9, hw1_9, hres0_8, hres1_8, hres0, hres1]
        · simp [setW, hw20_9, hw26_9, hw16_9, hw0_9, hw1_9, hres0_8, hres1_8, hres0, hres1]
      · intro r hr
        have hne : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 31 := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
        simp only [setW_ne _ _ _ _ hne.2.2.1, setW_ne _ _ _ _ hne.2.2.2.1, setW_ne _ _ _ _ hne.2.2.2.2]
        rw [hwf9 r hne.1 hne.2.1 hne.2.2.2.2, hw8]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls9' (by decide) (by decide)
  generalize hs10_eq : runN hkdfProg o 8 s9 = s10 at h10 ⊢
  rcases h10 with ⟨hpc10, hh10, hf10, hcs10, hls10, hdm10, hg10, hcnt10, hpass2_sum, hw31_10, hpres10⟩

  -- Call `sec_add_start` (6 insns -> pc 597)
  have hx21_10 : s10.gprs 21 = 0x2F#32 := by rw [hg10, hgf9 21 (by decide), hg8, hx21]
  have h11 := sec_add_start_spec o s10 597 s.callStack hpc10 hh10 hf10 hcs10 (by decide)
                (by rw [hls10]; exact hls_sub 417 422 (by decide) (by decide)) hx21_10
  dsimp only at h11
  generalize hs11_eq : runN hkdfProg o 6 s10 = s11 at h11 ⊢
  rcases h11 with ⟨hpc11, hh11, hf11, hcs11, hls11, hdm11, hg11, hw11, hcnt11, hres0_11, hres1_11, hbusy11, _hrand11⟩

  -- Chunk (597..605, 9 insns): shift w19, mask d, rotate w9/w10, jal sec_add_finish
  have hls11' : LoopEndOutside s11.loopStack 417 635 := by rw [hls11, hls10]; exact hls
  have h12 :
      let s12 := runN hkdfProg o 9 s11
      s12.pc = pc_sec_add_finish ∧ s12.halted = false ∧ s12.faulted = false ∧
      s12.callStack = 606 :: s.callStack ∧ s12.loopStack = s.loopStack ∧
      s12.dmem = s.dmem ∧ s12.gprs = s9.gprs ∧
      s12.insnCnt = s.insnCnt + 31 ∧
      s12.mai.resS0 = s11.mai.resS0 ∧ s12.mai.resS1 = s11.mai.resS1 ∧ s12.mai.busyCycles = 3 ∧
      s12.wregs 19 = bnRshiOp 0#256 (s.wregs 19) 32 ∧
      s12.wregs 24 = (s.wregs 23) ^^^ ((s.wregs 23) &&& (lane0Mask <<< 128)) ∧
      s12.wregs 14 = (s.wregs 13) ^^^ ((s.wregs 13) &&& (lane0Mask <<< 128)) ∧
      s12.wregs 9 = bnRshiOp (s.wregs 9) (s.wregs 9) 7 ∧
      s12.wregs 10 = bnRshiOp (s.wregs 9) (s.wregs 9) 7 ∧
      s12.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ∈ [8, 11, 12, 13, 20, 21, 22, 23, 29, 30] → s12.wregs r = s.wregs r) := by
    have hw31_11 : s11.wregs 31 = 0#256 := by rw [hw11, hw31_10]
    have hw20_11 : s11.wregs 20 = lane0Mask := by rw [hw11, hpres10 20 (by decide), hw20]
    have hw23_11 : s11.wregs 23 = s.wregs 23 := by rw [hw11, hpres10 23 (by decide)]
    have hw13_11 : s11.wregs 13 = s.wregs 13 := by rw [hw11, hpres10 13 (by decide)]
    have hw19_11 : s11.wregs 19 = s.wregs 19 := by rw [hw11, hpres10 19 (by decide)]
    have hw9_11  : s11.wregs 9  = s.wregs 9  := by rw [hw11, hpres10 9 (by decide)]
    have hw10_11 : s11.wregs 10 = s.wregs 9  := by rw [hw11, hpres10 10 (by decide), ← hchk]
    dsimp only
    rw [runN_succ, step_bnRshi hh11 hf11 (by rw [hpc11]; exact hkdfProg_597)
          (loopEndNe_of_outside hls11' (by rw [hpc11]; decide) (by rw [hpc11]; decide))]
    dsimp only [advanceMai]; rw [hpc11]; simp only [Nat.reduceAdd]
    sstep step_bnAnd hkdfProg_598 hls11'
    sstep step_bnXor hkdfProg_599 hls11'
    sstep step_bnRshi hkdfProg_600 hls11'
    sstep step_bnXor hkdfProg_601 hls11'
    sstep step_bnAnd hkdfProg_602 hls11'
    sstep step_bnXor hkdfProg_603 hls11'
    sstep step_bnRshi hkdfProg_604 hls11'
    rw [runN_succ, step_jal_call (hp := hkdfProg_605)]
    · dsimp only [runN, advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcs11], by rw [hls11, hls10], by rw [hdm11, hdm10],
              by rw [hg11, hg10], by simp only [hcnt11, hcnt10, Nat.add_assoc], rfl, rfl, by rw [hbusy11],
              by simp [setW, hw31_11, hw19_11],
              by simp [setW, hw23_11, hw20_11],
              by simp [setW, hw13_11, hw20_11],
              by simp [setW, hw9_11],
              by simp [setW, hw10_11],
              by simp [setW], ?_⟩
      intro r hr
      have hne : r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 14 ∧ r ≠ 19 ∧ r ≠ 24 ∧ r ≠ 31 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp only [setW_ne _ _ _ _ hne.1, setW_ne _ _ _ _ hne.2.1,
        setW_ne _ _ _ _ hne.2.2.1, setW_ne _ _ _ _ hne.2.2.2.1,
        setW_ne _ _ _ _ hne.2.2.2.2.1, setW_ne _ _ _ _ hne.2.2.2.2.2]
      rw [hw11]; exact hpres10 r (mem_of_sub (by decide) hr)
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls11' (by decide) (by decide)
  generalize hs12_eq : runN hkdfProg o 9 s11 = s12 at h12 ⊢
  rcases h12 with ⟨hpc12, hh12, hf12, hcs12, hls12, hdm12, hg12, hcnt12, hres0_12, hres1_12, hbusy12,
                   hw19_12, hw24_12, hw14_12, hw9_12, hw10_12, hw31_12, hpres12⟩

  -- Call `sec_add_finish` (10 insns -> pc 606)
  have h13 := sec_add_finish_spec o s12 606 s.callStack hpc12 hh12 hf12 hcs12 (by decide)
                (by rw [hls12]; exact hls_sub 423 429 (by decide) (by decide))
  have hwait13 : 7 + 3 * secAddWaitIters s12.mai.busyCycles = 10 := by rw [hbusy12]; decide
  rw [hwait13] at h13; dsimp only at h13
  rcases h13 with ⟨hpc13, hh13, hf13, hcs13, hls13, hdm13, hcnt13, _hmai13, hw0_13, hw1_13, hw31_13, hwf13, hgf13⟩
  refine ⟨hpc13, hh13, hf13, hcs13, by rw [hls13, hls12], by rw [hdm13, hdm12],
          by simp only [hcnt13, hcnt12, Nat.add_assoc],
          ⟨o.maiRand s10.mai.randIdx, by rw [hw0_13, hres0_12, hres0_11, hpass2_sum],
                                      by rw [hw1_13, hres1_12, hres1_11]⟩,
          by rw [hwf13 19 (by decide) (by decide) (by decide), hw19_12],
          by rw [hwf13 24 (by decide) (by decide) (by decide), hw24_12],
          by rw [hwf13 14 (by decide) (by decide) (by decide), hw14_12],
          by rw [hwf13 9 (by decide) (by decide) (by decide), hw9_12],
          by rw [hwf13 10 (by decide) (by decide) (by decide), hw10_12],
          hw31_13, ?_, ?_⟩
  · intro r hr
    rw [hwf13 r (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)]
    exact hpres12 r hr
  · intro r h20; rw [hgf13 r h20, hg12, hgf9 r h20, hg8]

-- ============================================================================
-- Part 3 (pc 606..631/632, 47 insns): checksum w9==w10, Pass 3, state update, x28 branch
-- ============================================================================
private theorem innerRound_p3 (o : Oracles) (s : State)
    (st : ShaState) (kVal wVal : Word32) (rP2 : Word256) (t : Nat)
    (hpc : s.pc = 606)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 417 635)
    (hw20 : s.wregs 20 = lane0Mask)
    (hw31 : s.wregs 31 = 0#256)
    (hst : s.wregs 23 ^^^ s.wregs 13 = packShaState st)
    (hw24 : s.wregs 24 = (s.wregs 23) ^^^ ((s.wregs 23) &&& (lane0Mask <<< 128)))
    (hw14 : s.wregs 14 = (s.wregs 13) ^^^ ((s.wregs 13) &&& (lane0Mask <<< 128)))
    (hchk : s.wregs 9 = s.wregs 10)
    (hp2_0 : s.wregs 0 =
      packLanes32 ((st.h + bigSigma1 st.e) + (wVal + ch32 st.e st.f st.g))
                  (wVal + ch32 st.e st.f st.g)
                  ((bigSigma0 st.a + kVal) + maj32 st.a st.b st.c)
                  (st.d + kVal)
                  ((st.h + bigSigma1 st.e) + (wVal + ch32 st.e st.f st.g))
                  (wVal + ch32 st.e st.f st.g)
                  ((bigSigma0 st.a + kVal) + maj32 st.a st.b st.c)
                  (st.d + kVal) ^^^ rP2)
    (hp2_1 : s.wregs 1 = rP2)
    (hx21 : s.gprs 21 = 0x2F#32)
    (hx28 : s.gprs 28 = BitVec.ofNat 32 (48 - t)) :
    let s' := runN hkdfProg o 47 s
    s'.pc = (if t < 48 then 631 else 632) ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + 47 ∧
    s'.wregs 23 ^^^ s'.wregs 13 = packShaState (sha256Round st kVal wVal) ∧
    s'.wregs 9 = s'.wregs 10 ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ∈ [8, 11, 12, 19, 20, 21, 22, 29, 30] → s'.wregs r = s.wregs r) ∧
    (∀ r : RegIdx, r ≠ 20 → s'.gprs r = s.gprs r) := by
  have hls_sub : ∀ a b, 417 ≤ a → b ≤ 635 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  have hsplit : (47 : Nat) = 10 + 10 + 6 + 1 + 16 + 4 := rfl
  dsimp only
  rw [hsplit]
  repeat rw [runN_add]

  -- 6a (606..615, 10 insns)
  let p2_0 := s.wregs 0
  let p2_1 := s.wregs 1
  let w24_p3 := (s.wregs 23 ^^^ (s.wregs 23 &&& (lane0Mask <<< 128))) ||| ((p2_0 &&& (lane0Mask <<< 96)) <<< 32)
  let p3_w2 := bnRshiOp (p2_0 &&& (lane0Mask <<< 64)) 0#256 96 ||| ((p2_0 &&& lane0Mask) <<< 96)
  let p3_w0 := bnRshiOp (p2_0 &&& lane0Mask) w24_p3 32
  have h14a :
      let s14a := runN hkdfProg o 10 s
      s14a.pc = 616 ∧ s14a.halted = false ∧ s14a.faulted = false ∧
      s14a.callStack = s.callStack ∧ s14a.loopStack = s.loopStack ∧
      s14a.dmem = s.dmem ∧ s14a.gprs = s.gprs ∧
      s14a.insnCnt = s.insnCnt + 10 ∧
      s14a.wregs 9 = s.wregs 9 ^^^ ((p2_0 ^^^ (p2_0 >>> 128)) <<< 128) ∧
      s14a.wregs 10 = s.wregs 9 ∧
      s14a.wregs 0 = p3_w0 ∧ s14a.wregs 2 = p3_w2 ∧
      s14a.wregs 1 = p2_1 ∧
      s14a.wregs 14 = s.wregs 14 ∧ s14a.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ∈ [8, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → s14a.wregs r = s.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnXor hhalt hfault (by rw [hpc]; exact hkdfProg_606)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    sstep step_bnXor hkdfProg_607 hls
    sstep step_bnAnd hkdfProg_608 hls
    sstep step_bnAnd hkdfProg_609 hls
    sstep step_bnRshi hkdfProg_610 hls
    sstep step_bnOr hkdfProg_611 hls
    sstep step_bnAnd hkdfProg_612 hls
    sstep step_bnOr hkdfProg_613 hls
    sstep step_bnRshi hkdfProg_614 hls
    sstep step_bnXor hkdfProg_615 hls
    dsimp only [runN]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            by simp [setW, p2_0],
            by simp [setW, ← hchk],
            by simp [setW, hw20, hw24, p3_w0, w24_p3, p2_0],
            by simp [setW, hw20, hw31, p3_w2, p2_0],
            by simp [setW, p2_1],
            by simp [setW], by simp [setW], ?_⟩
    intro r hr
    have hne : r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 4 ∧ r ≠ 9 ∧ r ≠ 24 ∧ r ≠ 25 ∧ r ≠ 26 ∧ r ≠ 31 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    simp only [setW_ne _ _ _ _ hne.1, setW_ne _ _ _ _ hne.2.1, setW_ne _ _ _ _ hne.2.2.1,
      setW_ne _ _ _ _ hne.2.2.2.1, setW_ne _ _ _ _ hne.2.2.2.2.1, setW_ne _ _ _ _ hne.2.2.2.2.2.1,
      setW_ne _ _ _ _ hne.2.2.2.2.2.2.1, setW_ne _ _ _ _ hne.2.2.2.2.2.2.2]
  generalize hs14a_eq : runN hkdfProg o 10 s = s14a at h14a ⊢
  rcases h14a with ⟨hpc14a, hh14a, hf14a, hcs14a, hls14a, hdm14a, hg14a, hcnt14a,
                    hw9_14a, hw10_14a, hw0_14a, hw2_14a, hw1_14a, hw14_14a, hw31_14a, hpres14a⟩

  -- 6b (616..625, 10 insns)
  have hls14a' : LoopEndOutside s14a.loopStack 417 635 := by rw [hls14a]; exact hls
  have h14 :
      let s14 := runN hkdfProg o 10 s14a
      s14.pc = pc_sec_add_start ∧ s14.halted = false ∧ s14.faulted = false ∧
      s14.callStack = 626 :: s.callStack ∧ s14.loopStack = s.loopStack ∧
      s14.dmem = s.dmem ∧ s14.gprs = s.gprs ∧
      s14.insnCnt = s.insnCnt + 20 ∧
      s14.wregs 9 = s14.wregs 10 ∧
      vecAdd32 (s14.wregs 0 ^^^ s14.wregs 1) (s14.wregs 2 ^^^ s14.wregs 3) =
        packShaState (sha256Round st kVal wVal) ∧
      s14.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ∈ [8, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → s14.wregs r = s.wregs r) := by
    have hw20_14a : s14a.wregs 20 = lane0Mask := by rw [hpres14a 20 (by decide), hw20]
    dsimp only
    rw [runN_succ, step_bnXor hh14a hf14a (by rw [hpc14a]; exact hkdfProg_616)
          (loopEndNe_of_outside hls14a' (by rw [hpc14a]; decide) (by rw [hpc14a]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc14a]; simp only [Nat.reduceAdd]
    sstep step_bnXor hkdfProg_617 hls14a'
    sstep step_bnAnd hkdfProg_618 hls14a'
    sstep step_bnAnd hkdfProg_619 hls14a'
    sstep step_bnRshi hkdfProg_620 hls14a'
    sstep step_bnOr hkdfProg_621 hls14a'
    sstep step_bnAnd hkdfProg_622 hls14a'
    sstep step_bnOr hkdfProg_623 hls14a'
    sstep step_bnRshi hkdfProg_624 hls14a'
    rw [runN_succ, step_jal_call (hp := hkdfProg_625)]
    · dsimp only [runN, advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcs14a], hls14a, hdm14a, hg14a,
              by simp only [hcnt14a, Nat.add_assoc], ?_, ?_, by simp [setW, hw31_14a], ?_⟩
      · -- Checksum equality: for any duplicated-halves value `d` and mask `rP2`,
        -- `(d ^^^ rP2) ^^^ ((d ^^^ rP2) >>> 128) = rP2 ^^^ (rP2 >>> 128)`!

        simp only [setW, ite_true, ite_false,
          show ¬((9 : RegIdx) = 1) by decide, show ¬((9 : RegIdx) = 14) by decide,
          show ¬((9 : RegIdx) = 16) by decide, show ¬((9 : RegIdx) = 3) by decide,
          show ¬((9 : RegIdx) = 15) by decide, show ¬((9 : RegIdx) = 10) by decide,
          show ¬((9 : RegIdx) = 5) by decide,
          show ¬((10 : RegIdx) = 1) by decide, show ¬((10 : RegIdx) = 14) by decide,
          show ¬((10 : RegIdx) = 16) by decide, show ¬((10 : RegIdx) = 3) by decide,
          show ¬((10 : RegIdx) = 15) by decide, show ¬((10 : RegIdx) = 5) by decide,
          show ¬((1 : RegIdx) = 5) by decide,
          hw9_14a, hw10_14a, hw1_14a, p2_0, p2_1, hp2_0, hp2_1]
        exact chk_dup_alg _ _ _ _ rP2 (s.wregs 9)
      · have hp3 := sha256_pass3_alg (s.wregs 23) (s.wregs 13) rP2
          ((st.h + bigSigma1 st.e) + (wVal + ch32 st.e st.f st.g))
          (wVal + ch32 st.e st.f st.g)
          ((bigSigma0 st.a + kVal) + maj32 st.a st.b st.c)
          (st.d + kVal)
        dsimp only at hp3
        rw [hst, unpackShaState_packShaState, sha256_3pass_eq_round] at hp3
        rw [← hp3]; congr 1
        · simp [setW, hw0_14a, hw1_14a, hw20_14a, hw14_14a, hw14, p3_w0, w24_p3, p2_0, p2_1, hp2_0, hp2_1]
        · simp [setW, hw2_14a, hw1_14a, hw20_14a, hw31_14a, p3_w2, p2_0, p2_1, hp2_0, hp2_1]
      · intro r hr
        have hne : r ≠ 1 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 10 ∧ r ≠ 14 ∧ r ≠ 15 ∧ r ≠ 16 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
        simp only [setW_ne _ _ _ _ hne.1, setW_ne _ _ _ _ hne.2.1, setW_ne _ _ _ _ hne.2.2.1,
          setW_ne _ _ _ _ hne.2.2.2.1, setW_ne _ _ _ _ hne.2.2.2.2.1, setW_ne _ _ _ _ hne.2.2.2.2.2.1,
          setW_ne _ _ _ _ hne.2.2.2.2.2.2]
        exact hpres14a r hr
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls14a' (by decide) (by decide)
  generalize hs14_eq : runN hkdfProg o 10 s14a = s14 at h14 ⊢
  rcases h14 with ⟨hpc14, hh14, hf14, hcs14, hls14, hdm14, hg14, hcnt14, hchk14, hpass3_sum, hw31_14, hpres14⟩

  -- Call `sec_add_start` (6 insns -> pc 626)
  have h15 := sec_add_start_spec o s14 626 s.callStack hpc14 hh14 hf14 hcs14 (by decide)
                (by rw [hls14]; exact hls_sub 417 422 (by decide) (by decide)) (by rw [hg14, hx21])
  dsimp only at h15
  generalize hs15_eq : runN hkdfProg o 6 s14 = s15 at h15 ⊢
  rcases h15 with ⟨hpc15, hh15, hf15, hcs15, hls15, hdm15, hg15, hw15, hcnt15, hres0_15, hres1_15, hbusy15, _hrand15⟩

  -- Step 626: jal sec_add_finish (1 insn)
  have hls15' : LoopEndOutside s15.loopStack 417 635 := by rw [hls15, hls14]; exact hls
  have h16 :
      let s16 := runN hkdfProg o 1 s15
      s16.pc = pc_sec_add_finish ∧ s16.halted = false ∧ s16.faulted = false ∧
      s16.callStack = 627 :: s.callStack ∧ s16.loopStack = s.loopStack ∧
      s16.dmem = s.dmem ∧ s16.gprs = s.gprs ∧ s16.wregs = s14.wregs ∧
      s16.insnCnt = s.insnCnt + 27 ∧
      s16.mai.resS0 = s15.mai.resS0 ∧ s16.mai.resS1 = s15.mai.resS1 ∧ s16.mai.busyCycles = 11 := by
    dsimp only
    rw [runN_succ, step_jal_call hh15 hf15 (by rw [hpc15]; exact hkdfProg_626) (by rw [hpc15]; decide)
          (loopEndNe_of_outside hls15' (by rw [hpc15]; decide) (by rw [hpc15]; decide))]
    dsimp only [runN, advanceMai]
    refine ⟨rfl, rfl, rfl, by rw [hpc15, hcs15], by rw [hls15, hls14], by rw [hdm15, hdm14],
            by rw [hg15, hg14], hw15, by simp only [hcnt15, hcnt14, Nat.add_assoc], rfl, rfl, by rw [hbusy15]⟩
  generalize hs16_eq : runN hkdfProg o 1 s15 = s16 at h16 ⊢
  rcases h16 with ⟨hpc16, hh16, hf16, hcs16, hls16, hdm16, hg16, hw16, hcnt16, hres0_16, hres1_16, hbusy16⟩

  -- Call `sec_add_finish` (16 insns -> pc 627)
  have h17 := sec_add_finish_spec o s16 627 s.callStack hpc16 hh16 hf16 hcs16 (by decide)
                (by rw [hls16]; exact hls_sub 423 429 (by decide) (by decide))
  have hwait17 : 7 + 3 * secAddWaitIters s16.mai.busyCycles = 16 := by rw [hbusy16]; decide
  rw [hwait17] at h17; dsimp only at h17
  generalize hs17_eq : runN hkdfProg o 16 s16 = s17 at h17 ⊢
  rcases h17 with ⟨hpc17, hh17, hf17, hcs17, hls17, hdm17, hcnt17, _hmai17, hw0_17, hw1_17, hw31_17, hwf17, hgf17⟩

  -- Chunk 7 (627..630, 4 insns): move w23/w13 + branch on x28
  have hls17' : LoopEndOutside s17.loopStack 417 635 := by rw [hls17, hls16]; exact hls
  have hx28_17 : s17.gprs 28 = BitVec.ofNat 32 (48 - t) := by
    rw [hgf17 28 (by decide), hg16, hx28]
  rw [runN_succ, step_bnMov hh17 hf17 (by rw [hpc17]; exact hkdfProg_627)
        (loopEndNe_of_outside hls17' (by rw [hpc17]; decide) (by rw [hpc17]; decide))]
  dsimp only [advanceMai]; rw [hpc17]; simp only [Nat.reduceAdd]
  sstep step_bnXor hkdfProg_628 hls17'
  sstep step_bnMov hkdfProg_629 hls17'
  rw [runN_succ, step_beq_zero (hp := hkdfProg_630)]
  · dsimp only [runN, advanceMai]
    have hbr : (if s17.gprs 28 == 0#32 then 632 else 631) = (if t < 48 then 631 else 632) := by
      rw [hx28_17]
      by_cases hlt : t < 48
      · have hne : (BitVec.ofNat 32 (48 - t) == 0#32) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq, BitVec.toNat_eq]
          simp only [BitVec.toNat_ofNat]; omega
        simp [hlt, hne]
      · have heq : 48 - t = 0 := by omega
        simp [hlt, heq]
    refine ⟨hbr, rfl, rfl, hcs17, by rw [hls17, hls16], by rw [hdm17, hdm16],
            by simp only [hcnt17, hcnt16, Nat.add_assoc], ?_, ?_, by simp [setW], ?_, ?_⟩
    · simp only [setW, ite_true, ite_false,
        show ¬((23 : RegIdx) = 13) by decide, show ¬((23 : RegIdx) = 31) by decide,
        show ¬((1 : RegIdx) = 31) by decide, show ¬((1 : RegIdx) = 23) by decide,
        hw0_17, hw1_17, hres0_16, hres1_16, hres0_15, hres1_15, hpass3_sum]
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    · simp only [setW, ite_false,
        show ¬((9 : RegIdx) = 13) by decide, show ¬((9 : RegIdx) = 31) by decide,
        show ¬((9 : RegIdx) = 23) by decide, show ¬((10 : RegIdx) = 13) by decide,
        show ¬((10 : RegIdx) = 31) by decide, show ¬((10 : RegIdx) = 23) by decide]
      rw [hwf17 9 (by decide) (by decide) (by decide), hwf17 10 (by decide) (by decide) (by decide), hw16]
      exact hchk14
    · intro r hr
      have hne : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 13 ∧ r ≠ 23 ∧ r ≠ 31 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp only [setW_ne _ _ _ _ hne.2.2.1, setW_ne _ _ _ _ hne.2.2.2.1, setW_ne _ _ _ _ hne.2.2.2.2]
      rw [hwf17 r hne.1 hne.2.1 hne.2.2.2.2, hw16]
      exact hpres14 r (mem_of_sub (by decide) hr)
    · intro r h20; rw [hgf17 r h20, hg16]
  · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls17' (by decide) (by decide)

-- ============================================================================
-- Part 4 (pc 631/632..636, 94 or 5 insns): conditional W expansion + shift + loop end
-- ============================================================================
def innerRoundSteps (t : Nat) : Nat := if t < 48 then 308 else 219

private theorem innerRound_p4 (o : Oracles) (s : State)
    (blk : Fin 16 → Word32) (outer j : Nat) (rest : List LoopFrame)
    (_houter : outer < 8) (hj : j < 8)
    (hpc : s.pc = if 8 * outer + j < 48 then 631 else 632)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : s.loopStack = { startPc := 526, endPc := 636, itersLeft := 8 - j } :: rest)
    (hw20 : s.wregs 20 = lane0Mask)
    (hw31 : s.wregs 31 = 0#256)
    (hwin : WindowAt (s.wregs 21) (s.wregs 11) (s.wregs 22) (s.wregs 12) (buildSchedule blk) (8 * outer + j))
    (hx21 : s.gprs 21 = 0x2F#32)
    (hx28 : s.gprs 28 = BitVec.ofNat 32 (48 - (8 * outer + j))) :
    let t := 8 * outer + j
    let steps := (if t < 48 then 89 else 0) + 5
    let s' := runN hkdfProg o steps s
    s'.pc = (if j < 7 then 526 else 637) ∧
    s'.loopStack = (if j < 7 then { startPc := 526, endPc := 636, itersLeft := 8 - (j + 1) } :: rest else rest) ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + steps ∧
    s'.wregs 31 = 0#256 ∧
    WindowAt (s'.wregs 21) (s'.wregs 11) (s'.wregs 22) (s'.wregs 12) (buildSchedule blk) (t + 1) ∧
    (∀ r : RegIdx, r ∈ [8, 9, 10, 13, 19, 20, 23, 29, 30] → s'.wregs r = s.wregs r) ∧
    s'.gprs 28 = BitVec.ofNat 32 (48 - (t + 1)) ∧
    (∀ r : RegIdx, r ≠ 20 → r ≠ 28 → s'.gprs r = s.gprs r) := by
  intro t steps
  have hls_out : LoopEndOutside s.loopStack 417 635 := by rw [hls]; simp [LoopEndOutside]
  have hls_sub : ∀ a b, 417 ≤ a → b ≤ 635 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb; rw [hls]; simp only [LoopEndOutside]; omega
  dsimp only [steps]
  rw [show (if t < 48 then 89 else 0) + 5 = (if t < 48 then 89 else 0) + 4 + 1 by omega]
  rw [runN_add, runN_add]

  -- Conditional expansion -> pc 632
  have h19 :
      let s19 := runN hkdfProg o (if t < 48 then 89 else 0) s
      s19.pc = 632 ∧ s19.halted = false ∧ s19.faulted = false ∧
      s19.callStack = s.callStack ∧ s19.loopStack = s.loopStack ∧
      s19.dmem = s.dmem ∧
      s19.insnCnt = s.insnCnt + (if t < 48 then 89 else 0) ∧
      s19.wregs 31 = 0#256 ∧
      (t + 16 < 64 → getLane32 (s19.wregs 0 ^^^ s19.wregs 1) 0 = (buildSchedule blk)[t + 16]!) ∧
      (∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → s19.wregs r = s.wregs r) ∧
      s19.gprs 28 = BitVec.ofNat 32 (48 - (t + 1)) ∧
      (∀ r : RegIdx, r ≠ 20 → r ≠ 28 → s19.gprs r = s.gprs r) := by
    by_cases hlt : t < 48
    · have hpc1 : s.pc = 631 := by rw [hpc]; simp [t, hlt]
      simp only [hlt, ite_true]
      rw [show (89 : Nat) = 1 + 88 from rfl, runN_add]
      have hcall :
          let sc := runN hkdfProg o 1 s
          sc.pc = pc_sha256_expand_w_word ∧ sc.halted = false ∧ sc.faulted = false ∧
          sc.callStack = 632 :: s.callStack ∧ sc.loopStack = s.loopStack ∧
          sc.dmem = s.dmem ∧ sc.gprs = s.gprs ∧ sc.wregs = s.wregs ∧
          sc.insnCnt = s.insnCnt + 1 := by
        dsimp only
        rw [runN_succ, step_jal_call hhalt hfault (by rw [hpc1]; exact hkdfProg_631) (by rw [hpc1]; decide)
              (loopEndNe_of_outside hls_out (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
        dsimp only [runN, advanceMai]
        exact ⟨rfl, rfl, rfl, by rw [hpc1], rfl, rfl, rfl, rfl, rfl⟩
      generalize hsc_eq : runN hkdfProg o 1 s = sc at hcall ⊢
      rcases hcall with ⟨hpcc, hhc, hfc, hcsc, hlsc, hdmc, hgc, hwc, hcntc⟩
      have hexp := sha256_expand_w_word_spec o sc 632 s.callStack hpcc hhc hfc hcsc (by decide)
        (by rw [hlsc]; exact hls_sub 417 515 (by decide) (by decide))
        (by rw [hwc, hw20]) (by rw [hwc, hw31]) (by rw [hgc, hx21])
      dsimp only at hexp
      rcases hexp with ⟨hpce, hhe, hfe, hcse, hlse, hdme, hcnte, _hmaie, hw31e, hlane0, hwfe, hx28e, hgfe⟩
      refine ⟨hpce, hhe, hfe, hcse, by rw [hlse, hlsc], by rw [hdme, hdmc],
              by simp only [hcnte, hcntc, Nat.add_assoc], hw31e, ?_, ?_, ?_, ?_⟩
      · intro _
        rw [hlane0, hwc,
            hwin.2 6 (by omega) (by omega), hwin.2 1 (by omega) (by omega),
            hwin.1 1 (by omega) (by omega), hwin.1 0 (by omega) (by omega)]
        have e14 : 8 * outer + j + 8 + 6 = t + 14 := by omega
        have e9  : 8 * outer + j + 8 + 1 = t + 9 := by omega
        have e1  : 8 * outer + j + 1 = t + 1 := rfl
        have e0  : 8 * outer + j + 0 = t := by dsimp only [t]; omega
        rw [e14, e9, e1, e0]
        exact (buildSchedule_recurrence blk t hlt).symm
      · intro r hr; rw [hwfe r hr, hwc]
      · rw [hx28e, hgc, hx28]
        have hsub : 48 - (8 * outer + j) = (48 - (t + 1)) + 1 := by dsimp only [t]; omega
        rw [hsub]
        exact bv32_add_neg1 (48 - (t + 1))
      · intro r h20 h28; rw [hgfe r h20 h28, hgc]
    · have hpc2 : s.pc = 632 := by rw [hpc]; simp [t, hlt]
      simp only [hlt, ite_false]
      dsimp only [runN]
      have hz1 : 48 - (8 * outer + j) = 0 := by dsimp only [t] at hlt; omega
      have hz2 : 48 - (t + 1) = 0 := by dsimp only [t] at hlt ⊢; omega
      refine ⟨hpc2, hhalt, hfault, rfl, rfl, rfl, by simp, hw31,
              fun h => by dsimp only [t] at h hlt; omega,
              fun _ _ => rfl, by rw [hx28, hz1, hz2], fun _ _ _ => rfl⟩
  generalize hs19_eq : runN hkdfProg o (if t < 48 then 89 else 0) s = s19 at h19 ⊢
  rcases h19 with ⟨hpc19, hh19, hf19, hcs19, hls19, hdm19, hcnt19, hw31_19, hlane19, hpres19, hx28_19, hgpres19⟩

  -- Shift (pc 632..635, 4 insns -> pc 636)
  have hls19' : LoopEndOutside s19.loopStack 417 635 := by rw [hls19]; exact hls_out
  have h20 :
      let s20 := runN hkdfProg o 4 s19
      s20.pc = 636 ∧ s20.halted = false ∧ s20.faulted = false ∧
      s20.callStack = s.callStack ∧ s20.loopStack = s.loopStack ∧
      s20.dmem = s.dmem ∧ s20.gprs = s19.gprs ∧
      s20.insnCnt = s19.insnCnt + 4 ∧
      s20.wregs 31 = 0#256 ∧
      s20.wregs 21 = bnRshiOp (s.wregs 22) (s.wregs 21) 32 ∧
      s20.wregs 11 = bnRshiOp (s.wregs 12) (s.wregs 11) 32 ∧
      s20.wregs 12 = s.wregs 12 ∧
      s20.wregs 22 = bnRshiOp (s19.wregs 0) (s.wregs 22) 32 ∧
      s20.wregs 1 = s19.wregs 1 ∧
      (∀ r : RegIdx, r ∈ [8, 9, 10, 13, 19, 20, 23, 29, 30] → s20.wregs r = s.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnRshi hh19 hf19 (by rw [hpc19]; exact hkdfProg_632)
          (loopEndNe_of_outside hls19' (by rw [hpc19]; decide) (by rw [hpc19]; decide))]
    dsimp only [advanceMai]; rw [hpc19]; simp only [Nat.reduceAdd]
    sstep step_bnRshi hkdfProg_633 hls19'
    sstep step_bnXor hkdfProg_634 hls19'
    sstep step_bnRshi hkdfProg_635 hls19'
    dsimp only [runN]
    refine ⟨rfl, rfl, rfl, hcs19, hls19, hdm19, rfl, rfl,
            by simp [setW],
            by simp [setW, hpres19 21 (by decide), hpres19 22 (by decide)],
            by simp [setW, hpres19 11 (by decide), hpres19 12 (by decide)],
            by simp [setW, hpres19 12 (by decide)],
            by simp [setW, hpres19 22 (by decide)],
            by simp [setW], ?_⟩
    intro r hr
    have hne : r ≠ 11 ∧ r ≠ 21 ∧ r ≠ 22 ∧ r ≠ 31 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    simp only [setW_ne _ _ _ _ hne.1, setW_ne _ _ _ _ hne.2.1,
      setW_ne _ _ _ _ hne.2.2.1, setW_ne _ _ _ _ hne.2.2.2]
    exact hpres19 r (mem_of_sub (by decide) hr)
  generalize hs20_eq : runN hkdfProg o 4 s19 = s20 at h20 ⊢
  rcases h20 with ⟨hpc20, hh20, hf20, hcs20, hls20, hdm20, hg20, hcnt20, hw31_20,
                   hw21_20, hw11_20, hw12_20, hw22_20, hw1_20, hpres20⟩

  -- Step 636: loop end (`bn.rshi w12, w1, w12 >> 32`)
  have hls20' : s20.loopStack = { startPc := 526, endPc := 636, itersLeft := 8 - j } :: rest := by
    rw [hls20, hls]
  by_cases hj7 : j < 7
  · rw [runN_succ, step_bnRshi_loopEnd_gt1 hh20 hf20 (by rw [hpc20]; exact hkdfProg_636) hls20' hpc20 (by dsimp; omega)]
    dsimp only [runN, advanceMai]
    have hiters : 8 - j - 1 = 8 - (j + 1) := by omega
    refine ⟨by simp [hj7], by simp [hj7, hiters], rfl, rfl, hcs20, hdm20,
            by rw [hcnt20, hcnt19]; omega,
            by simp [setW, hw31_20], ?_, ?_, by rw [hg20, hx28_19], fun r h20 h28 => by rw [hg20, hgpres19 r h20 h28]⟩
    · simp only [setW, ite_true, ite_false,
        show ¬((21 : RegIdx) = 12) by decide, show ¬((11 : RegIdx) = 12) by decide,
        show ¬((22 : RegIdx) = 12) by decide,
        hw21_20, hw11_20, hw22_20, hw12_20, hw1_20]
      exact windowAt_shift hwin hlane19
    · intro r hr
      have hne : r ≠ 12 := by intro h; subst h; simp at hr
      rw [setW_ne _ _ _ _ hne]; exact hpres20 r hr
  · rw [runN_succ, step_bnRshi_loopEnd_eq1 hh20 hf20 (by rw [hpc20]; exact hkdfProg_636) hls20' hpc20 (by dsimp; omega)]
    dsimp only [runN, advanceMai]
    refine ⟨by simp [hj7, hpc20], by simp [hj7], rfl, rfl, hcs20, hdm20,
            by rw [hcnt20, hcnt19]; omega,
            by simp [setW, hw31_20], ?_, ?_, by rw [hg20, hx28_19], fun r h20 h28 => by rw [hg20, hgpres19 r h20 h28]⟩
    · simp only [setW, ite_true, ite_false,
        show ¬((21 : RegIdx) = 12) by decide, show ¬((11 : RegIdx) = 12) by decide,
        show ¬((22 : RegIdx) = 12) by decide,
        hw21_20, hw11_20, hw22_20, hw12_20, hw1_20]
      exact windowAt_shift hwin hlane19
    · intro r hr
      have hne : r ≠ 12 := by intro h; subst h; simp at hr
      rw [setW_ne _ _ _ _ hne]; exact hpres20 r hr

-- ============================================================================
-- Complete inner round (pc 526..636) composing Parts 1 -> 2 -> 3 -> 4!
-- ============================================================================
theorem sha256_inner_round_spec (o : Oracles) (s : State)
    (blk : Fin 16 → Word32) (st : ShaState) (outer j : Nat)
    (rest : List LoopFrame)
    (houter : outer < 8) (hj : j < 8)
    (hpc : s.pc = 526)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : s.loopStack = { startPc := 526, endPc := 636, itersLeft := 8 - j } :: rest)
    (hw20 : s.wregs 20 = lane0Mask)
    (hw31 : s.wregs 31 = 0#256)
    (hst : s.wregs 23 ^^^ s.wregs 13 = packShaState st)
    (hchk : s.wregs 9 = s.wregs 10)
    (hwin : WindowAt (s.wregs 21) (s.wregs 11) (s.wregs 22) (s.wregs 12) (buildSchedule blk) (8 * outer + j))
    (hkwin : KWindowAt (s.wregs 19) outer j)
    (hx21 : s.gprs 21 = 0x2F#32)
    (hx28 : s.gprs 28 = BitVec.ofNat 32 (48 - (8 * outer + j))) :
    let t := 8 * outer + j
    let s' := runN hkdfProg o (innerRoundSteps t) s
    s'.pc = (if j < 7 then 526 else 637) ∧
    s'.loopStack = (if j < 7 then { startPc := 526, endPc := 636, itersLeft := 8 - (j + 1) } :: rest else rest) ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + innerRoundSteps t ∧
    s'.wregs 31 = 0#256 ∧
    s'.wregs 20 = lane0Mask ∧
    s'.wregs 9 = s'.wregs 10 ∧
    (s'.wregs 23 ^^^ s'.wregs 13) = packShaState (sha256Round st (sha256K[t]!) ((buildSchedule blk)[t]!)) ∧
    WindowAt (s'.wregs 21) (s'.wregs 11) (s'.wregs 22) (s'.wregs 12) (buildSchedule blk) (t + 1) ∧
    KWindowAt (s'.wregs 19) outer (j + 1) ∧
    (∀ r : RegIdx, r ∈ [8, 20, 29, 30] → s'.wregs r = s.wregs r) ∧
    s'.gprs 28 = BitVec.ofNat 32 (48 - (t + 1)) ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 20 → r ≠ 28 → s'.gprs r = s.gprs r) := by
  intro t
  have hsteps : innerRoundSteps t = 126 + 41 + 47 + ((if t < 48 then 89 else 0) + 5) := by
    unfold innerRoundSteps; split <;> rfl
  have hls_out : LoopEndOutside s.loopStack 417 635 := by rw [hls]; simp [LoopEndOutside]
  have hw0_lane : getLane32 (s.wregs 21 ^^^ s.wregs 11) 0 = (buildSchedule blk)[t]! := by
    simpa [t] using hwin.1 0 (by omega) (by omega)
  have hk0_lane : getLane32 (s.wregs 19) 0 = sha256K[t]! := by
    simpa [t] using hkwin 0 (by omega)
  dsimp only
  rw [hsteps, runN_add (a := 126 + 41 + 47), runN_add (a := 126 + 41), runN_add (a := 126)]

  have hp1 := innerRound_p1 o s st (sha256K[t]!) ((buildSchedule blk)[t]!) hpc hhalt hfault hls_out hw20 hw31 hst hw0_lane hk0_lane hx21
  dsimp only at hp1
  generalize hsA_eq : runN hkdfProg o 126 s = sA at hp1 ⊢
  rcases hp1 with ⟨hpcA, hhA, hfA, hcsA, hlsA, hdmA, hcntA, ⟨rP1, hres0A, hres1A⟩, hbusyA, hmaj0A, hmaj1A, hmajvA, hpresA, hgA⟩

  have hp2 := innerRound_p2 o sA
    (st.h + bigSigma1 st.e) ((buildSchedule blk)[t]! + ch32 st.e st.f st.g)
    (bigSigma0 st.a + sha256K[t]!) (st.d + sha256K[t]!) (maj32 st.a st.b st.c) rP1
    hpcA hhA hfA (by rw [hlsA]; exact hls_out)
    (by rw [hpresA 20 (by decide), hw20])
    (by rw [hpresA 9 (by decide), hpresA 10 (by decide), hchk])
    hres0A hres1A hbusyA hmaj0A hmaj1A hmajvA (by rw [hgA 21 (by decide), hx21])
  dsimp only at hp2
  generalize hsB_eq : runN hkdfProg o 41 sA = sB at hp2 ⊢
  rcases hp2 with ⟨hpcB, hhB, hfB, hcsB, hlsB, hdmB, hcntB, ⟨rP2, hp2_0B, hp2_1B⟩,
                   hw19B, hw24B, hw14B, hw9B, hw10B, hw31B, hpresB, hgB⟩

  have hp3 := innerRound_p3 o sB st (sha256K[t]!) ((buildSchedule blk)[t]!) rP2 t
    hpcB hhB hfB (by rw [hlsB, hlsA]; exact hls_out)
    (by rw [hpresB 20 (by decide), hpresA 20 (by decide), hw20]) hw31B
    (by rw [hpresB 23 (by decide), hpresB 13 (by decide), hpresA 23 (by decide), hpresA 13 (by decide), hst])
    (by rw [hw24B, hpresB 23 (by decide)])
    (by rw [hw14B, hpresB 13 (by decide)])
    (by rw [hw9B, hw10B]) hp2_0B hp2_1B
    (by rw [hgB 21 (by decide), hgA 21 (by decide), hx21])
    (by rw [hgB 28 (by decide), hgA 28 (by decide), hx28])
  dsimp only at hp3
  generalize hsC_eq : runN hkdfProg o 47 sB = sC at hp3 ⊢
  rcases hp3 with ⟨hpcC, hhC, hfC, hcsC, hlsC, hdmC, hcntC, hstC, hchkC, hw31C, hpresC, hgC⟩

  have hp4 := innerRound_p4 o sC blk outer j rest houter hj
    hpcC hhC hfC (by rw [hlsC, hlsB, hlsA, hls])
    (by rw [hpresC 20 (by decide), hpresB 20 (by decide), hpresA 20 (by decide), hw20]) hw31C
    (by rw [hpresC 21 (by decide), hpresC 11 (by decide), hpresC 22 (by decide), hpresC 12 (by decide),
            hpresB 21 (by decide), hpresB 11 (by decide), hpresB 22 (by decide), hpresB 12 (by decide),
            hpresA 21 (by decide), hpresA 11 (by decide), hpresA 22 (by decide), hpresA 12 (by decide)]
        exact hwin)
    (by rw [hgC 21 (by decide), hgB 21 (by decide), hgA 21 (by decide), hx21])
    (by rw [hgC 28 (by decide), hgB 28 (by decide), hgA 28 (by decide), hx28])
  dsimp only [t] at *
  rcases hp4 with ⟨hpcD, hlsD, hhD, hfD, hcsD, hdmD, hcntD, hw31D, hwinD, hpresD, hx28D, hgD⟩
  refine ⟨hpcD, hlsD, hhD, hfD, by rw [hcsD, hcsC, hcsB, hcsA], by rw [hdmD, hdmC, hdmB, hdmA],
          by rw [hcntD, hcntC, hcntB, hcntA]; omega,
          hw31D,
          by rw [hpresD 20 (by decide), hpresC 20 (by decide), hpresB 20 (by decide), hpresA 20 (by decide), hw20],
          by rw [hpresD 9 (by decide), hpresD 10 (by decide), hchkC],
          by rw [hpresD 23 (by decide), hpresD 13 (by decide), hstC],
          hwinD,
          by rw [hpresD 19 (by decide), hpresC 19 (by decide), hw19B, hpresA 19 (by decide)]; exact kWindowAt_shift hkwin,
          ?_, hx28D, ?_⟩
  · intro r hr
    rw [hpresD r (mem_of_sub (by decide) hr), hpresC r (mem_of_sub (by decide) hr),
        hpresB r (mem_of_sub (by decide) hr), hpresA r (mem_of_sub (by decide) hr)]
  · intro r h7 h20 h28
    rw [hgD r h20 h28, hgC r h20, hgB r h20, hgA r h7]

end OtbnHkdf.Sha256RoundProof
