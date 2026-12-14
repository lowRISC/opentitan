-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  Machine-checked Hoare specifications of all 7 subroutines in `sha256_masked.s`
  directly over the assembled `hkdfProg`:
    1. `bswap32_w23` (11 insns)
    2. `sec_add_start` (6 insns)
    3. `sec_add_finish` (7 + 3 * secAddWaitIters b insns)
    4. `isw_and` (16 insns)
    5. `sha256_ch` (29 insns)
    6. `sha256_maj` (29 insns)
    7. `sha256_expand_w_word` (88 insns)
-/
import OtbnHkdf.Spec
import OtbnHkdf.OtbnISA
import OtbnHkdf.Program
import OtbnHkdf.Lemmas
import OtbnHkdf.SymExec
import OtbnHkdf.SymExecExtra

namespace OtbnHkdf.Sha256Subroutines
open OtbnHkdf.ISA
open OtbnHkdf.Program
open OtbnHkdf.Spec hiding Word32
open OtbnHkdf.Lemmas
open OtbnHkdf.SymExec
open OtbnHkdf.SymExec.StepRules

-- ============================================================================
-- 1. `bswap32_w23` (pc 400..410, 11 instructions, 12 cycles)
-- ============================================================================
theorem bswap32_w23_spec (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_bswap32_w23)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 400 410)
    (hw8 : s.wregs 8 = bswap32MaskVal) :
    let s' := runN hkdfProg o 11 s
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.gprs = s.gprs ∧
    s'.insnCnt = s.insnCnt + 11 ∧
    s'.mai = advanceMai s.mai 12 ∧
    s'.wregs 24 = bswap32Lanes (s.wregs 23) ∧
    (∀ r : RegIdx, r ≠ 23 → r ≠ 24 → r ≠ 25 → s'.wregs r = s.wregs r) := by
  have hpc' : s.pc = 400 := hpc
  dsimp only
  rw [runN_succ, step_bnAnd hhalt hfault (by rw [hpc']; exact hkdfProg_400) (loopEndNe_of_outside hls (by rw [hpc']; decide) (by rw [hpc']; decide))]
  rw [hpc', hw8]; dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; simp only [BitVec.shiftLeft_zero, Nat.reduceAdd]
  sstep step_bnAnd hkdfProg_401 hls
  try simp only [setW_ne _ _ _ _ (show (8 : RegIdx) ≠ 24 by decide), setW_ne _ _ _ _ (show (23 : RegIdx) ≠ 24 by decide), hw8]
  sstep step_bnOr hkdfProg_402 hls
  try simp only [setW_self, setW_ne _ _ _ _ (show (24 : RegIdx) ≠ 25 by decide)]
  sstep step_bnAnd hkdfProg_403 hls
  try simp only [setW_ne _ _ _ _ (show (8 : RegIdx) ≠ 24 by decide), setW_ne _ _ _ _ (show (8 : RegIdx) ≠ 25 by decide),
             setW_ne _ _ _ _ (show (23 : RegIdx) ≠ 24 by decide), setW_ne _ _ _ _ (show (23 : RegIdx) ≠ 25 by decide), hw8]
  sstep step_bnOr hkdfProg_404 hls
  try simp only [setW_self, setW_ne _ _ _ _ (show (24 : RegIdx) ≠ 25 by decide)]
  sstep step_bnAnd hkdfProg_405 hls
  try simp only [setW_ne _ _ _ _ (show (8 : RegIdx) ≠ 24 by decide), setW_ne _ _ _ _ (show (8 : RegIdx) ≠ 25 by decide),
             setW_ne _ _ _ _ (show (23 : RegIdx) ≠ 24 by decide), setW_ne _ _ _ _ (show (23 : RegIdx) ≠ 25 by decide), hw8]
  sstep step_bnOr hkdfProg_406 hls
  try simp only [setW_self, setW_ne _ _ _ _ (show (24 : RegIdx) ≠ 25 by decide)]
  sstep step_bnWsrr_urnd hkdfProg_407 hls
  sstep step_bnWsrr_urnd hkdfProg_408 hls
  sstep step_bnAnd hkdfProg_409 hls
  rw [runN_succ, step_ret (hp := hkdfProg_410)]
  · dsimp only [runN, advanceMai]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_⟩
    · congr 1; try omega
    · simp only [setW_ne _ _ _ _ (show (24 : RegIdx) ≠ 25 by decide),
                 setW_ne _ _ _ _ (show (24 : RegIdx) ≠ 23 by decide), setW_self]
      exact bswap32_w23_alg (s.wregs 23)
    · intro r h23 h24 h25; simp [h23, h24, h25]
  · rfl
  · rfl
  · exact hcs
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)

-- ============================================================================
-- 2. `sec_add_start` (pc 417..422, 6 instructions, busyCycles -> 13 after ret)
-- ============================================================================
theorem sec_add_start_spec (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_sec_add_start)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 417 422)
    (hx21 : s.gprs 21 = 0x2F#32) :
    let s' := runN hkdfProg o 6 s
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.gprs = s.gprs ∧ s'.wregs = s.wregs ∧
    s'.insnCnt = s.insnCnt + 6 ∧
    s'.mai.resS0 = vecAdd32 (s.wregs 0 ^^^ s.wregs 1) (s.wregs 2 ^^^ s.wregs 3) ^^^ o.maiRand s.mai.randIdx ∧
    s'.mai.resS1 = o.maiRand s.mai.randIdx ∧
    s'.mai.busyCycles = 13 ∧
    s'.mai.randIdx = s.mai.randIdx + 1 := by
  have hpc' : s.pc = 417 := hpc
  dsimp only
  rw [runN_succ, step_bnWsrw hhalt hfault (by rw [hpc']; exact hkdfProg_417) (loopEndNe_of_outside hls (by rw [hpc']; decide) (by rw [hpc']; decide))]
  dsimp only [advanceMai]; rw [hpc']; simp only [Nat.reduceAdd]
  sstep step_bnWsrw hkdfProg_418 hls
  sstep step_bnWsrw hkdfProg_419 hls
  sstep step_bnWsrw hkdfProg_420 hls
  rw [runN_succ, step_csrrw_maiCtrl (hp := hkdfProg_421)]
  · dsimp only [advanceMai, maiSecAddBusyCycles]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_ret (hp := hkdfProg_422)]
    · dsimp only [runN, advanceMai]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, rfl, rfl, rfl, rfl⟩
    · rfl
    · rfl
    · exact hcs
    · exact hret
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  · rfl
  · rfl
  · decide
  · decide
  · exact hx21
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)

-- ============================================================================
-- 3. `sec_add_finish` (pc 423..429, exact cycle-accurate spin count)
-- ============================================================================
def secAddWaitIters (b : Nat) : Nat :=
  if b ≤ 1 then 0 else (b + 2) / 4

theorem sec_add_finish_spin1 (o : Oracles) (s : State)
    (hpc : s.pc = pc_sec_add_finish)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 423 429)
    (hbusy : s.mai.busyCycles ≥ 2) :
    let s' := runN hkdfProg o 3 s
    s'.pc = pc_sec_add_finish ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.wregs = s.wregs ∧
    s'.insnCnt = s.insnCnt + 3 ∧
    s'.mai = advanceMai s.mai 4 ∧
    (∀ r : RegIdx, r ≠ 20 → s'.gprs r = s.gprs r) := by
  have hpc' : s.pc = 423 := hpc
  have hgt : s.mai.busyCycles - 1 > 0 := by omega
  dsimp only
  rw [runN_succ, step_csrrs_maiStatus hhalt hfault (by rw [hpc']; exact hkdfProg_423) (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc']; decide) (by rw [hpc']; decide))]
  dsimp only [advanceMai]; rw [hpc']; simp only [hgt, ite_true, Nat.reduceAdd]
  rw [runN_succ, step_andi_reg (hp := hkdfProg_424)]
  · simp only [setX_ne_zero_self (r := 20) (h := by decide), advanceMai, Nat.reduceAdd]
    rw [runN_succ, step_bne_zero (hp := hkdfProg_425)]
    · dsimp only [runN, advanceMai]
      have hcond : (setX (setX s.gprs 20 1#32) 20 (1#32 &&& 0x00000001#32) 20 != 0#32) = true := by
        simp only [setX_ne_zero_self (r := 20) (h := by decide)]; decide
      refine ⟨by rw [hcond]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_⟩
      · congr 1
      · intro r hr; simp [hr]
    · rfl
    · rfl
    · decide
    · decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)

theorem sec_add_finish_exit (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_sec_add_finish)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 423 429)
    (hbusy : s.mai.busyCycles ≤ 1) :
    let s' := runN hkdfProg o 7 s
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + 7 ∧
    s'.mai = { s.mai with busyCycles := 0 } ∧
    s'.wregs 0 = s.mai.resS0 ∧
    s'.wregs 1 = s.mai.resS1 ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 31 → s'.wregs r = s.wregs r) ∧
    (∀ r : RegIdx, r ≠ 20 → s'.gprs r = s.gprs r) := by
  have hpc' : s.pc = 423 := hpc
  have hnot : ¬ (s.mai.busyCycles - 1 > 0) := by omega
  dsimp only
  rw [runN_succ, step_csrrs_maiStatus hhalt hfault (by rw [hpc']; exact hkdfProg_423) (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc']; decide) (by rw [hpc']; decide))]
  dsimp only [advanceMai]; rw [hpc']; simp only [hnot, ite_false, Nat.reduceAdd]
  rw [runN_succ, step_andi_reg (hp := hkdfProg_424)]
  · simp only [setX_ne_zero_self (r := 20) (h := by decide), advanceMai, Nat.reduceAdd]
    rw [runN_succ, step_bne_zero (hp := hkdfProg_425)]
    · dsimp only [advanceMai]
      simp only [setX_ne_zero_self (r := 20) (h := by decide),
                 show ((0#32 &&& 0x00000001#32) != 0#32) = false by decide,
                 Bool.false_eq_true, ite_false, Nat.reduceAdd]
      sstep step_bnWsrr_maiResS0 hkdfProg_426 hls
      sstep step_bnXor hkdfProg_427 hls
      sstep step_bnWsrr_maiResS1 hkdfProg_428 hls
      rw [runN_succ, step_ret (hp := hkdfProg_429)]
      · dsimp only [runN, advanceMai]
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · cases hm : s.mai; rw [hm] at hbusy; dsimp only at hbusy; simp only []; congr 1; omega
        · simp [setW]
        · simp [setW]
        · simp only [setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 1 by decide), setW_self]; bv_decide
        · intro r h0 h1 h31; simp [h0, h1, h31]
        · intro r hr; simp [hr]
      · rfl
      · rfl
      · exact hcs
      · exact hret
      · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    · rfl
    · rfl
    · decide
    · decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)

theorem sec_add_finish_spec (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_sec_add_finish)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 423 429) :
    let n := 7 + 3 * secAddWaitIters s.mai.busyCycles
    let s' := runN hkdfProg o n s
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + n ∧
    s'.mai = { s.mai with busyCycles := 0 } ∧
    s'.wregs 0 = s.mai.resS0 ∧
    s'.wregs 1 = s.mai.resS1 ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 31 → s'.wregs r = s.wregs r) ∧
    (∀ r : RegIdx, r ≠ 20 → s'.gprs r = s.gprs r) := by
  suffices h : ∀ k (s : State),
      secAddWaitIters s.mai.busyCycles = k →
      s.pc = pc_sec_add_finish → s.halted = false → s.faulted = false →
      s.callStack = retPc :: cs → LoopEndOutside s.loopStack 423 429 →
      let s' := runN hkdfProg o (7 + 3 * k) s
      s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧ s'.dmem = s.dmem ∧
      s'.insnCnt = s.insnCnt + (7 + 3 * k) ∧
      s'.mai = { s.mai with busyCycles := 0 } ∧
      s'.wregs 0 = s.mai.resS0 ∧ s'.wregs 1 = s.mai.resS1 ∧ s'.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 31 → s'.wregs r = s.wregs r) ∧
      (∀ r : RegIdx, r ≠ 20 → s'.gprs r = s.gprs r) by
    exact h (secAddWaitIters s.mai.busyCycles) s rfl hpc hhalt hfault hcs hls
  intro k
  induction k with
  | zero =>
    intro s hk hpc hhalt hfault hcs hls
    have hb : s.mai.busyCycles ≤ 1 := by
      unfold secAddWaitIters at hk; split at hk <;> omega
    simpa using sec_add_finish_exit o s retPc cs hpc hhalt hfault hcs hret hls hb
  | succ k ih =>
    intro s hk hpc hhalt hfault hcs hls
    have hb : s.mai.busyCycles ≥ 2 := by
      unfold secAddWaitIters at hk; split at hk <;> omega
    have h1 := sec_add_finish_spin1 o s hpc hhalt hfault hls hb
    rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hw1, hcnt1, hmai1, hg1⟩
    have hsplit : 7 + 3 * (k + 1) = 3 + (7 + 3 * k) := by omega
    dsimp only
    rw [hsplit, runN_add]
    have hk1 : secAddWaitIters (runN hkdfProg o 3 s).mai.busyCycles = k := by
      rw [hmai1]; simp only [advanceMai]
      unfold secAddWaitIters at hk ⊢
      split at hk
      · omega
      · split <;> omega
    have h2 := ih (runN hkdfProg o 3 s) hk1 hpc1 hh1 hf1 (by rw [hcs1, hcs]) (by rw [hls1]; exact hls)
    rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hcnt2, hmai2, hw0, hw1', hw31, hwf, hgf⟩
    refine ⟨hpc2, hh2, hf2, hcs2, by rw [hls2, hls1], by rw [hdm2, hdm1],
            by omega, ?_, by rw [hw0, hmai1]; rfl, by rw [hw1', hmai1]; rfl, hw31,
            fun r a b c => by rw [hwf r a b c, hw1],
            fun r hr => by rw [hgf r hr, hg1 r hr]⟩
    rw [hmai2, hmai1]; rfl

-- ============================================================================
-- 4. `isw_and` (pc 430..445, 16 instructions, 17 cycles)
-- ============================================================================
theorem isw_and_spec (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_isw_and)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 430 445) :
    let s' := runN hkdfProg o 16 s
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.gprs = s.gprs ∧
    s'.insnCnt = s.insnCnt + 16 ∧
    s'.mai = advanceMai s.mai 17 ∧
    (s'.wregs 0 ^^^ s'.wregs 1) = (s.wregs 0 ^^^ s.wregs 1) &&& (s.wregs 2 ^^^ s.wregs 3) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → s'.wregs r = s.wregs r) := by
  have hpc' : s.pc = 430 := hpc
  dsimp only
  rw [runN_succ, step_bnWsrr_urnd hhalt hfault (by rw [hpc']; exact hkdfProg_430) (loopEndNe_of_outside hls (by rw [hpc']; decide) (by rw [hpc']; decide))]
  dsimp only [advanceMai]; rw [hpc']; simp only [Nat.reduceAdd]
  sstep step_bnAnd hkdfProg_431 hls
  sstep step_bnXor hkdfProg_432 hls
  sstep step_bnAnd hkdfProg_433 hls
  sstep step_bnWsrr_urnd hkdfProg_434 hls
  sstep step_bnXor hkdfProg_435 hls
  sstep step_bnWsrr_urnd hkdfProg_436 hls
  sstep step_bnAnd hkdfProg_437 hls
  sstep step_bnXor hkdfProg_438 hls
  sstep step_bnAnd hkdfProg_439 hls
  sstep step_bnWsrr_urnd hkdfProg_440 hls
  sstep step_bnXor hkdfProg_441 hls
  sstep step_bnWsrr_urnd hkdfProg_442 hls
  sstep step_bnWsrr_urnd hkdfProg_443 hls
  sstep step_bnWsrr_urnd hkdfProg_444 hls
  rw [runN_succ, step_ret (hp := hkdfProg_445)]
  · dsimp only [runN, advanceMai]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_⟩
    · congr 1; try omega
    · simp [setW]
      exact isw_and_alg (s.wregs 0) (s.wregs 1) (s.wregs 2) (s.wregs 3) (o.urnd s.urndIdx)
    · intro r h0 h1 h4 h5 h6 h7; simp [h0, h1, h4, h5, h6, h7]
  · rfl
  · rfl
  · exact hcs
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)

-- ============================================================================
-- 5. `sha256_ch` (pc 446..458, 29 instructions, 31 cycles)
-- ============================================================================
theorem sha256_ch_spec (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_sha256_ch)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 430 458)
    (hw20 : s.wregs 20 = lane0Mask) (hw31 : s.wregs 31 = 0#256) :
    let s' := runN hkdfProg o 29 s
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + 29 ∧
    s'.mai = advanceMai s.mai 32 ∧
    s'.wregs 26 &&& lane0Mask = s'.wregs 26 ∧
    s'.wregs 16 &&& lane0Mask = s'.wregs 16 ∧
    (s'.wregs 26 ^^^ s'.wregs 16) =
      (ch32 (getLane32 (s.wregs 0 ^^^ s.wregs 1) 0)
            (getLane32 (s.wregs 23 ^^^ s.wregs 13) 2)
            (getLane32 (s.wregs 23 ^^^ s.wregs 13) 1)).zeroExtend 256 ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 →
                   r ≠ 14 → r ≠ 16 → r ≠ 24 → r ≠ 26 → s'.wregs r = s.wregs r) ∧
    (∀ r : RegIdx, r ≠ 7 → s'.gprs r = s.gprs r) := by
  have hpc' : s.pc = 446 := hpc
  have hsplit : (29 : Nat) = 7 + (16 + 6) := rfl
  dsimp only
  rw [hsplit, runN_add, runN_add]
  have hs1 :
      let s1 := runN hkdfProg o 7 s
      s1.pc = pc_isw_and ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 453 :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.insnCnt = s.insnCnt + 7 ∧ s1.mai = advanceMai s.mai 8 ∧
      s1.wregs 0 = s.wregs 0 ∧ s1.wregs 1 = s.wregs 1 ∧
      s1.wregs 24 = bnRshiOp 0#256 (s.wregs 23) 32 ∧
      s1.wregs 14 = bnRshiOp 0#256 (s.wregs 13) 32 ∧
      s1.wregs 2 = s1.wregs 24 ^^^ (s1.wregs 24 >>> 32) ∧
      s1.wregs 3 = s1.wregs 14 ^^^ (s1.wregs 14 >>> 32) ∧
      s1.wregs 20 = lane0Mask ∧ s1.wregs 31 = 0#256 ∧
      s1.gprs 7 = BitVec.ofNat 32 (retPc * 4) ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 14 → r ≠ 24 → s1.wregs r = s.wregs r) ∧
      (∀ r : RegIdx, r ≠ 7 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_bnRshi hhalt hfault (by rw [hpc']; exact hkdfProg_446) (loopEndNe_of_outside hls (by rw [hpc']; decide) (by rw [hpc']; decide))]
    dsimp only [advanceMai]; rw [hpc', hw31]; simp only [Nat.reduceAdd]
    sstep step_bnXor hkdfProg_447 hls
    sstep step_bnXor hkdfProg_448 hls
    sstep step_bnRshi hkdfProg_449 hls
    sstep step_bnXor hkdfProg_450 hls
    rw [runN_succ, step_addi_pop_x1 (hp := hkdfProg_451) (retPc := retPc)]
    · dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_jal_call (hp := hkdfProg_452)]
      · dsimp only [runN, advanceMai]
        have h31z : (0#256 : Word256) ^^^ 0#256 = 0#256 := by bv_decide
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · congr 1; try omega
        · simp [setW]
        · simp [setW]
        · simp [setW]
        · simp [setW, hw31, h31z]
        · simp [setW]
        · simp [setW, hw31, h31z]
        · simp [setW, hw20]
        · simp [setW, hw31, h31z]
        · simp [setX]
        · intro r h2 h3 h14 h24
          by_cases h31 : r = 31
          · subst h31; simp [hw31, h31z]
          · simp [h2, h3, h14, h24, h31]
        · intro r hr; simp [hr]
      · rfl
      · rfl
      · dsimp only; decide
      · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    · rfl
    · rfl
    · decide
    · decide
    · exact hcs
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  generalize hs1_eq : runN hkdfProg o 7 s = s1 at hs1 ⊢
  rcases hs1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hcnt1, hmai1,
                   hw0_1, hw1_1, hw24_1, hw14_1, hw2_1, hw3_1, hw20_1, hw31_1, hg7_1, hwf1, hgf1⟩
  have hls_isw : LoopEndOutside s1.loopStack 430 445 := by
    rw [hls1]; cases h : s.loopStack with
    | nil => trivial
    | cons top _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  have hisw := isw_and_spec o s1 453 cs hpc1 hh1 hf1 hcs1 (by decide) hls_isw
  generalize hs2_eq : runN hkdfProg o 16 s1 = s2 at hisw ⊢
  rcases hisw with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hg2, hcnt2, hmai2, hx2, hwf2⟩
  have hw20_2 : s2.wregs 20 = lane0Mask := by
    rw [hwf2 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw20_1]
  have hw31_2 : s2.wregs 31 = 0#256 := by
    rw [hwf2 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw31_1]
  have hw24_2 : s2.wregs 24 = bnRshiOp 0#256 (s.wregs 23) 32 := by
    rw [hwf2 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw24_1]
  have hw14_2 : s2.wregs 14 = bnRshiOp 0#256 (s.wregs 13) 32 := by
    rw [hwf2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw14_1]
  have hg7_2 : s2.gprs 7 = BitVec.ofNat 32 (retPc * 4) := by rw [hg2, hg7_1]
  have hls2' : LoopEndOutside s2.loopStack 430 458 := by rw [hls2, hls1]; exact hls
  rw [runN_succ, step_bnXor hh2 hf2 (by rw [hpc2]; exact hkdfProg_453) (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
  dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc2]; simp only [BitVec.shiftLeft_zero, Nat.reduceAdd]
  sstep step_bnAnd hkdfProg_454 hls2'
  sstep step_bnXor hkdfProg_455 hls2'
  sstep step_bnXor hkdfProg_456 hls2'
  sstep step_bnAnd hkdfProg_457 hls2'
  rw [runN_succ, step_jalr_reg (hp := hkdfProg_458)]
  · dsimp only [runN, advanceMai]
    have h31z : (0#256 : Word256) ^^^ 0#256 = 0#256 := by bv_decide
    refine ⟨rfl, rfl, rfl, hcs2, by rw [hls2, hls1], by rw [hdm2, hdm1], by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmai2, hmai1]; simp only [advanceMai]; congr 1; try omega
    · simp only [setW_self, hw20_2,
                 setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 16 by decide),
                 setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 31 by decide),
                 setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 26 by decide)]
      bv_decide
    · simp only [setW_self, hw20_2,
                 setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 16 by decide),
                 setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
                 setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 26 by decide)]
      bv_decide
    · simp only [setW_self, hw20_2,
                 setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 16 by decide),
                 setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 31 by decide),
                 setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 16 by decide),
                 setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 26 by decide),
                 setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
                 setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 26 by decide),
                 setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 31 by decide),
                 setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 26 by decide),
                 setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 31 by decide)]
      have hch : (((s2.wregs 0 ^^^ s2.wregs 24) &&& lane0Mask) ^^^
                  ((s2.wregs 1 ^^^ s2.wregs 14) &&& lane0Mask)) =
                 (((s2.wregs 0 ^^^ s2.wregs 1) ^^^ (s2.wregs 24 ^^^ s2.wregs 14)) &&& lane0Mask) := by
        bv_decide
      rw [hch, hx2, hw0_1, hw1_1, hw2_1, hw3_1, hw24_2, hw14_2, hw24_1, hw14_1]
      have hcalg :
          ((((s.wregs 0 ^^^ s.wregs 1) &&&
             ((bnRshiOp 0#256 (s.wregs 23) 32 ^^^ (bnRshiOp 0#256 (s.wregs 23) 32 >>> 32)) ^^^
              (bnRshiOp 0#256 (s.wregs 13) 32 ^^^ (bnRshiOp 0#256 (s.wregs 13) 32 >>> 32)))) ^^^
            (bnRshiOp 0#256 (s.wregs 23) 32 ^^^ bnRshiOp 0#256 (s.wregs 13) 32)) &&& lane0Mask) =
          (ch32 (getLane32 (s.wregs 0 ^^^ s.wregs 1) 0)
                (getLane32 (s.wregs 23 ^^^ s.wregs 13) 2)
                (getLane32 (s.wregs 23 ^^^ s.wregs 13) 1)).zeroExtend 256 := by
        unfold bnRshiOp lane0Mask ch32 getLane32; bv_decide
      exact hcalg
    · intro r h0 h1 h2 h3 h4 h5 h6 h7 h14 h16 h24 h26
      by_cases h31 : r = 31
      · subst h31; simp [hw31, hw31_2, h31z]
      · simp only [setW_ne _ _ _ _ h16, setW_ne _ _ _ _ h31, setW_ne _ _ _ _ h26]
        rw [hwf2 r h0 h1 h4 h5 h6 h7, hwf1 r h2 h3 h14 h24]
    · intro r hr; rw [hg2, hgf1 r hr]
  · rfl
  · rfl
  · decide
  · decide
  · exact hg7_2
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide)

-- ============================================================================
-- 6. `sha256_maj` (pc 459..471, 29 instructions, 31 cycles)
-- ============================================================================
theorem sha256_maj_spec (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_sha256_maj)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 430 471)
    (hw20 : s.wregs 20 = lane0Mask) (hw31 : s.wregs 31 = 0#256) :
    let s' := runN hkdfProg o 29 s
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + 29 ∧
    s'.mai = advanceMai s.mai 32 ∧
    s'.wregs 26 &&& lane0Mask = s'.wregs 26 ∧
    s'.wregs 16 &&& lane0Mask = s'.wregs 16 ∧
    (s'.wregs 26 ^^^ s'.wregs 16) =
      (maj32 (getLane32 (s.wregs 24 ^^^ s.wregs 14) 0)
             (getLane32 (s.wregs 23 ^^^ s.wregs 13) 6)
             (getLane32 (s.wregs 23 ^^^ s.wregs 13) 5)).zeroExtend 256 ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 →
                   r ≠ 16 → r ≠ 26 → s'.wregs r = s.wregs r) ∧
    (∀ r : RegIdx, r ≠ 7 → s'.gprs r = s.gprs r) := by
  have hpc' : s.pc = 459 := hpc
  have hsplit : (29 : Nat) = 7 + (16 + 6) := rfl
  dsimp only
  rw [hsplit, runN_add, runN_add]
  have hs1 :
      let s1 := runN hkdfProg o 7 s
      s1.pc = pc_isw_and ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 466 :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.insnCnt = s.insnCnt + 7 ∧ s1.mai = advanceMai s.mai 8 ∧
      s1.wregs 0 = s.wregs 24 ^^^ (s.wregs 23 >>> 192) ∧
      s1.wregs 2 = s.wregs 24 ^^^ (s.wregs 23 >>> 160) ∧
      s1.wregs 1 = s.wregs 14 ^^^ (s.wregs 13 >>> 192) ∧
      s1.wregs 3 = s.wregs 14 ^^^ (s.wregs 13 >>> 160) ∧
      s1.wregs 24 = s.wregs 24 ∧ s1.wregs 14 = s.wregs 14 ∧
      s1.wregs 20 = lane0Mask ∧ s1.wregs 31 = 0#256 ∧
      s1.gprs 7 = BitVec.ofNat 32 (retPc * 4) ∧
      (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → s1.wregs r = s.wregs r) ∧
      (∀ r : RegIdx, r ≠ 7 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_bnXor hhalt hfault (by rw [hpc']; exact hkdfProg_459) (loopEndNe_of_outside hls (by rw [hpc']; decide) (by rw [hpc']; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc']; simp only [Nat.reduceAdd]
    sstep step_bnXor hkdfProg_460 hls
    sstep step_bnXor hkdfProg_461 hls
    sstep step_bnXor hkdfProg_462 hls
    sstep step_bnXor hkdfProg_463 hls
    rw [runN_succ, step_addi_pop_x1 (hp := hkdfProg_464) (retPc := retPc)]
    · dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_jal_call (hp := hkdfProg_465)]
      · dsimp only [runN, advanceMai]
        have h31z : (0#256 : Word256) ^^^ 0#256 = 0#256 := by bv_decide
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · congr 1; try omega
        · simp [setW]
        · simp [setW]
        · simp [setW]
        · simp [setW]
        · simp [setW]
        · simp [setW]
        · simp [setW, hw20]
        · simp [setW, hw31, h31z]
        · simp [setX]
        · intro r h0 h1 h2 h3
          by_cases h31 : r = 31
          · subst h31; simp [hw31, h31z]
          · simp [h0, h1, h2, h3, h31]
        · intro r hr; simp [hr]
      · rfl
      · rfl
      · dsimp only; decide
      · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    · rfl
    · rfl
    · decide
    · decide
    · exact hcs
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  generalize hs1_eq : runN hkdfProg o 7 s = s1 at hs1 ⊢
  rcases hs1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hcnt1, hmai1,
                   hw0_1, hw2_1, hw1_1, hw3_1, hw24_1, hw14_1, hw20_1, hw31_1, hg7_1, hwf1, hgf1⟩
  have hls_isw : LoopEndOutside s1.loopStack 430 445 := by
    rw [hls1]; cases h : s.loopStack with
    | nil => trivial
    | cons top _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  have hisw := isw_and_spec o s1 466 cs hpc1 hh1 hf1 hcs1 (by decide) hls_isw
  generalize hs2_eq : runN hkdfProg o 16 s1 = s2 at hisw ⊢
  rcases hisw with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hg2, hcnt2, hmai2, hx2, hwf2⟩
  have hw20_2 : s2.wregs 20 = lane0Mask := by
    rw [hwf2 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw20_1]
  have hw31_2 : s2.wregs 31 = 0#256 := by
    rw [hwf2 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw31_1]
  have hw24_2 : s2.wregs 24 = s.wregs 24 := by
    rw [hwf2 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw24_1]
  have hw14_2 : s2.wregs 14 = s.wregs 14 := by
    rw [hwf2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw14_1]
  have hg7_2 : s2.gprs 7 = BitVec.ofNat 32 (retPc * 4) := by rw [hg2, hg7_1]
  have hls2' : LoopEndOutside s2.loopStack 430 471 := by rw [hls2, hls1]; exact hls
  rw [runN_succ, step_bnXor hh2 hf2 (by rw [hpc2]; exact hkdfProg_466) (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
  dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc2]; simp only [BitVec.shiftLeft_zero, Nat.reduceAdd]
  sstep step_bnAnd hkdfProg_467 hls2'
  sstep step_bnXor hkdfProg_468 hls2'
  sstep step_bnXor hkdfProg_469 hls2'
  sstep step_bnAnd hkdfProg_470 hls2'
  rw [runN_succ, step_jalr_reg (hp := hkdfProg_471)]
  · dsimp only [runN, advanceMai]
    have h31z : (0#256 : Word256) ^^^ 0#256 = 0#256 := by bv_decide
    refine ⟨rfl, rfl, rfl, hcs2, by rw [hls2, hls1], by rw [hdm2, hdm1], by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmai2, hmai1]; simp only [advanceMai]; congr 1; try omega
    · simp only [setW_self, hw20_2,
                 setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 16 by decide),
                 setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 31 by decide),
                 setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 26 by decide)]
      bv_decide
    · simp only [setW_self, hw20_2,
                 setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 16 by decide),
                 setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
                 setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 26 by decide)]
      bv_decide
    · simp only [setW_self, hw20_2,
                 setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 16 by decide),
                 setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 31 by decide),
                 setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 16 by decide),
                 setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 26 by decide),
                 setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
                 setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 26 by decide),
                 setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 31 by decide),
                 setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 26 by decide),
                 setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 31 by decide)]
      have hmaj : (((s2.wregs 0 ^^^ s2.wregs 24) &&& lane0Mask) ^^^
                   ((s2.wregs 1 ^^^ s2.wregs 14) &&& lane0Mask)) =
                  (((s2.wregs 0 ^^^ s2.wregs 1) ^^^ (s2.wregs 24 ^^^ s2.wregs 14)) &&& lane0Mask) := by
        bv_decide
      rw [hmaj, hx2, hw0_1, hw1_1, hw2_1, hw3_1, hw24_2, hw14_2]
      have hmalg :
          (((((s.wregs 24 ^^^ (s.wregs 23 >>> 192)) ^^^ (s.wregs 14 ^^^ (s.wregs 13 >>> 192))) &&&
             ((s.wregs 24 ^^^ (s.wregs 23 >>> 160)) ^^^ (s.wregs 14 ^^^ (s.wregs 13 >>> 160)))) ^^^
            (s.wregs 24 ^^^ s.wregs 14)) &&& lane0Mask) =
          (maj32 (getLane32 (s.wregs 24 ^^^ s.wregs 14) 0)
                 (getLane32 (s.wregs 23 ^^^ s.wregs 13) 6)
                 (getLane32 (s.wregs 23 ^^^ s.wregs 13) 5)).zeroExtend 256 := by
        unfold lane0Mask maj32 getLane32; bv_decide
      exact hmalg
    · intro r h0 h1 h2 h3 h4 h5 h6 h7 h16 h26
      by_cases h31 : r = 31
      · subst h31; simp [hw31, hw31_2, h31z]
      · simp only [setW_ne _ _ _ _ h16, setW_ne _ _ _ _ h31, setW_ne _ _ _ _ h26]
        rw [hwf2 r h0 h1 h4 h5 h6 h7, hwf1 r h0 h1 h2 h3]
    · intro r hr; rw [hg2, hgf1 r hr]
  · rfl
  · rfl
  · decide
  · decide
  · exact hg7_2
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide)


-- ============================================================================
-- 7. `sha256_expand_w_word` (pc 472..515, 88 instructions)
-- ============================================================================
theorem smallSigma1_xor (a b : Word32) :
    smallSigma1 (a ^^^ b) = smallSigma1 a ^^^ smallSigma1 b := by
  unfold smallSigma1 rotr32; bv_decide

theorem smallSigma0_xor (a b : Word32) :
    smallSigma0 (a ^^^ b) = smallSigma0 a ^^^ smallSigma0 b := by
  unfold smallSigma0 rotr32; bv_decide

theorem zeroExtend_and_lane0Mask (x : Word32) :
    x.zeroExtend 256 &&& lane0Mask = x.zeroExtend 256 := by
  unfold lane0Mask; bv_decide

theorem getLane32_zeroExtend (x : Word32) :
    getLane32 (x.zeroExtend 256) 0 = x := by
  unfold getLane32; bv_decide

theorem sha256_expand_w_word_spec (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_sha256_expand_w_word)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 417 515)
    (hw20 : s.wregs 20 = lane0Mask) (hw31 : s.wregs 31 = 0#256)
    (hx21 : s.gprs 21 = 0x2F#32) :
    let s' := runN hkdfProg o 88 s
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + 88 ∧
    s'.mai.busyCycles = 0 ∧
    s'.wregs 31 = 0#256 ∧
    getLane32 (s'.wregs 0 ^^^ s'.wregs 1) 0 =
      smallSigma1 (getLane32 (s.wregs 22 ^^^ s.wregs 12) 6) +
      getLane32 (s.wregs 22 ^^^ s.wregs 12) 1 +
      smallSigma0 (getLane32 (s.wregs 21 ^^^ s.wregs 11) 1) +
      getLane32 (s.wregs 21 ^^^ s.wregs 11) 0 ∧
    (∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → s'.wregs r = s.wregs r) ∧
    s'.gprs 28 = s.gprs 28 + 0xffffffff#32 ∧
    (∀ r : RegIdx, r ≠ 20 → r ≠ 28 → s'.gprs r = s.gprs r) := by
  have hpc' : s.pc = 472 := hpc
  have h31z : (0#256 : Word256) ^^^ 0#256 = 0#256 := by bv_decide
  have hsplit : (88 : Nat) = 8 + (8 + (7 + (7 + (8 + (6 + (1 + (16 + (4 + (6 + (1 + 16)))))))))) := rfl
  dsimp only
  rw [hsplit, runN_add, runN_add, runN_add, runN_add, runN_add, runN_add, runN_add, runN_add, runN_add, runN_add, runN_add]
  -- Chunk A (472..479, 8 steps): x28 -= 1, w27 = sigma1(w22[6])
  have hA :
      let sA := runN hkdfProg o 8 s
      sA.pc = 480 ∧ sA.halted = false ∧ sA.faulted = false ∧
      sA.callStack = retPc :: cs ∧ sA.loopStack = s.loopStack ∧ sA.dmem = s.dmem ∧
      sA.insnCnt = s.insnCnt + 8 ∧
      sA.wregs 27 = (smallSigma1 (getLane32 (s.wregs 22) 6)).zeroExtend 256 ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 24 → r ≠ 25 → r ≠ 26 → r ≠ 27 → sA.wregs r = s.wregs r) ∧
      sA.gprs 28 = s.gprs 28 + 0xffffffff#32 ∧
      (∀ r : RegIdx, r ≠ 28 → sA.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_addi_reg hhalt hfault (by rw [hpc']; exact hkdfProg_472) (by decide) (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc']; decide) (by rw [hpc']; decide))]
    dsimp only [advanceMai]; rw [hpc']; simp only [show ¬((28 : RegIdx).val = 0) by decide, ite_false, Nat.reduceAdd]
    sstep step_bnAnd hkdfProg_473 hls
    sstep step_bnRshi hkdfProg_474 hls
    sstep step_bnRshi hkdfProg_475 hls
    sstep step_bnRshi hkdfProg_476 hls
    sstep step_bnRshi hkdfProg_477 hls
    sstep step_bnXor hkdfProg_478 hls
    sstep step_bnXor hkdfProg_479 hls
    dsimp only [runN]
    refine ⟨rfl, rfl, rfl, hcs, rfl, rfl, by omega, ?_, ?_, ?_, ?_⟩
    · simp only [setW, hw20, hw31, Fin.ext_iff, ite_true, ite_false,
                 show ¬((27 : RegIdx) = 2) by decide, show ¬((27 : RegIdx) = 24) by decide,
                 show ¬((27 : RegIdx) = 25) by decide, show ¬((27 : RegIdx) = 26) by decide,
                 show ¬((25 : RegIdx) = 26) by decide, show ¬((25 : RegIdx) = 2) by decide,
                 show ¬((26 : RegIdx) = 2) by decide, show ¬((26 : RegIdx) = 25) by decide,
                 show ¬((24 : RegIdx) = 25) by decide, show ¬((24 : RegIdx) = 26) by decide,
                 show ¬((24 : RegIdx) = 2) by decide, show ¬((31 : RegIdx) = 24) by decide,
                 show ¬((31 : RegIdx) = 25) by decide, show ¬((31 : RegIdx) = 26) by decide,
                 show ¬((31 : RegIdx) = 2) by decide, show ¬((2 : RegIdx) = 25) by decide,
                 show ¬((2 : RegIdx) = 26) by decide, show ¬((2 : RegIdx) = 27) by decide]
      exact otbn_smallSigma1_alg (s.wregs 22)
    · intro r h2 h24 h25 h26 h27; simp [setW, h2, h24, h25, h26, h27]
    · simp [setX]
    · intro r hr; simp [setX, hr]
  generalize hsA_eq : runN hkdfProg o 8 s = sA at hA ⊢
  rcases hA with ⟨hpcA, hhA, hfA, hcsA, hlsA, hdmA, hcntA, hw27A, hwfA, hg28A, hgfA⟩
  have hlsA' : LoopEndOutside sA.loopStack 417 515 := by rw [hlsA]; exact hls
  have hw20A : sA.wregs 20 = lane0Mask := by rw [hwfA 20 (by decide) (by decide) (by decide) (by decide) (by decide), hw20]
  have hw31A : sA.wregs 31 = 0#256 := by rw [hwfA 31 (by decide) (by decide) (by decide) (by decide) (by decide), hw31]
  have hw21A : sA.wregs 21 = s.wregs 21 := hwfA 21 (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Chunk B (480..487, 8 steps): w28 = sigma0(w21[1]), w31 = 0
  have hB :
      let sB := runN hkdfProg o 8 sA
      sB.pc = 488 ∧ sB.halted = false ∧ sB.faulted = false ∧
      sB.callStack = retPc :: cs ∧ sB.loopStack = s.loopStack ∧ sB.dmem = s.dmem ∧
      sB.insnCnt = s.insnCnt + 16 ∧ sB.gprs = sA.gprs ∧
      sB.wregs 28 = (smallSigma0 (getLane32 (s.wregs 21) 1)).zeroExtend 256 ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 24 → r ≠ 25 → r ≠ 26 → r ≠ 28 → sB.wregs r = sA.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnAnd hhA hfA (by rw [hpcA]; exact hkdfProg_480) (loopEndNe_of_outside hlsA' (by rw [hpcA]; decide) (by rw [hpcA]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpcA, hw20A, hw21A]; simp only [Nat.reduceAdd]
    sstep step_bnRshi hkdfProg_481 hlsA'
    sstep step_bnRshi hkdfProg_482 hlsA'
    sstep step_bnRshi hkdfProg_483 hlsA'
    sstep step_bnRshi hkdfProg_484 hlsA'
    sstep step_bnXor hkdfProg_485 hlsA'
    sstep step_bnXor hkdfProg_486 hlsA'
    sstep step_bnXor hkdfProg_487 hlsA'
    dsimp only [runN]
    refine ⟨rfl, rfl, rfl, hcsA, hlsA, hdmA, by omega, rfl, ?_, ?_⟩
    · simp only [setW, hw31A, Fin.ext_iff, ite_true, ite_false,
                 show ¬((28 : RegIdx) = 31) by decide, show ¬((28 : RegIdx) = 2) by decide,
                 show ¬((28 : RegIdx) = 24) by decide, show ¬((28 : RegIdx) = 25) by decide,
                 show ¬((28 : RegIdx) = 26) by decide, show ¬((25 : RegIdx) = 26) by decide,
                 show ¬((25 : RegIdx) = 2) by decide, show ¬((26 : RegIdx) = 2) by decide,
                 show ¬((26 : RegIdx) = 25) by decide, show ¬((24 : RegIdx) = 25) by decide,
                 show ¬((24 : RegIdx) = 26) by decide, show ¬((24 : RegIdx) = 2) by decide,
                 show ¬((31 : RegIdx) = 24) by decide, show ¬((31 : RegIdx) = 25) by decide,
                 show ¬((31 : RegIdx) = 26) by decide, show ¬((31 : RegIdx) = 2) by decide,
                 show ¬((2 : RegIdx) = 25) by decide, show ¬((2 : RegIdx) = 26) by decide,
                 show ¬((2 : RegIdx) = 28) by decide]
      exact otbn_smallSigma0_alg (s.wregs 21)
    · intro r h2 h24 h25 h26 h28
      by_cases h31 : r = 31
      · subst h31; simp [setW, hw31A, h31z]
      · simp [setW, h2, h24, h25, h26, h28, h31]
  generalize hsB_eq : runN hkdfProg o 8 sA = sB at hB ⊢
  rcases hB with ⟨hpcB, hhB, hfB, hcsB, hlsB, hdmB, hcntB, hgB, hw28B, hwfB⟩
  have hlsB' : LoopEndOutside sB.loopStack 417 515 := by rw [hlsB]; exact hls
  have hw20B : sB.wregs 20 = lane0Mask := by rw [hwfB 20 (by decide) (by decide) (by decide) (by decide) (by decide), hw20A]
  have hw31B : sB.wregs 31 = 0#256 := by rw [hwfB 31 (by decide) (by decide) (by decide) (by decide) (by decide), hw31A]
  have hw12B : sB.wregs 12 = s.wregs 12 := by
    rw [hwfB 12 (by decide) (by decide) (by decide) (by decide) (by decide),
        hwfA 12 (by decide) (by decide) (by decide) (by decide) (by decide)]
  -- Chunk C (488..494, 7 steps): w17 = sigma1(w12[6])
  have hC :
      let sC := runN hkdfProg o 7 sB
      sC.pc = 495 ∧ sC.halted = false ∧ sC.faulted = false ∧
      sC.callStack = retPc :: cs ∧ sC.loopStack = s.loopStack ∧ sC.dmem = s.dmem ∧
      sC.insnCnt = s.insnCnt + 23 ∧ sC.gprs = sA.gprs ∧
      sC.wregs 17 = (smallSigma1 (getLane32 (s.wregs 12) 6)).zeroExtend 256 ∧
      (∀ r : RegIdx, r ≠ 3 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → sC.wregs r = sB.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnAnd hhB hfB (by rw [hpcB]; exact hkdfProg_488) (loopEndNe_of_outside hlsB' (by rw [hpcB]; decide) (by rw [hpcB]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpcB, hw20B, hw12B]; simp only [Nat.reduceAdd]
    sstep step_bnRshi hkdfProg_489 hlsB'
    sstep step_bnRshi hkdfProg_490 hlsB'
    sstep step_bnRshi hkdfProg_491 hlsB'
    sstep step_bnRshi hkdfProg_492 hlsB'
    sstep step_bnXor hkdfProg_493 hlsB'
    sstep step_bnXor hkdfProg_494 hlsB'
    dsimp only [runN]
    refine ⟨rfl, rfl, rfl, hcsB, hlsB, hdmB, by omega, hgB, ?_, ?_⟩
    · simp only [setW, hw31B, Fin.ext_iff, ite_true, ite_false,
                 show ¬((17 : RegIdx) = 3) by decide, show ¬((17 : RegIdx) = 14) by decide,
                 show ¬((17 : RegIdx) = 15) by decide, show ¬((17 : RegIdx) = 16) by decide,
                 show ¬((15 : RegIdx) = 16) by decide, show ¬((15 : RegIdx) = 3) by decide,
                 show ¬((16 : RegIdx) = 3) by decide, show ¬((16 : RegIdx) = 15) by decide,
                 show ¬((14 : RegIdx) = 15) by decide, show ¬((14 : RegIdx) = 16) by decide,
                 show ¬((14 : RegIdx) = 3) by decide, show ¬((31 : RegIdx) = 14) by decide,
                 show ¬((31 : RegIdx) = 15) by decide, show ¬((31 : RegIdx) = 16) by decide,
                 show ¬((31 : RegIdx) = 3) by decide, show ¬((3 : RegIdx) = 15) by decide,
                 show ¬((3 : RegIdx) = 16) by decide, show ¬((3 : RegIdx) = 17) by decide]
      exact otbn_smallSigma1_alg (s.wregs 12)
    · intro r h3 h14 h15 h16 h17; simp [setW, h3, h14, h15, h16, h17]
  generalize hsC_eq : runN hkdfProg o 7 sB = sC at hC ⊢
  rcases hC with ⟨hpcC, hhC, hfC, hcsC, hlsC, hdmC, hcntC, hgC, hw17C, hwfC⟩
  have hlsC' : LoopEndOutside sC.loopStack 417 515 := by rw [hlsC]; exact hls
  have hw20C : sC.wregs 20 = lane0Mask := by rw [hwfC 20 (by decide) (by decide) (by decide) (by decide) (by decide), hw20B]
  have hw31C : sC.wregs 31 = 0#256 := by rw [hwfC 31 (by decide) (by decide) (by decide) (by decide) (by decide), hw31B]
  have hw11C : sC.wregs 11 = s.wregs 11 := by
    rw [hwfC 11 (by decide) (by decide) (by decide) (by decide) (by decide),
        hwfB 11 (by decide) (by decide) (by decide) (by decide) (by decide),
        hwfA 11 (by decide) (by decide) (by decide) (by decide) (by decide)]
  -- Chunk D (495..501, 7 steps): w18 = sigma0(w11[1])
  have hD :
      let sD := runN hkdfProg o 7 sC
      sD.pc = 502 ∧ sD.halted = false ∧ sD.faulted = false ∧
      sD.callStack = retPc :: cs ∧ sD.loopStack = s.loopStack ∧ sD.dmem = s.dmem ∧
      sD.insnCnt = s.insnCnt + 30 ∧ sD.gprs = sA.gprs ∧
      sD.wregs 18 = (smallSigma0 (getLane32 (s.wregs 11) 1)).zeroExtend 256 ∧
      (∀ r : RegIdx, r ≠ 3 → r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 18 → sD.wregs r = sC.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnAnd hhC hfC (by rw [hpcC]; exact hkdfProg_495) (loopEndNe_of_outside hlsC' (by rw [hpcC]; decide) (by rw [hpcC]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpcC, hw20C, hw11C]; simp only [Nat.reduceAdd]
    sstep step_bnRshi hkdfProg_496 hlsC'
    sstep step_bnRshi hkdfProg_497 hlsC'
    sstep step_bnRshi hkdfProg_498 hlsC'
    sstep step_bnRshi hkdfProg_499 hlsC'
    sstep step_bnXor hkdfProg_500 hlsC'
    sstep step_bnXor hkdfProg_501 hlsC'
    dsimp only [runN]
    refine ⟨rfl, rfl, rfl, hcsC, hlsC, hdmC, by omega, hgC, ?_, ?_⟩
    · simp only [setW, hw31C, Fin.ext_iff, ite_true, ite_false,
                 show ¬((18 : RegIdx) = 3) by decide, show ¬((18 : RegIdx) = 14) by decide,
                 show ¬((18 : RegIdx) = 15) by decide, show ¬((18 : RegIdx) = 16) by decide,
                 show ¬((15 : RegIdx) = 16) by decide, show ¬((15 : RegIdx) = 3) by decide,
                 show ¬((16 : RegIdx) = 3) by decide, show ¬((16 : RegIdx) = 15) by decide,
                 show ¬((14 : RegIdx) = 15) by decide, show ¬((14 : RegIdx) = 16) by decide,
                 show ¬((14 : RegIdx) = 3) by decide, show ¬((31 : RegIdx) = 14) by decide,
                 show ¬((31 : RegIdx) = 15) by decide, show ¬((31 : RegIdx) = 16) by decide,
                 show ¬((31 : RegIdx) = 3) by decide, show ¬((3 : RegIdx) = 15) by decide,
                 show ¬((3 : RegIdx) = 16) by decide, show ¬((3 : RegIdx) = 18) by decide]
      exact otbn_smallSigma0_alg (s.wregs 11)
    · intro r h3 h14 h15 h16 h18; simp [setW, h3, h14, h15, h16, h18]
  generalize hsD_eq : runN hkdfProg o 7 sC = sD at hD ⊢
  rcases hD with ⟨hpcD, hhD, hfD, hcsD, hlsD, hdmD, hcntD, hgD, hw18D, hwfD⟩
  have hlsD' : LoopEndOutside sD.loopStack 417 515 := by rw [hlsD]; exact hls
  -- Recover preserved registers in sD
  have hpresD : ∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → sD.wregs r = s.wregs r := by
    intro r hr
    have hD_C := hwfD r (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)
    have hC_B := hwfC r (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)
    have hB_A := hwfB r (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)
    have hA_s := hwfA r (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)
    rw [hD_C, hC_B, hB_A, hA_s]
  have hw27D : sD.wregs 27 = (smallSigma1 (getLane32 (s.wregs 22) 6)).zeroExtend 256 := by
    rw [hwfD 27 (by decide) (by decide) (by decide) (by decide) (by decide),
        hwfC 27 (by decide) (by decide) (by decide) (by decide) (by decide),
        hwfB 27 (by decide) (by decide) (by decide) (by decide) (by decide), hw27A]
  have hw28D : sD.wregs 28 = (smallSigma0 (getLane32 (s.wregs 21) 1)).zeroExtend 256 := by
    rw [hwfD 28 (by decide) (by decide) (by decide) (by decide) (by decide),
        hwfC 28 (by decide) (by decide) (by decide) (by decide) (by decide), hw28B]
  have hw17D : sD.wregs 17 = (smallSigma1 (getLane32 (s.wregs 12) 6)).zeroExtend 256 := by
    rw [hwfD 17 (by decide) (by decide) (by decide) (by decide) (by decide), hw17C]
  have hw20D : sD.wregs 20 = lane0Mask := by rw [hpresD 20 (by decide), hw20]
  have hw21D : sD.wregs 21 = s.wregs 21 := hpresD 21 (by decide)
  have hw22D : sD.wregs 22 = s.wregs 22 := hpresD 22 (by decide)
  have hw11D : sD.wregs 11 = s.wregs 11 := hpresD 11 (by decide)
  have hw12D : sD.wregs 12 = s.wregs 12 := hpresD 12 (by decide)
  -- Chunk E (502..509, 8 steps): pack w0, w2, w1, w3 + jal x1, sec_add_start
  have hE :
      let sE := runN hkdfProg o 8 sD
      sE.pc = pc_sec_add_start ∧ sE.halted = false ∧ sE.faulted = false ∧
      sE.callStack = 510 :: retPc :: cs ∧ sE.loopStack = s.loopStack ∧ sE.dmem = s.dmem ∧
      sE.insnCnt = s.insnCnt + 38 ∧ sE.gprs = sA.gprs ∧
      sE.wregs 0 = sD.wregs 27 ||| (sD.wregs 28 <<< 32) ∧
      sE.wregs 2 = (lane0Mask &&& (s.wregs 22 >>> 32)) ||| (s.wregs 21 <<< 32) ∧
      sE.wregs 1 = sD.wregs 17 ||| (sD.wregs 18 <<< 32) ∧
      sE.wregs 3 = (lane0Mask &&& (s.wregs 12 >>> 32)) ||| (s.wregs 11 <<< 32) ∧
      sE.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → sE.wregs r = s.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnOr hhD hfD (by rw [hpcD]; exact hkdfProg_502) (loopEndNe_of_outside hlsD' (by rw [hpcD]; decide) (by rw [hpcD]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpcD]; simp only [Nat.reduceAdd]
    sstep step_bnAnd hkdfProg_503 hlsD'
    sstep step_bnOr hkdfProg_504 hlsD'
    sstep step_bnXor hkdfProg_505 hlsD'
    sstep step_bnOr hkdfProg_506 hlsD'
    sstep step_bnAnd hkdfProg_507 hlsD'
    sstep step_bnOr hkdfProg_508 hlsD'
    rw [runN_succ, step_jal_call (hp := hkdfProg_509)]
    · dsimp only [runN, advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcsD], hlsD, hdmD, by omega, hgD, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [setW]
      · simp [setW, hw20D, hw22D, hw21D]
      · simp [setW]
      · simp [setW, hw20D, hw12D, hw11D]
      · simp [setW]
      · intro r hr
        have hne : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 31 := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
        simp only [setW_ne _ _ _ _ hne.1, setW_ne _ _ _ _ hne.2.1, setW_ne _ _ _ _ hne.2.2.1, setW_ne _ _ _ _ hne.2.2.2.1, setW_ne _ _ _ _ hne.2.2.2.2]
        exact hpresD r hr
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hlsD' (by decide) (by decide)
  generalize hsE_eq : runN hkdfProg o 8 sD = sE at hE ⊢
  rcases hE with ⟨hpcE, hhE, hfE, hcsE, hlsE, hdmE, hcntE, hgE, hw0E, hw2E, hw1E, hw3E, hw31E, hpresE⟩
  -- Call 1: sec_add_start (6 steps)
  have hls_s1 : LoopEndOutside sE.loopStack 417 422 := by
    rw [hlsE]; cases h : s.loopStack with | nil => trivial | cons top _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  have hx21E : sE.gprs 21 = 0x2F#32 := by rw [hgE, hgfA 21 (by decide), hx21]
  have hS1 := sec_add_start_spec o sE 510 (retPc :: cs) hpcE hhE hfE hcsE (by decide) hls_s1 hx21E
  generalize hsF_eq : runN hkdfProg o 6 sE = sF at hS1 ⊢
  rcases hS1 with ⟨hpcF, hhF, hfF, hcsF, hlsF, hdmF, hgF, hwF, hcntF, hres0F, hres1F, hbusyF, hrandF⟩
  -- Step 510: jal x1, sec_add_finish (1 step, 2 cycles -> busyCycles = 11)
  have hlsF' : LoopEndOutside sF.loopStack 417 515 := by rw [hlsF, hlsE]; exact hls
  have hG :
      let sG := runN hkdfProg o 1 sF
      sG.pc = pc_sec_add_finish ∧ sG.halted = false ∧ sG.faulted = false ∧
      sG.callStack = 511 :: retPc :: cs ∧ sG.loopStack = s.loopStack ∧ sG.dmem = s.dmem ∧
      sG.insnCnt = s.insnCnt + 45 ∧ sG.gprs = sA.gprs ∧ sG.wregs = sE.wregs ∧
      sG.mai.resS0 = sF.mai.resS0 ∧ sG.mai.resS1 = sF.mai.resS1 ∧ sG.mai.busyCycles = 11 := by
    dsimp only
    rw [runN_succ, step_jal_call hhF hfF (by rw [hpcF]; exact hkdfProg_510) (by rw [hpcF]; decide) (loopEndNe_of_outside hlsF' (by rw [hpcF]; decide) (by rw [hpcF]; decide))]
    dsimp only [runN, advanceMai]
    refine ⟨rfl, rfl, rfl, by rw [hpcF, hcsF], by rw [hlsF, hlsE], by rw [hdmF, hdmE], by omega,
            by rw [hgF, hgE], hwF, rfl, rfl, by rw [hbusyF]⟩
  generalize hsG_eq : runN hkdfProg o 1 sF = sG at hG ⊢
  rcases hG with ⟨hpcG, hhG, hfG, hcsG, hlsG, hdmG, hcntG, hgG, hwG, hres0G, hres1G, hbusyG⟩
  -- Call 2: sec_add_finish (busyCycles = 11 => 7 + 3 * 3 = 16 steps)
  have hls_f1 : LoopEndOutside sG.loopStack 423 429 := by
    rw [hlsG]; cases h : s.loopStack with | nil => trivial | cons top _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  have hF1 := sec_add_finish_spec o sG 511 (retPc :: cs) hpcG hhG hfG hcsG (by decide) hls_f1
  have hwait1 : 7 + 3 * secAddWaitIters sG.mai.busyCycles = 16 := by rw [hbusyG]; decide
  rw [hwait1] at hF1; dsimp only at hF1
  generalize hsH_eq : runN hkdfProg o 16 sG = sH at hF1 ⊢
  rcases hF1 with ⟨hpcH, hhH, hfH, hcsH, hlsH, hdmH, hcntH, hmaiH, hw0H, hw1H, hw31H, hwfH, hgfH⟩
  -- Chunk I (511..514, 4 steps): w2 = w0 >> 32, w31 = 0, w3 = w1 >> 32, jal x1, sec_add_start
  have hlsH' : LoopEndOutside sH.loopStack 417 515 := by rw [hlsH, hlsG]; exact hls
  have hI :
      let sI := runN hkdfProg o 4 sH
      sI.pc = pc_sec_add_start ∧ sI.halted = false ∧ sI.faulted = false ∧
      sI.callStack = 515 :: retPc :: cs ∧ sI.loopStack = s.loopStack ∧ sI.dmem = s.dmem ∧
      sI.insnCnt = s.insnCnt + 65 ∧ sI.gprs = sH.gprs ∧
      sI.wregs 0 = sH.wregs 0 ∧ sI.wregs 1 = sH.wregs 1 ∧
      sI.wregs 2 = bnRshiOp 0#256 (sH.wregs 0) 32 ∧
      sI.wregs 3 = bnRshiOp 0#256 (sH.wregs 1) 32 ∧
      (∀ r : RegIdx, r ∈ [8, 9, 10, 11, 12, 13, 19, 20, 21, 22, 23, 29, 30] → sI.wregs r = s.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnRshi hhH hfH (by rw [hpcH]; exact hkdfProg_511) (loopEndNe_of_outside hlsH' (by rw [hpcH]; decide) (by rw [hpcH]; decide))]
    dsimp only [advanceMai]; rw [hpcH, hw31H]; simp only [Nat.reduceAdd]
    sstep step_bnXor hkdfProg_512 hlsH'
    sstep step_bnRshi hkdfProg_513 hlsH'
    rw [runN_succ, step_jal_call (hp := hkdfProg_514)]
    · dsimp only [runN, advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcsH], by rw [hlsH, hlsG], by rw [hdmH, hdmG], by omega, rfl,
              by simp [setW], by simp [setW], by simp [setW], by simp [setW, hw31H, h31z], ?_⟩
      intro r hr
      have hne : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 31 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp only [setW, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2, ite_false]
      rw [hwfH r hne.1 hne.2.1 hne.2.2.2.2, hwG]
      exact hpresE r hr
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hlsH' (by decide) (by decide)
  generalize hsI_eq : runN hkdfProg o 4 sH = sI at hI ⊢
  rcases hI with ⟨hpcI, hhI, hfI, hcsI, hlsI, hdmI, hcntI, hgI, hw0I, hw1I, hw2I, hw3I, hpresI⟩
  -- Call 3: sec_add_start (6 steps)
  have hls_s2 : LoopEndOutside sI.loopStack 417 422 := by
    rw [hlsI]; cases h : s.loopStack with | nil => trivial | cons top _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  have hx21I : sI.gprs 21 = 0x2F#32 := by rw [hgI, hgfH 21 (by decide), hgG, hgfA 21 (by decide), hx21]
  have hS2 := sec_add_start_spec o sI 515 (retPc :: cs) hpcI hhI hfI hcsI (by decide) hls_s2 hx21I
  generalize hsJ_eq : runN hkdfProg o 6 sI = sJ at hS2 ⊢
  rcases hS2 with ⟨hpcJ, hhJ, hfJ, hcsJ, hlsJ, hdmJ, hgJ, hwJ, hcntJ, hres0J, hres1J, hbusyJ, hrandJ⟩
  -- Step 515: jal x0, sec_add_finish (tail call! 1 step, 2 cycles -> busyCycles = 11)
  have hlsJ' : LoopEndOutside sJ.loopStack 417 515 := by rw [hlsJ, hlsI]; exact hls
  have hK :
      let sK := runN hkdfProg o 1 sJ
      sK.pc = pc_sec_add_finish ∧ sK.halted = false ∧ sK.faulted = false ∧
      sK.callStack = retPc :: cs ∧ sK.loopStack = s.loopStack ∧ sK.dmem = s.dmem ∧
      sK.insnCnt = s.insnCnt + 72 ∧ sK.gprs = sH.gprs ∧ sK.wregs = sI.wregs ∧
      sK.mai.resS0 = sJ.mai.resS0 ∧ sK.mai.resS1 = sJ.mai.resS1 ∧ sK.mai.busyCycles = 11 := by
    dsimp only
    rw [runN_succ, step_jal_jump hhJ hfJ (by rw [hpcJ]; exact hkdfProg_515) (loopEndNe_of_outside hlsJ' (by rw [hpcJ]; decide) (by rw [hpcJ]; decide))]
    dsimp only [runN, advanceMai]
    refine ⟨rfl, rfl, rfl, hcsJ, by rw [hlsJ, hlsI], by rw [hdmJ, hdmI], by omega,
            by rw [hgJ, hgI], hwJ, rfl, rfl, by rw [hbusyJ]⟩
  generalize hsK_eq : runN hkdfProg o 1 sJ = sK at hK ⊢
  rcases hK with ⟨hpcK, hhK, hfK, hcsK, hlsK, hdmK, hcntK, hgK, hwK, hres0K, hres1K, hbusyK⟩
  -- Call 4: sec_add_finish (16 steps -> returns directly to retPc!)
  have hls_f2 : LoopEndOutside sK.loopStack 423 429 := by
    rw [hlsK]; cases h : s.loopStack with | nil => trivial | cons top _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  have hF2 := sec_add_finish_spec o sK retPc cs hpcK hhK hfK hcsK hret hls_f2
  have hwait2 : 7 + 3 * secAddWaitIters sK.mai.busyCycles = 16 := by rw [hbusyK]; decide
  rw [hwait2] at hF2; dsimp only at hF2
  generalize hsL_eq : runN hkdfProg o 16 sK = sL at hF2 ⊢
  rcases hF2 with ⟨hpcL, hhL, hfL, hcsL, hlsL, hdmL, hcntL, hmaiL, hw0L, hw1L, hw31L, hwfL, hgfL⟩
  refine ⟨hpcL, hhL, hfL, hcsL, by rw [hlsL, hlsK], by rw [hdmL, hdmK], by omega,
          by rw [hmaiL], hw31L, ?_, ?_, ?_, ?_⟩
  · -- Prove lane 0 of (w0 ^^^ w1) matches FIPS 180-4 W[t+16]!
    rw [hw0L, hw1L, hres0K, hres1K, hres0J, hres1J, hw0I, hw1I, hw2I, hw3I,
        hw0H, hw1H, hres0G, hres1G, hres0F, hres1F, hw0E, hw2E, hw1E, hw3E]
    have hmai := sha256_expand_w_mai_alg
      (s.wregs 21) (s.wregs 11) (s.wregs 22) (s.wregs 12)
      (sD.wregs 27) (sD.wregs 17) (sD.wregs 28) (sD.wregs 18)
      (o.maiRand sE.mai.randIdx) (o.maiRand sI.mai.randIdx)
      (by rw [hw27D]; exact zeroExtend_and_lane0Mask _)
      (by rw [hw17D]; exact zeroExtend_and_lane0Mask _)
      (by rw [hw28D]; exact zeroExtend_and_lane0Mask _)
      (by rw [hw18D]; exact zeroExtend_and_lane0Mask _)
    dsimp only at hmai
    rw [hmai, hw27D, hw17D, hw28D, hw18D]
    simp only [getLane32_xor, getLane32_zeroExtend, ← smallSigma1_xor, ← smallSigma0_xor]
  · intro r hr
    have hne : r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 31 := by
      refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    rw [hwfL r hne.1 hne.2.1 hne.2.2, hwK]
    exact hpresI r hr
  · rw [hgfL 28 (by decide), hgK, hgfH 28 (by decide), hgG, hg28A]
  · intro r h20 h28
    rw [hgfL r h20, hgK, hgfH r h20, hgG, hgfA r h28]

end OtbnHkdf.Sha256Subroutines
