-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  Machine-checked Hoare specifications of all 6 subroutines in `sha384_masked.s`
  directly over the assembled `hkdf384Prog`:
    1. `bswap64_w0` (16 insns)
    2. `sec_add64` (85 insns, 2-pass 32-bit MAI SECADD + masked carry = 4×64-bit add)
    3. `isw_and` (16 insns)
    4. `sha384_ch` (33 insns)
    5. `sha384_maj` (35 insns)
    6. `sha384_expand_w_word` (219 insns)
-/
import OtbnHkdf.OtbnISA
import OtbnHkdf.Lemmas
import OtbnHkdf.SymExec
import OtbnHkdf.SymExecExtra
import OtbnHkdf384.Spec
import OtbnHkdf384.Program
import OtbnHkdf384.Lemmas

namespace OtbnHkdf384.Sha384Subroutines
open OtbnHkdf.ISA
open OtbnHkdf.Lemmas
open OtbnHkdf.SymExec
open OtbnHkdf.SymExec.StepRules
open OtbnHkdf384.Spec
open OtbnHkdf384.Program
open OtbnHkdf384.Lemmas

theorem runN_zero (p : Program) (o : Oracles) (s : State) : runN p o 0 s = s := rfl

@[simp] theorem setX_self (g : RegIdx → Word32) (r : RegIdx) (v : Word32) (hr : r ≠ 0) :
    setX g r v r = v := by
  simp [setX, hr]

theorem loopEndOutside_mono {ls : List LoopFrame} {lo1 hi1 lo2 hi2 : Nat}
    (h : LoopEndOutside ls lo1 hi1) (hlo : lo1 ≤ lo2) (hhi : hi2 ≤ hi1) :
    LoopEndOutside ls lo2 hi2 := by
  cases ls with
  | nil => trivial
  | cons top _ =>
    rcases h with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

-- ============================================================================
-- 1. `bswap64_w0` (pc 475..490, 16 instructions)
-- ============================================================================
theorem bswap64_w0_spec (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_bswap64_w0)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 475 490)
    (hw8 : s.wregs 8 = bswap32MaskVal)
    (hw9 : s.wregs 9 = swap32In64MaskVal) :
    let s' := runN hkdf384Prog o 16 s
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.gprs = s.gprs ∧
    s'.insnCnt = s.insnCnt + 16 ∧
    s'.wregs 0 = bswap64Wdr (s.wregs 0) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → s'.wregs r = s.wregs r) := by
  have hpc' : s.pc = 475 := hpc
  dsimp only
  rw [runN_succ, step_bnAnd hhalt hfault (by rw [hpc']; exact hkdf384Prog_475)
      (loopEndNe_of_outside hls (by rw [hpc']; decide) (by rw [hpc']; decide))]
  rw [hpc', hw8]; dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; simp only [BitVec.shiftLeft_zero, Nat.reduceAdd]
  sstep step_bnAnd hkdf384Prog_476 hls
  simp only [setW_ne _ _ _ _ (show (8 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 4 by decide), hw8]
  sstep step_bnAnd hkdf384Prog_477 hls
  simp only [setW_ne _ _ _ _ (show (8 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (8 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 4 by decide), hw8]
  sstep step_bnAnd hkdf384Prog_478 hls
  simp only [setW_ne _ _ _ _ (show (8 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (8 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (8 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 4 by decide), hw8]
  sstep step_bnOr hkdf384Prog_479 hls
  simp only [setW_ne _ _ _ _ (show (5 : RegIdx) ≠ 7 by decide),
             setW_ne _ _ _ _ (show (5 : RegIdx) ≠ 6 by decide), setW_self,
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 7 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide)]
  sstep step_bnOr hkdf384Prog_480 hls
  simp only [setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 7 by decide), setW_self]
  sstep step_bnOr hkdf384Prog_481 hls
  simp only [setW_ne _ _ _ _ (show (7 : RegIdx) ≠ 0 by decide), setW_self]
  sstep step_bnAnd hkdf384Prog_482 hls
  simp only [setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 7 by decide),
             setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 4 by decide), hw9, setW_self]
  sstep step_bnAnd hkdf384Prog_483 hls
  simp only [setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 7 by decide),
             setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (9 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 4 by decide), hw9, setW_self]
  sstep step_bnOr hkdf384Prog_484 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide)]
  sstep step_bnWsrr_urnd hkdf384Prog_485 hls
  sstep step_bnWsrr_urnd hkdf384Prog_486 hls
  sstep step_bnWsrr_urnd hkdf384Prog_487 hls
  sstep step_bnWsrr_urnd hkdf384Prog_488 hls
  sstep step_bnAnd hkdf384Prog_489 hls
  rw [runN_succ, step_ret (hp := hkdf384Prog_490)]
  · rw [runN_zero]; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_⟩
    · simp only [setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 7 by decide),
                 setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 6 by decide),
                 setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 5 by decide),
                 setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 4 by decide), setW_self]
      exact bswap64_w0_alg (s.wregs 0)
    · intro r h0 h4 h5 h6 h7; simp [h0, h4, h5, h6, h7]
  · rfl
  · rfl
  · exact hcs
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)

-- ============================================================================
-- 2. `sec_add64` (pc 491..560, 85 instructions)
-- ============================================================================

private theorem sec_add64_part1 (o : Oracles) (s : State)
    (hpc : s.pc = 491) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 491 560)
    (hx23 : s.gprs 23 = 0x2F#32) :
    let s' := runN hkdf384Prog o 10 s
    s'.pc = 501 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.gprs = s.gprs ∧
    s'.insnCnt = s.insnCnt + 10 ∧
    s'.mai.resS0 = vecAdd32 (s.wregs 0 ^^^ s.wregs 1) (s.wregs 2 ^^^ s.wregs 3) ^^^ o.maiRand s.mai.randIdx ∧
    s'.mai.resS1 = o.maiRand s.mai.randIdx ∧
    s'.mai.busyCycles = 10 ∧
    s'.wregs 0 = s.wregs 0 ∧ s'.wregs 1 = s.wregs 1 ∧
    s'.wregs 2 = s.wregs 2 ∧ s'.wregs 3 = s.wregs 3 ∧
    s'.wregs 4 = s.wregs 0 ^^^ s.wregs 2 ∧
    s'.wregs 5 = s.wregs 1 ^^^ s.wregs 3 ∧
    s'.wregs 6 = o.urnd s.urndIdx ∧
    s'.wregs 7 = o.urnd (s.urndIdx + 1) ∧
    (∀ r : RegIdx, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 31 → s'.wregs r = s.wregs r) := by
  dsimp only
  rw [runN_succ, step_bnWsrw hhalt hfault (by rw [hpc]; exact hkdf384Prog_491)
      (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  sstep step_bnWsrw hkdf384Prog_492 hls
  sstep step_bnWsrw hkdf384Prog_493 hls
  sstep step_bnWsrw hkdf384Prog_494 hls
  rw [runN_succ, step_csrrw_maiCtrl (hp := hkdf384Prog_495)]
  rotate_left
  · rfl
  · rfl
  · decide
  · decide
  · exact hx23
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai, maiSecAddBusyCycles]; simp only [Nat.reduceAdd]
  sstep step_bnXor hkdf384Prog_496 hls
  sstep step_bnXor hkdf384Prog_497 hls
  sstep step_bnXor hkdf384Prog_498 hls
  sstep step_bnWsrr_urnd hkdf384Prog_499 hls
  sstep step_bnWsrr_urnd hkdf384Prog_500 hls
  rw [runN_zero]; dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [setW]
  · simp [setW]
  · simp [setW]
  · simp [setW]
  · simp [setW]
  · simp [setW]
  · simp [setW]
  · simp [setW]
  · intro r h4 h5 h6 h7 h31; simp [h4, h5, h6, h7, h31]

private theorem sec_add64_poll1 (o : Oracles) (s : State)
    (hpc : s.pc = 501) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 491 560)
    (hbusy : s.mai.busyCycles = 10) :
    let s' := runN hkdf384Prog o 12 s
    s'.pc = 504 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.wregs = s.wregs ∧
    s'.insnCnt = s.insnCnt + 12 ∧
    s'.mai.resS0 = s.mai.resS0 ∧ s'.mai.resS1 = s.mai.resS1 ∧
    s'.mai.busyCycles = 0 ∧
    (∀ r : RegIdx, r ≠ 20 → s'.gprs r = s.gprs r) := by
  have spin : ∀ s0 : State, s0.pc = 501 → s0.halted = false → s0.faulted = false →
      LoopEndOutside s0.loopStack 491 560 → s0.mai.busyCycles ≥ 2 →
      let s1 := runN hkdf384Prog o 3 s0
      s1.pc = 501 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = s0.callStack ∧ s1.loopStack = s0.loopStack ∧
      s1.dmem = s0.dmem ∧ s1.wregs = s0.wregs ∧
      s1.insnCnt = s0.insnCnt + 3 ∧
      s1.mai.resS0 = s0.mai.resS0 ∧ s1.mai.resS1 = s0.mai.resS1 ∧
      s1.mai.busyCycles = s0.mai.busyCycles - 4 ∧
      (∀ r : RegIdx, r ≠ 20 → s1.gprs r = s0.gprs r) := by
    intro s0 h0 hh0 hf0 hls0 hb0
    have hgt : s0.mai.busyCycles - 1 > 0 := by omega
    dsimp only
    rw [runN_succ, step_csrrs_maiStatus hh0 hf0 (by rw [h0]; exact hkdf384Prog_501) (by decide) (by decide)
        (loopEndNe_of_outside hls0 (by rw [h0]; decide) (by rw [h0]; decide))]
    dsimp only [advanceMai]; rw [h0]; simp only [hgt, ite_true, Nat.reduceAdd]
    rw [runN_succ, step_andi_reg (hp := hkdf384Prog_502)]
    rotate_left
    · rfl
    · rfl
    · decide
    · decide
    · decide
    · decide
    · dsimp only; exact loopEndNe_of_outside hls0 (by decide) (by decide)
    dsimp only [advanceMai]; simp only [setX_self _ 20 _ (by decide), Nat.reduceAdd]
    rw [runN_succ, step_bne_zero (hp := hkdf384Prog_503)]
    rotate_left
    · rfl
    · rfl
    · decide
    · decide
    · dsimp only; exact loopEndNe_of_outside hls0 (by decide) (by decide)
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [setX], rfl, rfl, rfl, rfl, rfl, rfl, by omega, rfl, rfl, by omega, ?_⟩
    intro r hr; simp [hr]
  have exit1 : ∀ s0 : State, s0.pc = 501 → s0.halted = false → s0.faulted = false →
      LoopEndOutside s0.loopStack 491 560 → s0.mai.busyCycles = 0 →
      let s1 := runN hkdf384Prog o 3 s0
      s1.pc = 504 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = s0.callStack ∧ s1.loopStack = s0.loopStack ∧
      s1.dmem = s0.dmem ∧ s1.wregs = s0.wregs ∧
      s1.insnCnt = s0.insnCnt + 3 ∧
      s1.mai.resS0 = s0.mai.resS0 ∧ s1.mai.resS1 = s0.mai.resS1 ∧
      s1.mai.busyCycles = 0 ∧
      (∀ r : RegIdx, r ≠ 20 → s1.gprs r = s0.gprs r) := by
    intro s0 h0 hh0 hf0 hls0 hb0
    dsimp only
    rw [runN_succ, step_csrrs_maiStatus hh0 hf0 (by rw [h0]; exact hkdf384Prog_501) (by decide) (by decide)
        (loopEndNe_of_outside hls0 (by rw [h0]; decide) (by rw [h0]; decide))]
    dsimp only [advanceMai]; rw [h0, hb0]; simp only [Nat.reduceSub, Nat.lt_irrefl, Nat.reduceAdd]
    rw [runN_succ, step_andi_reg (hp := hkdf384Prog_502)]
    rotate_left
    · rfl
    · rfl
    · decide
    · decide
    · decide
    · decide
    · dsimp only; exact loopEndNe_of_outside hls0 (by decide) (by decide)
    dsimp only [advanceMai]; simp only [setX_self _ 20 _ (by decide), Nat.reduceAdd]
    rw [runN_succ, step_bne_zero (hp := hkdf384Prog_503)]
    rotate_left
    · rfl
    · rfl
    · decide
    · decide
    · dsimp only; exact loopEndNe_of_outside hls0 (by decide) (by decide)
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [setX], rfl, rfl, rfl, rfl, rfl, rfl, by omega, rfl, rfl, rfl, ?_⟩
    intro r hr; simp [hr]
  dsimp only
  have h1 := spin s hpc hhalt hfault hls (by omega)
  rcases (⟨runN hkdf384Prog o 3 s, rfl⟩ : ∃ x, runN hkdf384Prog o 3 s = x) with ⟨s1, hs1⟩
  rw [hs1] at h1
  rcases h1 with ⟨pc1, hh1, hf1, cs1, ls1, dm1, wr1, ic1, r01, r11, b1, gp1⟩
  have h2 := spin s1 pc1 hh1 hf1 (ls1 ▸ hls) (by omega)
  rcases (⟨runN hkdf384Prog o 3 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 3 s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at h2
  rcases h2 with ⟨pc2, hh2, hf2, cs2, ls2, dm2, wr2, ic2, r02, r12, b2, gp2⟩
  have h3 := spin s2 pc2 hh2 hf2 (ls2 ▸ ls1 ▸ hls) (by omega)
  rcases (⟨runN hkdf384Prog o 3 s2, rfl⟩ : ∃ x, runN hkdf384Prog o 3 s2 = x) with ⟨s3, hs3⟩
  rw [hs3] at h3
  rcases h3 with ⟨pc3, hh3, hf3, cs3, ls3, dm3, wr3, ic3, r03, r13, b3, gp3⟩
  have h4 := exit1 s3 pc3 hh3 hf3 (ls3 ▸ ls2 ▸ ls1 ▸ hls) (by omega)
  rcases h4 with ⟨pc4, hh4, hf4, cs4, ls4, dm4, wr4, ic4, r04, r14, b4, gp4⟩
  have htot : runN hkdf384Prog o 12 s = runN hkdf384Prog o 3 s3 := by
    rw [show (12 : Nat) = 3 + (3 + (3 + 3)) by decide, runN_add, hs1, runN_add, hs2, runN_add, hs3]
  rw [htot]
  refine ⟨pc4, hh4, hf4, cs4.trans (cs3.trans (cs2.trans cs1)),
    ls4.trans (ls3.trans (ls2.trans ls1)),
    dm4.trans (dm3.trans (dm2.trans dm1)),
    wr4.trans (wr3.trans (wr2.trans wr1)),
    by omega,
    r04.trans (r03.trans (r02.trans r01)),
    r14.trans (r13.trans (r12.trans r11)),
    b4, fun r hr => by rw [gp4 r hr, gp3 r hr, gp2 r hr, gp1 r hr]⟩

private theorem sec_add64_part2a (o : Oracles) (s : State)
    (hpc : s.pc = 504) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 491 560) :
    let s' := runN hkdf384Prog o 20 s
    let w10 := s.mai.resS0 ^^^ s.wregs 6
    let w11 := s.mai.resS1 ^^^ s.wregs 6
    let w6' := s.wregs 2 ^^^ w10
    let w2' := s.wregs 3 ^^^ w11
    s'.pc = 524 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.gprs = s.gprs ∧
    s'.insnCnt = s.insnCnt + 20 ∧
    s'.wregs 10 = w10 ∧ s'.wregs 11 = w11 ∧
    s'.wregs 6 = w6' ∧ s'.wregs 2 = w2' ∧
    s'.wregs 0 = (((s.wregs 0 ^^^ s.wregs 7) ^^^ (s.wregs 4 &&& w6')) ^^^ (s.wregs 4 &&& w2')) ∧
    s'.wregs 1 = s.wregs 1 ∧ s'.wregs 5 = s.wregs 5 ∧ s'.wregs 7 = s.wregs 7 ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 2 → r ≠ 3 → r ≠ 6 → r ≠ 10 → r ≠ 11 → r ≠ 31 → s'.wregs r = s.wregs r) := by
  dsimp only
  rw [runN_succ, step_bnWsrr_maiResS0 hhalt hfault (by rw [hpc]; exact hkdf384Prog_504)
      (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  sstep step_bnXor hkdf384Prog_505 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 10 by decide)]
  sstep step_bnXor hkdf384Prog_506 hls
  sstep step_bnWsrr_maiResS1 hkdf384Prog_507 hls
  sstep step_bnXor hkdf384Prog_508 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 11 by decide),
             setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 10 by decide)]
  sstep step_bnXor hkdf384Prog_509 hls
  sstep step_bnXor hkdf384Prog_510 hls
  simp only [setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 11 by decide),
             setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 10 by decide),
             setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 11 by decide), setW_self]
  sstep step_bnWsrr_urnd hkdf384Prog_511 hls
  sstep step_bnXor hkdf384Prog_512 hls
  sstep step_bnXor hkdf384Prog_513 hls
  simp only [setW_ne _ _ _ _ (show (3 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (3 : RegIdx) ≠ 2 by decide),
             setW_ne _ _ _ _ (show (3 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (3 : RegIdx) ≠ 11 by decide),
             setW_ne _ _ _ _ (show (3 : RegIdx) ≠ 10 by decide),
             setW_ne _ _ _ _ (show (11 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (11 : RegIdx) ≠ 2 by decide),
             setW_ne _ _ _ _ (show (11 : RegIdx) ≠ 6 by decide), setW_self]
  sstep step_bnWsrr_urnd hkdf384Prog_514 hls
  sstep step_bnXor hkdf384Prog_515 hls
  sstep step_bnXor hkdf384Prog_516 hls
  simp only [setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 3 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 2 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 11 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 10 by decide),
             setW_ne _ _ _ _ (show (7 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (7 : RegIdx) ≠ 3 by decide),
             setW_ne _ _ _ _ (show (7 : RegIdx) ≠ 2 by decide),
             setW_ne _ _ _ _ (show (7 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (7 : RegIdx) ≠ 11 by decide),
             setW_ne _ _ _ _ (show (7 : RegIdx) ≠ 10 by decide)]
  sstep step_bnAnd hkdf384Prog_517 hls
  simp only [setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 3 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 2 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 11 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 10 by decide),
             setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 3 by decide),
             setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 2 by decide), setW_self]
  sstep step_bnXor hkdf384Prog_518 hls
  simp only [setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 3 by decide), setW_self]
  sstep step_bnWsrr_urnd hkdf384Prog_519 hls
  sstep step_bnAnd hkdf384Prog_520 hls
  simp only [setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 3 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 2 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 11 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 10 by decide),
             setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 3 by decide),
             setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 31 by decide), setW_self]
  sstep step_bnXor hkdf384Prog_521 hls
  simp only [setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 3 by decide), setW_self]
  sstep step_bnWsrr_urnd hkdf384Prog_522 hls
  sstep step_bnXor hkdf384Prog_523 hls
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
  · intro r h0 h2 h3 h6 h10 h11 h31; simp [h0, h2, h3, h6, h10, h11, h31]

private theorem sec_add64_part2b (o : Oracles) (s : State)
    (hpc : s.pc = 524) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 491 560)
    (hx23 : s.gprs 23 = 0x2F#32) :
    let s' := runN hkdf384Prog o 27 s
    let c1 := (((s.wregs 1 ^^^ s.wregs 7) ^^^ (s.wregs 5 &&& s.wregs 2)) ^^^ (s.wregs 5 &&& s.wregs 6))
    let k0 := s.wregs 19 &&& bnRshiOp (s.wregs 0) (s.wregs 0) 255
    let k1 := s.wregs 19 &&& bnRshiOp c1 c1 255
    s'.pc = 551 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.gprs = s.gprs ∧
    s'.insnCnt = s.insnCnt + 27 ∧
    s'.mai.resS0 = vecAdd32 (s.wregs 10 ^^^ s.wregs 11) (k0 ^^^ k1) ^^^ o.maiRand s.mai.randIdx ∧
    s'.mai.resS1 = o.maiRand s.mai.randIdx ∧
    s'.mai.busyCycles = 7 ∧
    (∀ r : RegIdx, r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 10 → r ≠ 11 → r ≠ 31 → s'.wregs r = s.wregs r) := by
  dsimp only
  rw [runN_succ, step_bnXor hhalt hfault (by rw [hpc]; exact hkdf384Prog_524)
      (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc]; simp only [BitVec.shiftLeft_zero, Nat.reduceAdd]
  sstep step_bnAnd hkdf384Prog_525 hls
  simp only [setW_ne _ _ _ _ (show (5 : RegIdx) ≠ 1 by decide),
             setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 1 by decide)]
  sstep step_bnXor hkdf384Prog_526 hls
  simp only [setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 3 by decide), setW_self]
  sstep step_bnWsrr_urnd hkdf384Prog_527 hls
  sstep step_bnAnd hkdf384Prog_528 hls
  simp only [setW_ne _ _ _ _ (show (5 : RegIdx) ≠ 3 by decide),
             setW_ne _ _ _ _ (show (5 : RegIdx) ≠ 1 by decide),
             setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 3 by decide),
             setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 1 by decide)]
  sstep step_bnXor hkdf384Prog_529 hls
  simp only [setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 3 by decide), setW_self]
  sstep step_bnWsrr_urnd hkdf384Prog_530 hls
  sstep step_bnWsrr_urnd hkdf384Prog_531 hls
  sstep step_bnXor hkdf384Prog_532 hls
  sstep step_bnRshi hkdf384Prog_533 hls
  simp only [setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 2 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 3 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 1 by decide)]
  sstep step_bnAnd hkdf384Prog_534 hls
  simp only [setW_ne _ _ _ _ (show (19 : RegIdx) ≠ 2 by decide),
             setW_ne _ _ _ _ (show (19 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (19 : RegIdx) ≠ 3 by decide),
             setW_ne _ _ _ _ (show (19 : RegIdx) ≠ 1 by decide), setW_self]
  sstep step_bnXor hkdf384Prog_535 hls
  sstep step_bnRshi hkdf384Prog_536 hls
  simp only [setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 2 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 3 by decide), setW_self]
  sstep step_bnAnd hkdf384Prog_537 hls
  simp only [setW_ne _ _ _ _ (show (19 : RegIdx) ≠ 3 by decide),
             setW_ne _ _ _ _ (show (19 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (19 : RegIdx) ≠ 2 by decide),
             setW_ne _ _ _ _ (show (19 : RegIdx) ≠ 1 by decide), setW_self]
  sstep step_bnWsrw hkdf384Prog_538 hls
  simp only [setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 3 by decide),
             setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 2 by decide),
             setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 1 by decide)]
  sstep step_bnWsrw hkdf384Prog_539 hls
  simp only [setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 3 by decide),
             setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 31 by decide), setW_self]
  sstep step_bnWsrw hkdf384Prog_540 hls
  simp only [setW_ne _ _ _ _ (show (11 : RegIdx) ≠ 3 by decide),
             setW_ne _ _ _ _ (show (11 : RegIdx) ≠ 31 by decide),
             setW_ne _ _ _ _ (show (11 : RegIdx) ≠ 2 by decide),
             setW_ne _ _ _ _ (show (11 : RegIdx) ≠ 1 by decide)]
  sstep step_bnWsrw hkdf384Prog_541 hls
  simp only [setW_self]
  rw [runN_succ, step_csrrw_maiCtrl (hp := hkdf384Prog_542)]
  rotate_left
  · rfl
  · rfl
  · decide
  · decide
  · exact hx23
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai, maiSecAddBusyCycles]; simp only [Nat.reduceAdd]
  sstep step_bnWsrr_urnd hkdf384Prog_543 hls
  sstep step_bnWsrr_urnd hkdf384Prog_544 hls
  sstep step_bnWsrr_urnd hkdf384Prog_545 hls
  sstep step_bnWsrr_urnd hkdf384Prog_546 hls
  sstep step_bnWsrr_urnd hkdf384Prog_547 hls
  sstep step_bnWsrr_urnd hkdf384Prog_548 hls
  sstep step_bnWsrr_urnd hkdf384Prog_549 hls
  sstep step_bnWsrr_urnd hkdf384Prog_550 hls
  rw [runN_zero]; dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, rfl, rfl, rfl, ?_⟩
  intro r h1 h2 h3 h4 h5 h6 h7 h10 h11 h31; simp [h1, h2, h3, h4, h5, h6, h7, h10, h11, h31]

private theorem sec_add64_poll2_and_ret (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = 551) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 491 560)
    (hbusy : s.mai.busyCycles = 7) :
    let s' := runN hkdf384Prog o 16 s
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + 16 ∧
    s'.wregs 0 = s.mai.resS0 ^^^ s.wregs 4 ∧
    s'.wregs 1 = s.mai.resS1 ^^^ s.wregs 4 ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ≠ 20 → s'.gprs r = s.gprs r) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 4 → r ≠ 31 → s'.wregs r = s.wregs r) := by
  have spin : ∀ s0 : State, s0.pc = 551 → s0.halted = false → s0.faulted = false →
      LoopEndOutside s0.loopStack 491 560 → s0.mai.busyCycles ≥ 2 →
      let s1 := runN hkdf384Prog o 3 s0
      s1.pc = 551 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = s0.callStack ∧ s1.loopStack = s0.loopStack ∧
      s1.dmem = s0.dmem ∧ s1.wregs = s0.wregs ∧
      s1.insnCnt = s0.insnCnt + 3 ∧
      s1.mai.resS0 = s0.mai.resS0 ∧ s1.mai.resS1 = s0.mai.resS1 ∧
      s1.mai.busyCycles = s0.mai.busyCycles - 4 ∧
      (∀ r : RegIdx, r ≠ 20 → s1.gprs r = s0.gprs r) := by
    intro s0 h0 hh0 hf0 hls0 hb0
    have hgt : s0.mai.busyCycles - 1 > 0 := by omega
    dsimp only
    rw [runN_succ, step_csrrs_maiStatus hh0 hf0 (by rw [h0]; exact hkdf384Prog_551) (by decide) (by decide)
        (loopEndNe_of_outside hls0 (by rw [h0]; decide) (by rw [h0]; decide))]
    dsimp only [advanceMai]; rw [h0]; simp only [hgt, ite_true, Nat.reduceAdd]
    rw [runN_succ, step_andi_reg (hp := hkdf384Prog_552)]
    rotate_left
    · rfl
    · rfl
    · decide
    · decide
    · decide
    · decide
    · dsimp only; exact loopEndNe_of_outside hls0 (by decide) (by decide)
    dsimp only [advanceMai]; simp only [setX_self _ 20 _ (by decide), Nat.reduceAdd]
    rw [runN_succ, step_bne_zero (hp := hkdf384Prog_553)]
    rotate_left
    · rfl
    · rfl
    · decide
    · decide
    · dsimp only; exact loopEndNe_of_outside hls0 (by decide) (by decide)
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [setX], rfl, rfl, rfl, rfl, rfl, rfl, by omega, rfl, rfl, by omega, ?_⟩
    intro r hr; simp [hr]
  have exit2 : ∀ s0 : State, s0.pc = 551 → s0.halted = false → s0.faulted = false →
      s0.callStack = retPc :: cs →
      LoopEndOutside s0.loopStack 491 560 → s0.mai.busyCycles = 0 →
      let s1 := runN hkdf384Prog o 10 s0
      s1.pc = retPc ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = cs ∧ s1.loopStack = s0.loopStack ∧
      s1.dmem = s0.dmem ∧
      s1.insnCnt = s0.insnCnt + 10 ∧
      s1.wregs 0 = s0.mai.resS0 ^^^ s0.wregs 4 ∧
      s1.wregs 1 = s0.mai.resS1 ^^^ s0.wregs 4 ∧
      s1.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ≠ 20 → s1.gprs r = s0.gprs r) ∧
      (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 4 → r ≠ 31 → s1.wregs r = s0.wregs r) := by
    intro s0 h0 hh0 hf0 hcs0 hls0 hb0
    dsimp only
    rw [runN_succ, step_csrrs_maiStatus hh0 hf0 (by rw [h0]; exact hkdf384Prog_551) (by decide) (by decide)
        (loopEndNe_of_outside hls0 (by rw [h0]; decide) (by rw [h0]; decide))]
    dsimp only [advanceMai]; rw [h0, hb0]; simp only [Nat.reduceSub, Nat.lt_irrefl, Nat.reduceAdd]
    rw [runN_succ, step_andi_reg (hp := hkdf384Prog_552)]
    rotate_left
    · rfl
    · rfl
    · decide
    · decide
    · decide
    · decide
    · dsimp only; exact loopEndNe_of_outside hls0 (by decide) (by decide)
    dsimp only [advanceMai]; simp only [setX_self _ 20 _ (by decide), Nat.reduceAdd]
    rw [runN_succ, step_bne_zero (hp := hkdf384Prog_553)]
    rotate_left
    · rfl
    · rfl
    · decide
    · decide
    · dsimp only; exact loopEndNe_of_outside hls0 (by decide) (by decide)
    dsimp only [advanceMai]; simp only [setX_self _ 20 _ (by decide), Nat.reduceAdd]
    sstep step_bnWsrr_maiResS0 hkdf384Prog_554 hls0
    sstep step_bnXor hkdf384Prog_555 hls0
    simp only [setW_self, setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 0 by decide)]
    sstep step_bnXor hkdf384Prog_556 hls0
    sstep step_bnWsrr_maiResS1 hkdf384Prog_557 hls0
    sstep step_bnXor hkdf384Prog_558 hls0
    simp only [setW_self, setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 1 by decide),
               setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 0 by decide)]
    sstep step_bnWsrr_urnd hkdf384Prog_559 hls0
    rw [runN_succ, step_ret (hp := hkdf384Prog_560)]
    · rw [runN_zero]; dsimp only
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · simp [setW]
      · simp [setW]
      · simp [setW, BitVec.xor_self]
      · intro r hr; simp [hr]
      · intro r h0' h1' h4' h31'; simp [h0', h1', h4', h31']
    · rfl
    · rfl
    · exact hcs0
    · exact hret
    · dsimp only; exact loopEndNe_of_outside hls0 (by decide) (by decide)
  dsimp only
  have h1 := spin s hpc hhalt hfault hls (by omega)
  rcases (⟨runN hkdf384Prog o 3 s, rfl⟩ : ∃ x, runN hkdf384Prog o 3 s = x) with ⟨s1, hs1⟩
  rw [hs1] at h1
  rcases h1 with ⟨pc1, hh1, hf1, cs1, ls1, dm1, wr1, ic1, r01, r11, b1, gp1⟩
  have h2 := spin s1 pc1 hh1 hf1 (ls1 ▸ hls) (by omega)
  rcases (⟨runN hkdf384Prog o 3 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 3 s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at h2
  rcases h2 with ⟨pc2, hh2, hf2, cs2, ls2, dm2, wr2, ic2, r02, r12, b2, gp2⟩
  have h3 := exit2 s2 pc2 hh2 hf2 (cs2.trans (cs1.trans hcs)) (ls2 ▸ ls1 ▸ hls) (by omega)
  rcases h3 with ⟨pc3, hh3, hf3, cs3, ls3, dm3, ic3, w03, w13, w313, gp3, wr3⟩
  have htot : runN hkdf384Prog o 16 s = runN hkdf384Prog o 10 s2 := by
    rw [show (16 : Nat) = 3 + (3 + 10) by decide, runN_add, hs1, runN_add, hs2]
  rw [htot]
  refine ⟨pc3, hh3, hf3, cs3, ls3.trans (ls2.trans ls1), dm3.trans (dm2.trans dm1), by omega,
    by rw [w03, r02, r01, wr2, wr1],
    by rw [w13, r12, r11, wr2, wr1],
    w313,
    fun r hr => by rw [gp3 r hr, gp2 r hr, gp1 r hr],
    fun r h0' h1' h4' h31' => by rw [wr3 r h0' h1' h4' h31', wr2, wr1]⟩

/-- Complete specification of `sec_add64`: 85 instructions computing masked 4×64-bit modular
    addition `(w0' ^^^ w1') = vecAdd64 (w0 ^^^ w1) (w2 ^^^ w3)` via two 32-bit MAI SECADD calls. -/
theorem sec_add64_spec (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_sec_add64)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 491 560)
    (hw19 : s.wregs 19 = carry64MaskVal)
    (hx23 : s.gprs 23 = 0x2F#32) :
    let s' := runN hkdf384Prog o 85 s
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + 85 ∧
    s'.wregs 0 ^^^ s'.wregs 1 = vecAdd64 (s.wregs 0 ^^^ s.wregs 1) (s.wregs 2 ^^^ s.wregs 3) ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ≠ 20 → s'.gprs r = s.gprs r) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 →
                   r ≠ 10 → r ≠ 11 → r ≠ 31 → s'.wregs r = s.wregs r) := by
  dsimp only
  have h1 := sec_add64_part1 o s hpc hhalt hfault hls hx23
  rcases (⟨runN hkdf384Prog o 10 s, rfl⟩ : ∃ x, runN hkdf384Prog o 10 s = x) with ⟨s1, hs1⟩
  rw [hs1] at h1
  rcases h1 with ⟨pc1, hh1, hf1, cs1, ls1, dm1, gp1, ic1, mr01, mr11, b1,
                  w01, w11, w21, w31, w41, w51, w61, w71, wr1⟩
  have h2 := sec_add64_poll1 o s1 pc1 hh1 hf1 (ls1 ▸ hls) b1
  rcases (⟨runN hkdf384Prog o 12 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 12 s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at h2
  rcases h2 with ⟨pc2, hh2, hf2, cs2, ls2, dm2, wr2, ic2, mr02, mr12, b2, gp2⟩
  have h3 := sec_add64_part2a o s2 pc2 hh2 hf2 (ls2 ▸ ls1 ▸ hls)
  rcases (⟨runN hkdf384Prog o 20 s2, rfl⟩ : ∃ x, runN hkdf384Prog o 20 s2 = x) with ⟨s3, hs3⟩
  rw [hs3] at h3
  rcases h3 with ⟨pc3, hh3, hf3, cs3, ls3, dm3, gp3, ic3, w103, w113, w63, w23, w03, w13, w53, w73, wr3⟩
  have hx23_3 : s3.gprs 23 = 0x2F#32 := by rw [gp3, gp2 23 (by decide), gp1, hx23]
  have h4 := sec_add64_part2b o s3 pc3 hh3 hf3 (ls3 ▸ ls2 ▸ ls1 ▸ hls) hx23_3
  rcases (⟨runN hkdf384Prog o 27 s3, rfl⟩ : ∃ x, runN hkdf384Prog o 27 s3 = x) with ⟨s4, hs4⟩
  rw [hs4] at h4
  rcases h4 with ⟨pc4, hh4, hf4, cs4, ls4, dm4, gp4, ic4, mr04, mr14, b4, wr4⟩
  have h5 := sec_add64_poll2_and_ret o s4 retPc cs pc4 hh4 hf4
    (cs4.trans (cs3.trans (cs2.trans (cs1.trans hcs)))) hret
    (ls4 ▸ ls3 ▸ ls2 ▸ ls1 ▸ hls) b4
  rcases h5 with ⟨pc5, hh5, hf5, cs5, ls5, dm5, ic5, w05, w15, w315, gp5, wr5⟩
  have htot : runN hkdf384Prog o 85 s = runN hkdf384Prog o 16 s4 := by
    rw [show (85 : Nat) = 10 + (12 + (20 + (27 + 16))) by decide,
        runN_add, hs1, runN_add, hs2, runN_add, hs3, runN_add, hs4]
  rw [htot]
  refine ⟨pc5, hh5, hf5, cs5, ls5.trans (ls4.trans (ls3.trans (ls2.trans ls1))),
    dm5.trans (dm4.trans (dm3.trans (dm2.trans dm1))), by omega, ?_, w315, ?_, ?_⟩
  · have hw19_3 : s3.wregs 19 = carry64MaskVal := by
      rw [wr3 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr2, wr1 19 (by decide) (by decide) (by decide) (by decide) (by decide), hw19]
    rw [w05, w15, mr04, mr14, hw19_3, w103, w113, w03, w13, w53, w73, w23, w63,
        mr02, mr12, wr2, mr01, mr11, w01, w11, w21, w31, w41, w51, w61, w71]
    exact sec_add64_alg (s.wregs 0) (s.wregs 1) (s.wregs 2) (s.wregs 3)
      (o.maiRand s.mai.randIdx) (o.maiRand s3.mai.randIdx)
      (o.urnd s.urndIdx) (o.urnd (s.urndIdx + 1)) (s4.wregs 4)
  · intro r hr; rw [gp5 r hr, gp4, gp3, gp2 r hr, gp1]
  · intro r h0 h1' h2' h3' h4' h5' h6' h7' h10' h11' h31'
    rw [wr5 r h0 h1' h4' h31',
        wr4 r h1' h2' h3' h4' h5' h6' h7' h10' h11' h31',
        wr3 r h0 h2' h3' h6' h10' h11' h31', wr2,
        wr1 r h4' h5' h6' h7' h31']

-- ============================================================================
-- 3. `isw_and` (pc 561..576, 16 instructions)
-- ============================================================================
theorem isw_and_spec (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_isw_and)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 561 576) :
    let s' := runN hkdf384Prog o 16 s
    let r := o.urnd s.urndIdx
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.gprs = s.gprs ∧
    s'.insnCnt = s.insnCnt + 16 ∧
    s'.wregs 0 = ((s.wregs 0 &&& s.wregs 2) ^^^ r) ^^^ (s.wregs 0 &&& s.wregs 3) ∧
    s'.wregs 1 = ((s.wregs 1 &&& s.wregs 3) ^^^ r) ^^^ (s.wregs 1 &&& s.wregs 2) ∧
    (∀ reg : RegIdx, reg ≠ 0 → reg ≠ 1 → reg ≠ 4 → reg ≠ 5 → reg ≠ 6 → reg ≠ 7 → s'.wregs reg = s.wregs reg) := by
  have hpc' : s.pc = 561 := hpc
  dsimp only
  rw [runN_succ, step_bnWsrr_urnd hhalt hfault (by rw [hpc']; exact hkdf384Prog_561)
      (loopEndNe_of_outside hls (by rw [hpc']; decide) (by rw [hpc']; decide))]
  dsimp only [advanceMai]; rw [hpc']; simp only [Nat.reduceAdd]
  sstep step_bnAnd hkdf384Prog_562 hls
  simp only [setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 7 by decide),
             setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 7 by decide)]
  sstep step_bnXor hkdf384Prog_563 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (7 : RegIdx) ≠ 4 by decide)]
  sstep step_bnAnd hkdf384Prog_564 hls
  simp only [setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (0 : RegIdx) ≠ 7 by decide),
             setW_ne _ _ _ _ (show (3 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (3 : RegIdx) ≠ 7 by decide)]
  sstep step_bnWsrr_urnd hkdf384Prog_565 hls
  sstep step_bnXor hkdf384Prog_566 hls
  simp only [setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 0 by decide), setW_self]
  sstep step_bnWsrr_urnd hkdf384Prog_567 hls
  sstep step_bnAnd hkdf384Prog_568 hls
  simp only [setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 7 by decide),
             setW_ne _ _ _ _ (show (3 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (3 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (3 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (3 : RegIdx) ≠ 7 by decide)]
  sstep step_bnXor hkdf384Prog_569 hls
  simp only [setW_self,
             setW_ne _ _ _ _ (show (7 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (7 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (7 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (7 : RegIdx) ≠ 4 by decide)]
  sstep step_bnAnd hkdf384Prog_570 hls
  simp only [setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 7 by decide),
             setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 0 by decide),
             setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 7 by decide)]
  sstep step_bnWsrr_urnd hkdf384Prog_571 hls
  sstep step_bnXor hkdf384Prog_572 hls
  simp only [setW_ne _ _ _ _ (show (5 : RegIdx) ≠ 1 by decide),
             setW_ne _ _ _ _ (show (5 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 1 by decide), setW_self]
  sstep step_bnWsrr_urnd hkdf384Prog_573 hls
  sstep step_bnWsrr_urnd hkdf384Prog_574 hls
  sstep step_bnWsrr_urnd hkdf384Prog_575 hls
  rw [runN_succ, step_ret (hp := hkdf384Prog_576)]
  · rw [runN_zero]; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_⟩
    · simp [setW]
    · simp [setW]
    · intro reg h0 h1 h4 h5 h6 h7; simp [h0, h1, h4, h5, h6, h7]
  · rfl
  · rfl
  · exact hcs
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)

-- ============================================================================
private theorem and_lane64Mask_xor_lane64Mask (a b : Word256) :
    ((a &&& lane64Mask) ^^^ (lane64Mask &&& b)) &&& lane64Mask =
    ((a &&& lane64Mask) ^^^ (lane64Mask &&& b)) := by
  unfold lane64Mask; bv_decide

-- 4. `sha384_ch` (pc 577..593 + isw_and, 33 instructions)
-- ============================================================================
theorem sha384_ch_spec (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_sha384_ch)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 561 593)
    (hw20 : s.wregs 20 = lane64Mask)
    (hw27 : s.wregs 27 = lane64Mask &&& (s.wregs 25 >>> 192))
    (hw10 : s.wregs 10 = lane64Mask &&& (s.wregs 16 >>> 192)) :
    let s' := runN hkdf384Prog o 33 s
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + 33 ∧
    s'.wregs 27 ^^^ s'.wregs 30 =
      (sha512Ch (getLane64 (s.wregs 25 ^^^ s.wregs 16) 3)
                (getLane64 (s.wregs 25 ^^^ s.wregs 16) 2)
                (getLane64 (s.wregs 25 ^^^ s.wregs 16) 1)).zeroExtend 256 ∧
    s'.wregs 27 &&& lane64Mask = s'.wregs 27 ∧
    s'.wregs 30 &&& lane64Mask = s'.wregs 30 ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ≠ 7 → s'.gprs r = s.gprs r) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 →
                   r ≠ 27 → r ≠ 29 → r ≠ 30 → r ≠ 31 → s'.wregs r = s.wregs r) := by
  have hpc' : s.pc = 577 := hpc
  have hpre :
      let s1 := runN hkdf384Prog o 11 s
      s1.pc = pc_isw_and ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 588 :: cs ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.insnCnt = s.insnCnt + 11 ∧
      s1.gprs 7 = BitVec.ofNat 32 (retPc * 4) ∧
      (∀ r : RegIdx, r ≠ 7 → s1.gprs r = s.gprs r) ∧
      s1.wregs 0 = lane64Mask &&& (s.wregs 25 >>> 192) ∧
      s1.wregs 1 = lane64Mask &&& (s.wregs 16 >>> 192) ∧
      s1.wregs 2 = (lane64Mask &&& (s.wregs 25 >>> 128)) ^^^ (lane64Mask &&& (s.wregs 25 >>> 64)) ∧
      s1.wregs 3 = (lane64Mask &&& (s.wregs 16 >>> 128)) ^^^ (lane64Mask &&& (s.wregs 16 >>> 64)) ∧
      s1.wregs 29 = lane64Mask &&& (s.wregs 25 >>> 64) ∧
      s1.wregs 30 = lane64Mask &&& (s.wregs 16 >>> 64) ∧
      (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 29 → r ≠ 30 → r ≠ 31 → s1.wregs r = s.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnAnd hhalt hfault (by rw [hpc']; exact hkdf384Prog_577)
        (loopEndNe_of_outside hls (by rw [hpc']; decide) (by rw [hpc']; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc', hw20]; simp only [Nat.reduceAdd]
    sstep step_bnAnd hkdf384Prog_578 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (25 : RegIdx) ≠ 2 by decide), hw20]
    sstep step_bnXor hkdf384Prog_579 hls
    simp only [setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 29 by decide), setW_self]
    sstep step_bnMov hkdf384Prog_580 hls
    simp only [setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 29 by decide), hw27]
    sstep step_bnXor hkdf384Prog_581 hls
    sstep step_bnAnd hkdf384Prog_582 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 29 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 29 by decide), hw20]
    sstep step_bnAnd hkdf384Prog_583 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 3 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 29 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 3 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (16 : RegIdx) ≠ 29 by decide), hw20]
    sstep step_bnXor hkdf384Prog_584 hls
    simp only [setW_ne _ _ _ _ (show (3 : RegIdx) ≠ 30 by decide), setW_self]
    sstep step_bnMov hkdf384Prog_585 hls
    simp only [setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 3 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 30 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 29 by decide), hw10]
    rw [runN_succ, step_addi_pop_x1 (hp := hkdf384Prog_586) (retPc := retPc) (cs := cs)]
    rotate_left
    · rfl
    · rfl
    · decide
    · decide
    · exact hcs
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_587)]
    rotate_left
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, by simp [setX], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr; simp [hr]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · intro r h0 h1 h2 h3 h29 h30 h31; simp [h0, h1, h2, h3, h29, h30, h31]
  have hpost : ∀ s2 : State, s2.pc = 588 → s2.halted = false → s2.faulted = false →
      s2.callStack = cs → LoopEndOutside s2.loopStack 561 593 →
      s2.gprs 7 = BitVec.ofNat 32 (retPc * 4) → s2.wregs 20 = lane64Mask →
      let s3 := runN hkdf384Prog o 6 s2
      s3.pc = retPc ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = cs ∧ s3.loopStack = s2.loopStack ∧
      s3.dmem = s2.dmem ∧ s3.gprs = s2.gprs ∧
      s3.insnCnt = s2.insnCnt + 6 ∧
      s3.wregs 27 = (s2.wregs 0 &&& lane64Mask) ^^^ s2.wregs 29 ∧
      s3.wregs 30 = (s2.wregs 1 &&& lane64Mask) ^^^ s2.wregs 30 ∧
      s3.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 27 → r ≠ 30 → r ≠ 31 → s3.wregs r = s2.wregs r) := by
    intro s2 h2 hh2 hf2 hcs2 hls2 hx7_2 hw20_2
    dsimp only
    rw [runN_succ, step_bnAnd hh2 hf2 (by rw [h2]; exact hkdf384Prog_588)
        (loopEndNe_of_outside hls2 (by rw [h2]; decide) (by rw [h2]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [h2, hw20_2]; simp only [BitVec.shiftLeft_zero, Nat.reduceAdd]
    sstep step_bnXor hkdf384Prog_589 hls2
    simp only [setW_self, setW_ne _ _ _ _ (show (29 : RegIdx) ≠ 0 by decide)]
    sstep step_bnXor hkdf384Prog_590 hls2
    sstep step_bnAnd hkdf384Prog_591 hls2
    simp only [setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide), hw20_2]
    sstep step_bnXor hkdf384Prog_592 hls2
    simp only [setW_self,
               setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 1 by decide),
               setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 27 by decide),
               setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 0 by decide)]
    rw [runN_succ, step_jalr_reg (hp := hkdf384Prog_593) (retPc := retPc)]
    · rw [runN_zero]; dsimp only
      refine ⟨rfl, rfl, rfl, hcs2, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_⟩
      · simp [setW]
      · simp [setW]
      · simp [setW, BitVec.xor_self]
      · intro r h0 h1 h27 h30 h31; simp [h0, h1, h27, h30, h31]
    · rfl
    · rfl
    · decide
    · decide
    · exact hx7_2
    · exact hret
    · dsimp only; exact loopEndNe_of_outside hls2 (by decide) (by decide)
  dsimp only
  rcases (⟨runN hkdf384Prog o 11 s, rfl⟩ : ∃ x, runN hkdf384Prog o 11 s = x) with ⟨s1, hs1⟩
  rw [hs1] at hpre
  rcases hpre with ⟨pc1, hh1, hf1, cs1, ls1, dm1, ic1, x71, gp1, w01, w11, w21, w31, w291, w301, wr1⟩
  have hmid := isw_and_spec o s1 588 cs pc1 hh1 hf1 cs1 (by decide)
    (loopEndOutside_mono (ls1 ▸ hls) (by decide) (by decide))
  rcases (⟨runN hkdf384Prog o 16 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 16 s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at hmid
  rcases hmid with ⟨pc2, hh2, hf2, cs2, ls2, dm2, gp2, ic2, w02, w12, wr2⟩
  have hw20_2 : s2.wregs 20 = lane64Mask := by
    rw [wr2 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        wr1 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw20]
  have hp := hpost s2 pc2 hh2 hf2 cs2 (ls2 ▸ ls1 ▸ hls) (gp2 ▸ x71) hw20_2
  rcases hp with ⟨pc3, hh3, hf3, cs3, ls3, dm3, gp3, ic3, w273, w303, w313, wr3⟩
  have htot : runN hkdf384Prog o 33 s = runN hkdf384Prog o 6 s2 := by
    rw [show (33 : Nat) = 11 + (16 + 6) by decide, runN_add, hs1, runN_add, hs2]
  rw [htot]
  have hw29_2 : s2.wregs 29 = lane64Mask &&& (s.wregs 25 >>> 64) := by
    rw [wr2 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w291]
  have hw30_2 : s2.wregs 30 = lane64Mask &&& (s.wregs 16 >>> 64) := by
    rw [wr2 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w301]
  refine ⟨pc3, hh3, hf3, cs3, ls3.trans (ls2.trans ls1), dm3.trans (dm2.trans dm1), by omega, ?_, ?_, ?_, w313, ?_, ?_⟩
  · rw [w273, w303, hw29_2, hw30_2, w02, w12, w01, w11, w21, w31]
    exact sha384_ch_alg (s.wregs 25) (s.wregs 16) (o.urnd s1.urndIdx)
  · rw [w273, hw29_2]; exact and_lane64Mask_xor_lane64Mask _ _
  · rw [w303, hw30_2]; exact and_lane64Mask_xor_lane64Mask _ _
  · intro r hr; rw [gp3, gp2, gp1 r hr]
  · intro r h0 h1' h2' h3' h4' h5' h6' h7' h27' h29' h30' h31'
    rw [wr3 r h0 h1' h27' h30' h31',
        wr2 r h0 h1' h4' h5' h6' h7',
        wr1 r h0 h1' h2' h3' h29' h30' h31']

-- ============================================================================
-- 5. `sha384_maj` (pc 594..612 + isw_and, 35 instructions)
-- ============================================================================
theorem sha384_maj_spec (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_sha384_maj)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 561 612)
    (hw20 : s.wregs 20 = lane64Mask)
    (hw28 : s.wregs 28 = lane64Mask &&& (s.wregs 26 >>> 192))
    (hw10 : s.wregs 10 = lane64Mask &&& (s.wregs 17 >>> 192)) :
    let s' := runN hkdf384Prog o 35 s
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + 35 ∧
    s'.wregs 0 ^^^ s'.wregs 1 =
      (sha512Maj (getLane64 (s.wregs 26 ^^^ s.wregs 17) 3)
                 (getLane64 (s.wregs 26 ^^^ s.wregs 17) 2)
                 (getLane64 (s.wregs 26 ^^^ s.wregs 17) 1)).zeroExtend 256 ∧
    s'.wregs 0 &&& lane64Mask = s'.wregs 0 ∧
    s'.wregs 1 &&& lane64Mask = s'.wregs 1 ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ≠ 7 → s'.gprs r = s.gprs r) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 →
                   r ≠ 31 → s'.wregs r = s.wregs r) := by
  have hpc' : s.pc = 594 := hpc
  have hpre :
      let s1 := runN hkdf384Prog o 13 s
      s1.pc = pc_isw_and ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 607 :: cs ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.insnCnt = s.insnCnt + 13 ∧
      s1.gprs 7 = BitVec.ofNat 32 (retPc * 4) ∧
      (∀ r : RegIdx, r ≠ 7 → s1.gprs r = s.gprs r) ∧
      s1.wregs 0 = (lane64Mask &&& (s.wregs 26 >>> 192)) ^^^ (lane64Mask &&& (s.wregs 26 >>> 128)) ∧
      s1.wregs 2 = (lane64Mask &&& (s.wregs 26 >>> 192)) ^^^ (lane64Mask &&& (s.wregs 26 >>> 64)) ∧
      s1.wregs 1 = (lane64Mask &&& (s.wregs 17 >>> 192)) ^^^ (lane64Mask &&& (s.wregs 17 >>> 128)) ∧
      s1.wregs 3 = (lane64Mask &&& (s.wregs 17 >>> 192)) ^^^ (lane64Mask &&& (s.wregs 17 >>> 64)) ∧
      (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 31 → s1.wregs r = s.wregs r) := by
    dsimp only
    rw [runN_succ, step_bnAnd hhalt hfault (by rw [hpc']; exact hkdf384Prog_594)
        (loopEndNe_of_outside hls (by rw [hpc']; decide) (by rw [hpc']; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc', hw20]; simp only [Nat.reduceAdd]
    sstep step_bnAnd hkdf384Prog_595 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (26 : RegIdx) ≠ 2 by decide), hw20]
    sstep step_bnXor hkdf384Prog_596 hls
    simp only [setW_ne _ _ _ _ (show (28 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (28 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (2 : RegIdx) ≠ 4 by decide), hw28, setW_self]
    sstep step_bnXor hkdf384Prog_597 hls
    simp only [setW_ne _ _ _ _ (show (28 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (28 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (28 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 0 by decide), hw28, setW_self]
    sstep step_bnWsrr_urnd hkdf384Prog_598 hls
    sstep step_bnXor hkdf384Prog_599 hls
    sstep step_bnAnd hkdf384Prog_600 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 0 by decide), hw20]
    sstep step_bnAnd hkdf384Prog_601 hls
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 3 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 3 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (17 : RegIdx) ≠ 0 by decide), hw20]
    sstep step_bnXor hkdf384Prog_602 hls
    simp only [setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 3 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (3 : RegIdx) ≠ 4 by decide), hw10, setW_self]
    sstep step_bnXor hkdf384Prog_603 hls
    simp only [setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 1 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 3 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 1 by decide), hw10, setW_self]
    sstep step_bnWsrr_urnd hkdf384Prog_604 hls
    rw [runN_succ, step_addi_pop_x1 (hp := hkdf384Prog_605) (retPc := retPc) (cs := cs)]
    rotate_left
    · rfl
    · rfl
    · decide
    · decide
    · exact hcs
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_606)]
    rotate_left
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, by simp [setX], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr; simp [hr]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · intro r h0 h1 h2 h3 h4 h31; simp [h0, h1, h2, h3, h4, h31]
  have hpost : ∀ s2 : State, s2.pc = 607 → s2.halted = false → s2.faulted = false →
      s2.callStack = cs → LoopEndOutside s2.loopStack 561 612 →
      s2.gprs 7 = BitVec.ofNat 32 (retPc * 4) → s2.wregs 20 = lane64Mask →
      let s3 := runN hkdf384Prog o 6 s2
      s3.pc = retPc ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = cs ∧ s3.loopStack = s2.loopStack ∧
      s3.dmem = s2.dmem ∧ s3.gprs = s2.gprs ∧
      s3.insnCnt = s2.insnCnt + 6 ∧
      s3.wregs 0 = (s2.wregs 0 &&& lane64Mask) ^^^ s2.wregs 28 ∧
      s3.wregs 1 = (s2.wregs 1 &&& lane64Mask) ^^^ s2.wregs 10 ∧
      s3.wregs 31 = 0#256 ∧
      (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 31 → s3.wregs r = s2.wregs r) := by
    intro s2 h2 hh2 hf2 hcs2 hls2 hx7_2 hw20_2
    dsimp only
    rw [runN_succ, step_bnAnd hh2 hf2 (by rw [h2]; exact hkdf384Prog_607)
        (loopEndNe_of_outside hls2 (by rw [h2]; decide) (by rw [h2]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [h2, hw20_2]; simp only [BitVec.shiftLeft_zero, Nat.reduceAdd]
    sstep step_bnXor hkdf384Prog_608 hls2
    simp only [setW_self, setW_ne _ _ _ _ (show (28 : RegIdx) ≠ 0 by decide)]
    sstep step_bnXor hkdf384Prog_609 hls2
    sstep step_bnAnd hkdf384Prog_610 hls2
    simp only [setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide), hw20_2]
    sstep step_bnXor hkdf384Prog_611 hls2
    simp only [setW_self,
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 1 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (10 : RegIdx) ≠ 0 by decide)]
    rw [runN_succ, step_jalr_reg (hp := hkdf384Prog_612) (retPc := retPc)]
    · rw [runN_zero]; dsimp only
      refine ⟨rfl, rfl, rfl, hcs2, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_⟩
      · simp [setW]
      · simp [setW]
      · simp [setW, BitVec.xor_self]
      · intro r h0 h1 h31; simp [h0, h1, h31]
    · rfl
    · rfl
    · decide
    · decide
    · exact hx7_2
    · exact hret
    · dsimp only; exact loopEndNe_of_outside hls2 (by decide) (by decide)
  dsimp only
  rcases (⟨runN hkdf384Prog o 13 s, rfl⟩ : ∃ x, runN hkdf384Prog o 13 s = x) with ⟨s1, hs1⟩
  rw [hs1] at hpre
  rcases hpre with ⟨pc1, hh1, hf1, cs1, ls1, dm1, ic1, x71, gp1, w01, w21, w11, w31, wr1⟩
  have hmid := isw_and_spec o s1 607 cs pc1 hh1 hf1 cs1 (by decide)
    (loopEndOutside_mono (ls1 ▸ hls) (by decide) (by decide))
  rcases (⟨runN hkdf384Prog o 16 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 16 s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at hmid
  rcases hmid with ⟨pc2, hh2, hf2, cs2, ls2, dm2, gp2, ic2, w02, w12, wr2⟩
  have hw20_2 : s2.wregs 20 = lane64Mask := by
    rw [wr2 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        wr1 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw20]
  have hp := hpost s2 pc2 hh2 hf2 cs2 (ls2 ▸ ls1 ▸ hls) (gp2 ▸ x71) hw20_2
  rcases hp with ⟨pc3, hh3, hf3, cs3, ls3, dm3, gp3, ic3, w03, w13, w313, wr3⟩
  have htot : runN hkdf384Prog o 35 s = runN hkdf384Prog o 6 s2 := by
    rw [show (35 : Nat) = 13 + (16 + 6) by decide, runN_add, hs1, runN_add, hs2]
  rw [htot]
  have hw28_2 : s2.wregs 28 = lane64Mask &&& (s.wregs 26 >>> 192) := by
    rw [wr2 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        wr1 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw28]
  have hw10_2 : s2.wregs 10 = lane64Mask &&& (s.wregs 17 >>> 192) := by
    rw [wr2 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        wr1 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw10]
  refine ⟨pc3, hh3, hf3, cs3, ls3.trans (ls2.trans ls1), dm3.trans (dm2.trans dm1), by omega, ?_, ?_, ?_, w313, ?_, ?_⟩
  · rw [w03, w13, hw28_2, hw10_2, w02, w12, w01, w11, w21, w31]
    exact sha384_maj_alg (s.wregs 26) (s.wregs 17) (o.urnd s1.urndIdx)
  · rw [w03, hw28_2]; exact and_lane64Mask_xor_lane64Mask _ _
  · rw [w13, hw10_2]; exact and_lane64Mask_xor_lane64Mask _ _
  · intro r hr; rw [gp3, gp2, gp1 r hr]
  · intro r h0 h1' h2' h3' h4' h5' h6' h7' h31'
    rw [wr3 r h0 h1' h31', wr2 r h0 h1' h4' h5' h6' h7', wr1 r h0 h1' h2' h3' h4' h31']

-- ============================================================================
-- 6. `sha384_expand_w_word` (pc 613..661 + 2×sec_add64, 219 instructions)
-- ============================================================================

private theorem sha384_expand_s0_sigmas (o : Oracles) (s : State)
    (hpc : s.pc = 613) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 491 661)
    (hw20 : s.wregs 20 = lane64Mask) (hw31 : s.wregs 31 = 0#256) :
    let s' := runN hkdf384Prog o 17 s
    s'.pc = 630 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.gprs = s.gprs ∧
    s'.insnCnt = s.insnCnt + 17 ∧
    s'.wregs 27 = (sha512SmallSigma1 (getLane64 (s.wregs 24) 2)).zeroExtend 256 ∧
    s'.wregs 28 = (sha512SmallSigma0 (getLane64 (s.wregs 21) 1)).zeroExtend 256 ∧
    (∀ r : RegIdx, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 27 → r ≠ 28 → s'.wregs r = s.wregs r) := by
  dsimp only
  rw [runN_succ, step_bnAnd hhalt hfault (by rw [hpc]; exact hkdf384Prog_613)
      (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc, hw20]; simp only [Nat.reduceAdd]
  sstep step_bnRshi hkdf384Prog_614 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 4 by decide), hw31]
  sstep step_bnRshi hkdf384Prog_615 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide)]
  sstep step_bnRshi hkdf384Prog_616 hls
  simp only [setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 27 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (5 : RegIdx) ≠ 27 by decide), setW_self]
  sstep step_bnRshi hkdf384Prog_617 hls
  simp only [setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 27 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 27 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide), hw31, setW_self]
  sstep step_bnXor hkdf384Prog_618 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 6 by decide)]
  sstep step_bnXor hkdf384Prog_619 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 27 by decide),
             setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 5 by decide)]
  sstep step_bnAnd hkdf384Prog_620 hls
  simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 27 by decide),
             setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (21 : RegIdx) ≠ 27 by decide),
             setW_ne _ _ _ _ (show (21 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (21 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (21 : RegIdx) ≠ 4 by decide), hw20]
  sstep step_bnRshi hkdf384Prog_621 hls
  simp only [setW_self,
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 27 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 6 by decide), hw31]
  sstep step_bnRshi hkdf384Prog_622 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide)]
  sstep step_bnRshi hkdf384Prog_623 hls
  simp only [setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 28 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (5 : RegIdx) ≠ 28 by decide), setW_self]
  sstep step_bnRshi hkdf384Prog_624 hls
  simp only [setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 28 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 27 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 28 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide), hw31, setW_self]
  sstep step_bnXor hkdf384Prog_625 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (28 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (28 : RegIdx) ≠ 6 by decide)]
  sstep step_bnXor hkdf384Prog_626 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 28 by decide),
             setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 5 by decide)]
  sstep step_bnWsrr_urnd hkdf384Prog_627 hls
  sstep step_bnWsrr_urnd hkdf384Prog_628 hls
  sstep step_bnWsrr_urnd hkdf384Prog_629 hls
  rw [runN_zero]; dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_⟩
  · simp only [setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 6 by decide),
               setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 28 by decide), setW_self]
    exact sha384_smallSigma1_alg (s.wregs 24)
  · simp only [setW_ne _ _ _ _ (show (28 : RegIdx) ≠ 6 by decide),
               setW_ne _ _ _ _ (show (28 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (28 : RegIdx) ≠ 4 by decide), setW_self]
    exact sha384_smallSigma0_alg (s.wregs 21)
  · intro r h4 h5 h6 h27 h28; simp [h4, h5, h6, h27, h28]

private theorem sha384_expand_s1_sigmas (o : Oracles) (s : State)
    (hpc : s.pc = 630) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 491 661)
    (hw20 : s.wregs 20 = lane64Mask) (hw31 : s.wregs 31 = 0#256) :
    let s' := runN hkdf384Prog o 17 s
    s'.pc = 647 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.gprs = s.gprs ∧
    s'.insnCnt = s.insnCnt + 17 ∧
    s'.wregs 29 = (sha512SmallSigma1 (getLane64 (s.wregs 15) 2)).zeroExtend 256 ∧
    s'.wregs 30 = (sha512SmallSigma0 (getLane64 (s.wregs 12) 1)).zeroExtend 256 ∧
    (∀ r : RegIdx, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 29 → r ≠ 30 → s'.wregs r = s.wregs r) := by
  dsimp only
  rw [runN_succ, step_bnAnd hhalt hfault (by rw [hpc]; exact hkdf384Prog_630)
      (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc, hw20]; simp only [Nat.reduceAdd]
  sstep step_bnRshi hkdf384Prog_631 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 4 by decide), hw31]
  sstep step_bnRshi hkdf384Prog_632 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide)]
  sstep step_bnRshi hkdf384Prog_633 hls
  simp only [setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 29 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (5 : RegIdx) ≠ 29 by decide), setW_self]
  sstep step_bnRshi hkdf384Prog_634 hls
  simp only [setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 29 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 29 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide), hw31, setW_self]
  sstep step_bnXor hkdf384Prog_635 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (29 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (29 : RegIdx) ≠ 6 by decide)]
  sstep step_bnXor hkdf384Prog_636 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 29 by decide),
             setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 5 by decide)]
  sstep step_bnAnd hkdf384Prog_637 hls
  simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 29 by decide),
             setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 29 by decide),
             setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 4 by decide), hw20]
  sstep step_bnRshi hkdf384Prog_638 hls
  simp only [setW_self,
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 29 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 6 by decide), hw31]
  sstep step_bnRshi hkdf384Prog_639 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide)]
  sstep step_bnRshi hkdf384Prog_640 hls
  simp only [setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 30 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (5 : RegIdx) ≠ 30 by decide), setW_self]
  sstep step_bnRshi hkdf384Prog_641 hls
  simp only [setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 30 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 4 by decide),
             setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 29 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 6 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 30 by decide),
             setW_ne _ _ _ _ (show (4 : RegIdx) ≠ 5 by decide), hw31, setW_self]
  sstep step_bnXor hkdf384Prog_642 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 5 by decide),
             setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 6 by decide)]
  sstep step_bnXor hkdf384Prog_643 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 30 by decide),
             setW_ne _ _ _ _ (show (6 : RegIdx) ≠ 5 by decide)]
  sstep step_bnWsrr_urnd hkdf384Prog_644 hls
  sstep step_bnWsrr_urnd hkdf384Prog_645 hls
  sstep step_bnWsrr_urnd hkdf384Prog_646 hls
  rw [runN_zero]; dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_⟩
  · simp only [setW_ne _ _ _ _ (show (29 : RegIdx) ≠ 6 by decide),
               setW_ne _ _ _ _ (show (29 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (29 : RegIdx) ≠ 4 by decide),
               setW_ne _ _ _ _ (show (29 : RegIdx) ≠ 30 by decide), setW_self]
    exact sha384_smallSigma1_alg (s.wregs 15)
  · simp only [setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 6 by decide),
               setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 5 by decide),
               setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 4 by decide), setW_self]
    exact sha384_smallSigma0_alg (s.wregs 12)
  · intro r h4 h5 h6 h29 h30; simp [h4, h5, h6, h29, h30]

private theorem sha384_expand_pack_xor (w21 w12 w23 w14 w24 w15 : Word256) :
    let s1_0 := (sha512SmallSigma1 (getLane64 w24 2)).zeroExtend 256
    let s0_0 := (sha512SmallSigma0 (getLane64 w21 1)).zeroExtend 256
    let s1_1 := (sha512SmallSigma1 (getLane64 w15 2)).zeroExtend 256
    let s0_1 := (sha512SmallSigma0 (getLane64 w12 1)).zeroExtend 256
    let a0 := (lane64Mask &&& w21) ||| (s0_0 <<< 64)
    let a1 := (lane64Mask &&& w12) ||| (s0_1 <<< 64)
    let b0 := s1_0 ||| ((lane64Mask &&& (w23 >>> 64)) <<< 64)
    let b1 := s1_1 ||| ((lane64Mask &&& (w14 >>> 64)) <<< 64)
    (a0 ^^^ a1 = (lane64Mask &&& (w21 ^^^ w12)) ||| (((sha512SmallSigma0 (getLane64 (w21 ^^^ w12) 1)).zeroExtend 256) <<< 64)) ∧
    (b0 ^^^ b1 = ((sha512SmallSigma1 (getLane64 (w24 ^^^ w15) 2)).zeroExtend 256) ||| ((lane64Mask &&& ((w23 ^^^ w14) >>> 64)) <<< 64)) := by
  dsimp only
  unfold lane64Mask sha512SmallSigma0 sha512SmallSigma1 rotr64 getLane64
  constructor <;> bv_decide

private theorem bnRshi_zero_xor_64 (a b : Word256) :
    bnRshiOp 0#256 a 64 ^^^ bnRshiOp 0#256 b 64 = bnRshiOp 0#256 (a ^^^ b) 64 := by
  unfold bnRshiOp; bv_decide

private theorem getLane64_0_of_and_lane64Mask (v : Word256) (x : Word64)
    (h : v &&& lane64Mask = x.zeroExtend 256) :
    getLane64 v 0 = x := by
  unfold lane64Mask getLane64 at *
  bv_decide

theorem sha384_expand_w_word_spec (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_sha384_expand_w_word)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 491 661)
    (hw19 : s.wregs 19 = carry64MaskVal)
    (hw20 : s.wregs 20 = lane64Mask)
    (hw31 : s.wregs 31 = 0#256)
    (hx23 : s.gprs 23 = 0x2F#32) :
    let s' := runN hkdf384Prog o 219 s
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + 219 ∧
    getLane64 (s'.wregs 0 ^^^ s'.wregs 1) 0 =
      sha512SmallSigma1 (getLane64 (s.wregs 24 ^^^ s.wregs 15) 2) +
      getLane64 (s.wregs 23 ^^^ s.wregs 14) 1 +
      sha512SmallSigma0 (getLane64 (s.wregs 21 ^^^ s.wregs 12) 1) +
      getLane64 (s.wregs 21 ^^^ s.wregs 12) 0 ∧
    s'.wregs 31 = 0#256 ∧
    (∀ r : RegIdx, r ≠ 20 → s'.gprs r = s.gprs r) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 →
                   r ≠ 10 → r ≠ 11 → r ≠ 27 → r ≠ 28 → r ≠ 29 → r ≠ 30 → r ≠ 31 →
                   s'.wregs r = s.wregs r) := by
  have hpack : ∀ s2 : State, s2.pc = 647 → s2.halted = false → s2.faulted = false →
      LoopEndOutside s2.loopStack 491 661 → s2.wregs 20 = lane64Mask →
      let s3 := runN hkdf384Prog o 10 s2
      s3.pc = pc_sec_add64 ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = 657 :: s2.callStack ∧ s3.loopStack = s2.loopStack ∧
      s3.dmem = s2.dmem ∧ s3.gprs = s2.gprs ∧
      s3.insnCnt = s2.insnCnt + 10 ∧
      s3.wregs 0 = (lane64Mask &&& s2.wregs 21) ||| (s2.wregs 28 <<< 64) ∧
      s3.wregs 2 = s2.wregs 27 ||| ((lane64Mask &&& (s2.wregs 23 >>> 64)) <<< 64) ∧
      s3.wregs 1 = (lane64Mask &&& s2.wregs 12) ||| (s2.wregs 30 <<< 64) ∧
      s3.wregs 3 = s2.wregs 29 ||| ((lane64Mask &&& (s2.wregs 14 >>> 64)) <<< 64) ∧
      (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 31 → s3.wregs r = s2.wregs r) := by
    intro s2 h2 hh2 hf2 hls2 hw20_2
    dsimp only
    rw [runN_succ, step_bnAnd hh2 hf2 (by rw [h2]; exact hkdf384Prog_647)
        (loopEndNe_of_outside hls2 (by rw [h2]; decide) (by rw [h2]; decide))]
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [h2, hw20_2]; simp only [BitVec.shiftLeft_zero, Nat.reduceAdd]
    sstep step_bnOr hkdf384Prog_648 hls2
    simp only [setW_self, setW_ne _ _ _ _ (show (28 : RegIdx) ≠ 0 by decide)]
    sstep step_bnAnd hkdf384Prog_649 hls2
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (23 : RegIdx) ≠ 0 by decide), hw20_2]
    sstep step_bnOr hkdf384Prog_650 hls2
    simp only [setW_self, setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (27 : RegIdx) ≠ 0 by decide)]
    sstep step_bnXor hkdf384Prog_651 hls2
    sstep step_bnAnd hkdf384Prog_652 hls2
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (12 : RegIdx) ≠ 0 by decide), hw20_2]
    sstep step_bnOr hkdf384Prog_653 hls2
    simp only [setW_self, setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 1 by decide),
               setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (30 : RegIdx) ≠ 0 by decide)]
    sstep step_bnAnd hkdf384Prog_654 hls2
    simp only [setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 1 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (20 : RegIdx) ≠ 0 by decide),
               setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 1 by decide),
               setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (14 : RegIdx) ≠ 0 by decide), hw20_2]
    sstep step_bnOr hkdf384Prog_655 hls2
    simp only [setW_self, setW_ne _ _ _ _ (show (29 : RegIdx) ≠ 3 by decide),
               setW_ne _ _ _ _ (show (29 : RegIdx) ≠ 1 by decide),
               setW_ne _ _ _ _ (show (29 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (29 : RegIdx) ≠ 2 by decide),
               setW_ne _ _ _ _ (show (29 : RegIdx) ≠ 0 by decide)]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_656)]
    rotate_left
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls2 (by decide) (by decide)
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · intro r h0 h1 h2' h3 h31; simp [h0, h1, h2', h3, h31]
  have hmid2 : ∀ s4 : State, s4.pc = 657 → s4.halted = false → s4.faulted = false →
      LoopEndOutside s4.loopStack 491 661 → s4.wregs 31 = 0#256 →
      let s5 := runN hkdf384Prog o 4 s4
      s5.pc = pc_sec_add64 ∧ s5.halted = false ∧ s5.faulted = false ∧
      s5.callStack = 661 :: s4.callStack ∧ s5.loopStack = s4.loopStack ∧
      s5.dmem = s4.dmem ∧ s5.gprs = s4.gprs ∧
      s5.insnCnt = s4.insnCnt + 4 ∧
      s5.wregs 0 = s4.wregs 0 ∧ s5.wregs 1 = s4.wregs 1 ∧
      s5.wregs 2 = bnRshiOp 0#256 (s4.wregs 0) 64 ∧
      s5.wregs 3 = bnRshiOp 0#256 (s4.wregs 1) 64 ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 31 → s5.wregs r = s4.wregs r) := by
    intro s4 h4 hh4 hf4 hls4 hw31_4
    dsimp only
    rw [runN_succ, step_bnRshi hh4 hf4 (by rw [h4]; exact hkdf384Prog_657)
        (loopEndNe_of_outside hls4 (by rw [h4]; decide) (by rw [h4]; decide))]
    dsimp only [advanceMai]; rw [h4, hw31_4]; simp only [Nat.reduceAdd]
    sstep step_bnXor hkdf384Prog_658 hls4
    sstep step_bnRshi hkdf384Prog_659 hls4
    simp only [setW_self, BitVec.xor_self,
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 31 by decide),
               setW_ne _ _ _ _ (show (1 : RegIdx) ≠ 2 by decide)]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_660)]
    rotate_left
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls4 (by decide) (by decide)
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · simp [setW]
    · intro r h2' h3' h31'; simp [h2', h3', h31']
  dsimp only
  have h1 := sha384_expand_s0_sigmas o s hpc hhalt hfault hls hw20 hw31
  rcases (⟨runN hkdf384Prog o 17 s, rfl⟩ : ∃ x, runN hkdf384Prog o 17 s = x) with ⟨s1, hs1⟩
  rw [hs1] at h1
  rcases h1 with ⟨pc1, hh1, hf1, cs1, ls1, dm1, gp1, ic1, w271, w281, wr1⟩
  have hw20_1 : s1.wregs 20 = lane64Mask := by
    rw [wr1 20 (by decide) (by decide) (by decide) (by decide) (by decide), hw20]
  have hw31_1 : s1.wregs 31 = 0#256 := by
    rw [wr1 31 (by decide) (by decide) (by decide) (by decide) (by decide), hw31]
  have h2 := sha384_expand_s1_sigmas o s1 pc1 hh1 hf1 (ls1 ▸ hls) hw20_1 hw31_1
  rcases (⟨runN hkdf384Prog o 17 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 17 s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at h2
  rcases h2 with ⟨pc2, hh2, hf2, cs2, ls2, dm2, gp2, ic2, w292, w302, wr2⟩
  have hw20_2 : s2.wregs 20 = lane64Mask := by
    rw [wr2 20 (by decide) (by decide) (by decide) (by decide) (by decide), hw20_1]
  have h3 := hpack s2 pc2 hh2 hf2 (ls2 ▸ ls1 ▸ hls) hw20_2
  rcases (⟨runN hkdf384Prog o 10 s2, rfl⟩ : ∃ x, runN hkdf384Prog o 10 s2 = x) with ⟨s3, hs3⟩
  rw [hs3] at h3
  rcases h3 with ⟨pc3, hh3, hf3, cs3, ls3, dm3, gp3, ic3, w03, w23, w13, w33, wr3⟩
  have hw19_3 : s3.wregs 19 = carry64MaskVal := by
    rw [wr3 19 (by decide) (by decide) (by decide) (by decide) (by decide),
        wr2 19 (by decide) (by decide) (by decide) (by decide) (by decide),
        wr1 19 (by decide) (by decide) (by decide) (by decide) (by decide), hw19]
  have hx23_3 : s3.gprs 23 = 0x2F#32 := by rw [gp3, gp2, gp1, hx23]
  have h4 := sec_add64_spec o s3 657 s2.callStack pc3 hh3 hf3 cs3 (by decide)
    (loopEndOutside_mono (ls3 ▸ ls2 ▸ ls1 ▸ hls) (by decide) (by decide)) hw19_3 hx23_3
  rcases (⟨runN hkdf384Prog o 85 s3, rfl⟩ : ∃ x, runN hkdf384Prog o 85 s3 = x) with ⟨s4, hs4⟩
  rw [hs4] at h4
  rcases h4 with ⟨pc4, hh4, hf4, cs4, ls4, dm4, ic4, sum4, w314, gp4, wr4⟩
  have h5 := hmid2 s4 pc4 hh4 hf4 (ls4 ▸ ls3 ▸ ls2 ▸ ls1 ▸ hls) w314
  rcases (⟨runN hkdf384Prog o 4 s4, rfl⟩ : ∃ x, runN hkdf384Prog o 4 s4 = x) with ⟨s5, hs5⟩
  rw [hs5] at h5
  rcases h5 with ⟨pc5, hh5, hf5, cs5, ls5, dm5, gp5, ic5, w05, w15, w25, w35, wr5⟩
  have hw19_5 : s5.wregs 19 = carry64MaskVal := by
    rw [wr5 19 (by decide) (by decide) (by decide),
        wr4 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hw19_3]
  have hx23_5 : s5.gprs 23 = 0x2F#32 := by rw [gp5, gp4 23 (by decide), hx23_3]
  have h6 := sec_add64_spec o s5 661 s4.callStack pc5 hh5 hf5 cs5 (by decide)
    (loopEndOutside_mono (ls5 ▸ ls4 ▸ ls3 ▸ ls2 ▸ ls1 ▸ hls) (by decide) (by decide)) hw19_5 hx23_5
  rcases (⟨runN hkdf384Prog o 85 s5, rfl⟩ : ∃ x, runN hkdf384Prog o 85 s5 = x) with ⟨s6, hs6⟩
  rw [hs6] at h6
  rcases h6 with ⟨pc6, hh6, hf6, cs6, ls6, dm6, ic6, sum6, w316, gp6, wr6⟩
  have hcs6 : s6.callStack = retPc :: cs := by rw [cs6, cs4, cs2, cs1, hcs]
  have hls6 : LoopEndOutside s6.loopStack 491 661 := ls6 ▸ ls5 ▸ ls4 ▸ ls3 ▸ ls2 ▸ ls1 ▸ hls
  have htot : runN hkdf384Prog o 219 s = runN hkdf384Prog o 1 s6 := by
    rw [show (219 : Nat) = 17 + (17 + (10 + (85 + (4 + (85 + 1))))) by decide,
        runN_add, hs1, runN_add, hs2, runN_add, hs3, runN_add, hs4, runN_add, hs5, runN_add, hs6]
  rw [htot, runN_succ, step_ret hh6 hf6 (by rw [pc6]; exact hkdf384Prog_661) hcs6 hret
      (loopEndNe_of_outside hls6 (by rw [pc6]; decide) (by rw [pc6]; decide))]
  rw [runN_zero]; dsimp only
  refine ⟨rfl, rfl, rfl, rfl,
    ls6.trans (ls5.trans (ls4.trans (ls3.trans (ls2.trans ls1)))),
    dm6.trans (dm5.trans (dm4.trans (dm3.trans (dm2.trans dm1)))),
    by omega, ?_, w316, ?_, ?_⟩
  · have hw21_2 : s2.wregs 21 = s.wregs 21 := by
      rw [wr2 21 (by decide) (by decide) (by decide) (by decide) (by decide),
          wr1 21 (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hw23_2 : s2.wregs 23 = s.wregs 23 := by
      rw [wr2 23 (by decide) (by decide) (by decide) (by decide) (by decide),
          wr1 23 (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hw12_2 : s2.wregs 12 = s.wregs 12 := by
      rw [wr2 12 (by decide) (by decide) (by decide) (by decide) (by decide),
          wr1 12 (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hw14_2 : s2.wregs 14 = s.wregs 14 := by
      rw [wr2 14 (by decide) (by decide) (by decide) (by decide) (by decide),
          wr1 14 (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hw15_1 : s1.wregs 15 = s.wregs 15 :=
      wr1 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hw12_1 : s1.wregs 12 = s.wregs 12 :=
      wr1 12 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hw27_2 : s2.wregs 27 = (sha512SmallSigma1 (getLane64 (s.wregs 24) 2)).zeroExtend 256 := by
      rw [wr2 27 (by decide) (by decide) (by decide) (by decide) (by decide), w271]
    have hw28_2 : s2.wregs 28 = (sha512SmallSigma0 (getLane64 (s.wregs 21) 1)).zeroExtend 256 := by
      rw [wr2 28 (by decide) (by decide) (by decide) (by decide) (by decide), w281]
    have hpx := sha384_expand_pack_xor (s.wregs 21) (s.wregs 12) (s.wregs 23) (s.wregs 14) (s.wregs 24) (s.wregs 15)
    have hp1 : s4.wregs 0 ^^^ s4.wregs 1 =
        vecAdd64 ((lane64Mask &&& (s.wregs 21 ^^^ s.wregs 12)) ||| ((sha512SmallSigma0 (getLane64 (s.wregs 21 ^^^ s.wregs 12) 1)).zeroExtend 256 <<< 64))
                 ((sha512SmallSigma1 (getLane64 (s.wregs 24 ^^^ s.wregs 15) 2)).zeroExtend 256 ||| ((lane64Mask &&& ((s.wregs 23 ^^^ s.wregs 14) >>> 64)) <<< 64)) := by
      rw [sum4, w03, w13, w23, w33, hw21_2, hw23_2, hw12_2, hw14_2, hw27_2, hw28_2,
          w292, w302, hw15_1, hw12_1, hpx.1, hpx.2]
    have hp2 : s6.wregs 0 ^^^ s6.wregs 1 =
        vecAdd64 (s4.wregs 0 ^^^ s4.wregs 1) (bnRshiOp 0#256 (s4.wregs 0 ^^^ s4.wregs 1) 64) := by
      rw [sum6, w05, w15, w25, w35, bnRshi_zero_xor_64]
    rw [hp2, hp1]
    apply getLane64_0_of_and_lane64Mask
    exact sha384_expand_w_alg (s.wregs 21 ^^^ s.wregs 12) (s.wregs 23 ^^^ s.wregs 14) (s.wregs 24 ^^^ s.wregs 15)
  · intro r hr; rw [gp6 r hr, gp5, gp4 r hr, gp3, gp2, gp1]
  · intro r h0 h1' h2' h3' h4' h5' h6' h7' h10' h11' h27' h28' h29' h30' h31'
    rw [wr6 r h0 h1' h2' h3' h4' h5' h6' h7' h10' h11' h31',
        wr5 r h2' h3' h31',
        wr4 r h0 h1' h2' h3' h4' h5' h6' h7' h10' h11' h31',
        wr3 r h0 h1' h2' h3' h31',
        wr2 r h4' h5' h6' h29' h30',
        wr1 r h4' h5' h6' h27' h28']

end OtbnHkdf384.Sha384Subroutines
