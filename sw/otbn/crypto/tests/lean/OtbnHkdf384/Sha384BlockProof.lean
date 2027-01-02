-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  Machine-checked Hoare specifications of `sha384_process_block_masked` (49,088 insns)
  and `sha384_masked` (`27 + numBlocks * 49271` insns) in `hkdf384Prog`, proving:
    1. Exact functional equivalence to `sha384Compress` and `sha384DmemBlocks`
    2. Both FI checks pass cleanly:
         - Redundant checksum `w8 == w9` after all 80 rounds
         - Exact instruction counter `INSN_CNT == c0 + 24 + numBlocks * 49271`
    3. Complete DMEM frame preservation outside `state_s0`/`state_s1` (`words 720..751`).
-/
import OtbnHkdf.OtbnISA
import OtbnHkdf.Lemmas
import OtbnHkdf.SymExec
import OtbnHkdf.SymExecExtra
import OtbnHkdf384.Spec
import OtbnHkdf384.Program
import OtbnHkdf384.Lemmas
import OtbnHkdf384.Sha384Subroutines
import OtbnHkdf384.Sha384RoundProof

namespace OtbnHkdf384.Sha384BlockProof
open OtbnHkdf.ISA
open OtbnHkdf.Lemmas
open OtbnHkdf.SymExec
open OtbnHkdf.SymExec.StepRules
open OtbnHkdf384.Spec
open OtbnHkdf384.Program
open OtbnHkdf384.Lemmas
open OtbnHkdf384.Sha384Subroutines
open OtbnHkdf384.Sha384RoundProof

/-- Unmasked 16-word (1024-bit) SHA-384 block `idx` stored in DMEM at `(s0Base, s1Base)`. -/
def dmemBlock384 (dm : Dmem) (s0Base s1Base idx : Nat) : Fin 16 → Word64 :=
  fun i =>
    let q := i.val / 4
    let l := i.val % 4
    bswap64 (getLane64 (dmemReadWdr dm (s0Base + 32 * idx + 8 * q) ^^^
                        dmemReadWdr dm (s1Base + 32 * idx + 8 * q)) l)

/-- Sequential SHA-384 compression of `n` blocks starting from `(s0Base, s1Base)` in DMEM. -/
def sha384DmemBlocks (dm : Dmem) (s0Base s1Base : Nat) (st : Sha384State) (n : Nat) : Sha384State :=
  (List.range n).foldl (fun acc idx => sha384Compress acc (dmemBlock384 dm s0Base s1Base idx)) st

-- ============================================================================
-- Local loop-end step rules for `bn.mov` + small helpers
-- ============================================================================

private theorem step_bnMov_loopEnd_gt1 {p : Program} {o : Oracles} {s : State} {wd ws}
    {f : LoopFrame} {rest : List LoopFrame}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnMov wd ws))
    (hls : s.loopStack = f :: rest) (hend : s.pc = f.endPc) (hgt : f.itersLeft > 1) :
    step p o s = { s with
      pc := f.startPc
      loopStack := { f with itersLeft := f.itersLeft - 1 } :: rest
      wregs := setW s.wregs wd (s.wregs ws)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  unfold step; rw [hh, hf, hp]; simp [hls, finishPc, hend, hgt, insnCycles, advanceMai]

private theorem step_bnMov_loopEnd_eq1 {p : Program} {o : Oracles} {s : State} {wd ws}
    {f : LoopFrame} {rest : List LoopFrame}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnMov wd ws))
    (hls : s.loopStack = f :: rest) (hend : s.pc = f.endPc) (heq : f.itersLeft = 1) :
    step p o s = { s with
      pc := s.pc + 1
      loopStack := rest
      wregs := setW s.wregs wd (s.wregs ws)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  unfold step; rw [hh, hf, hp]; simp [hls, finishPc, hend, heq, insnCycles, advanceMai]

private theorem bv32_add_32 (w : Nat) (_hw : w + 8 ≤ 1024) :
    BitVec.ofNat 32 (w * 4) + 32#32 = BitVec.ofNat 32 ((w + 8) * 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem addrOffset_zero_div4 (w : Nat) (hw : w < 1024) :
    addrOffset (BitVec.ofNat 32 (w * 4)) 0 / 4 = w := by
  simp [addrOffset, BitVec.toNat_ofNat]
  omega

private theorem sha384ScheduleWord_rec (blk : Fin 16 → Word64) (j : Nat) (h16 : 16 ≤ j) (_ : j < 80) :
    sha384ScheduleWord blk j =
      sha512SmallSigma1 (sha384ScheduleWord blk (j - 2)) +
      sha384ScheduleWord blk (j - 7) +
      sha512SmallSigma0 (sha384ScheduleWord blk (j - 15)) +
      sha384ScheduleWord blk (j - 16) := by
  conv => lhs; unfold sha384ScheduleWord
  simp [show ¬ j < 16 by omega]

private def sha384RoundsUpTo (blk : Fin 16 → Word64) (st : Sha384State) (n : Nat) : Sha384State :=
  (List.range n).foldl (fun s t => sha384Round s (sha512K.getD t 0#64) (sha384ScheduleWord blk t)) st

private theorem sha384RoundsUpTo_succ (blk : Fin 16 → Word64) (st : Sha384State) (n : Nat) :
    sha384RoundsUpTo blk st (n + 1) =
      sha384Round (sha384RoundsUpTo blk st n) (sha512K.getD n 0#64) (sha384ScheduleWord blk n) := by
  unfold sha384RoundsUpTo
  rw [List.range_succ, List.foldl_append]; rfl

private theorem sha384DmemBlocks_succ (dm : Dmem) (s0 s1 : Nat) (st : Sha384State) (n : Nat) :
    sha384DmemBlocks dm s0 s1 st (n + 1) =
      sha384Compress (sha384DmemBlocks dm s0 s1 st n) (dmemBlock384 dm s0 s1 n) := by
  unfold sha384DmemBlocks
  rw [List.range_succ, List.foldl_append]; rfl

private def outerIterInsns384 (m : Nat) : Nat :=
  if m < 16 then 2619 else 1735

private def outerTotalInsns384 (k : Nat) : Nat :=
  if k ≤ 16 then k * 2619 else 16 * 2619 + (k - 16) * 1735

-- ============================================================================
-- 1. One outer iteration of `sha384_process_block_masked` (`pc 681..795`, 4 rounds)
-- ============================================================================

private theorem sha384_outer_iter_spec (o : Oracles) (s : State)
    (blk : Fin 16 → Word64) (st0 : Sha384State) (m : Nat) (lsRest : List LoopFrame)
    (hm : m < 20)
    (hpc : s.pc = 681) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : s.loopStack = { startPc := 681, endPc := 795, itersLeft := 20 - m } :: lsRest)
    (hdata : DataIntact384 s.dmem)
    (hw19 : s.wregs 19 = carry64MaskVal)
    (hw20 : s.wregs 20 = lane64Mask)
    (hx18 : s.gprs 18 = BitVec.ofNat 32 ((word_sha512_K + 8 * m) * 4))
    (hx22 : s.gprs 22 = 18#32)
    (hx23 : s.gprs 23 = 0x2F#32)
    (hx28 : s.gprs 28 = BitVec.ofNat 32 (64 - 4 * m))
    (hchk : s.wregs 8 = s.wregs 9)
    (hefgh : s.wregs 25 ^^^ s.wregs 16 = packSha384Efgh (sha384RoundsUpTo blk st0 (4 * m)))
    (habcd : s.wregs 26 ^^^ s.wregs 17 = packSha384Abcd (sha384RoundsUpTo blk st0 (4 * m)))
    (hwin : WindowMatches384 (sha384ScheduleWord blk) (4 * m) s) :
    let s' := runN hkdf384Prog o (outerIterInsns384 m) s
    s'.pc = (if m < 19 then 681 else 796) ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    s'.loopStack = (if m < 19 then { startPc := 681, endPc := 795, itersLeft := 20 - (m + 1) } :: lsRest else lsRest) ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + outerIterInsns384 m ∧
    s'.wregs 8 = s'.wregs 9 ∧
    s'.wregs 19 = carry64MaskVal ∧
    s'.wregs 20 = lane64Mask ∧
    s'.wregs 31 = 0#256 ∧
    s'.wregs 25 ^^^ s'.wregs 16 = packSha384Efgh (sha384RoundsUpTo blk st0 (4 * (m + 1))) ∧
    s'.wregs 26 ^^^ s'.wregs 17 = packSha384Abcd (sha384RoundsUpTo blk st0 (4 * (m + 1))) ∧
    WindowMatches384 (sha384ScheduleWord blk) (4 * (m + 1)) s' ∧
    s'.gprs 18 = BitVec.ofNat 32 ((word_sha512_K + 8 * (m + 1)) * 4) ∧
    s'.gprs 22 = 18#32 ∧
    s'.gprs 23 = 0x2F#32 ∧
    s'.gprs 28 = BitVec.ofNat 32 (64 - 4 * (m + 1)) ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 18 → r ≠ 20 → r ≠ 28 → s'.gprs r = s.gprs r) := by
  have hout : LoopEndNe s.loopStack 681 ∧ LoopEndNe s.loopStack 682 := by
    rw [hls]; dsimp only [LoopEndNe]; exact ⟨by omega, by omega⟩
  have hsteps : outerIterInsns384 m =
      2 + roundInsns384 (4 * m) + roundInsns384 (4 * m + 1) +
      roundInsns384 (4 * m + 2) + roundInsns384 (4 * m + 3) + 1 := by
    unfold outerIterInsns384 roundInsns384
    by_cases h16 : m < 16
    · simp [h16, show 4 * m < 64 by omega, show 4 * m + 1 < 64 by omega,
            show 4 * m + 2 < 64 by omega, show 4 * m + 3 < 64 by omega]
    · simp [h16, show ¬ 4 * m < 64 by omega, show ¬ 4 * m + 1 < 64 by omega,
            show ¬ 4 * m + 2 < 64 by omega, show ¬ 4 * m + 3 < 64 by omega]
  dsimp only
  rw [hsteps,
      runN_add (a := 2 + roundInsns384 (4 * m) + roundInsns384 (4 * m + 1) + roundInsns384 (4 * m + 2) + roundInsns384 (4 * m + 3)),
      runN_add (a := 2 + roundInsns384 (4 * m) + roundInsns384 (4 * m + 1) + roundInsns384 (4 * m + 2)),
      runN_add (a := 2 + roundInsns384 (4 * m) + roundInsns384 (4 * m + 1)),
      runN_add (a := 2 + roundInsns384 (4 * m)),
      runN_add (a := 2)]
  -- 2-step setup: bn.lid x22, 0(x18++) ; loopi 4, 112
  have hsetup :
      let s0 := runN hkdf384Prog o 2 s
      s0.pc = 683 ∧ s0.halted = false ∧ s0.faulted = false ∧
      s0.callStack = s.callStack ∧
      s0.loopStack = { startPc := 683, endPc := 794, itersLeft := 4 } :: { startPc := 681, endPc := 795, itersLeft := 20 - m } :: lsRest ∧
      s0.dmem = s.dmem ∧ s0.insnCnt = s.insnCnt + 2 ∧
      s0.wregs 18 = packLanes64 (sha512K.getD (4 * m) 0#64) (sha512K.getD (4 * m + 1) 0#64)
                                (sha512K.getD (4 * m + 2) 0#64) (sha512K.getD (4 * m + 3) 0#64) ∧
      (∀ r : RegIdx, r ≠ 18 → s0.wregs r = s.wregs r) ∧
      s0.gprs 18 = BitVec.ofNat 32 ((word_sha512_K + 8 * (m + 1)) * 4) ∧
      (∀ r : RegIdx, r ≠ 18 → s0.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_bnLid_incS hhalt hfault (by rw [hpc]; exact hkdf384Prog_681) (by decide) (by decide) (by decide) (by decide) (by rw [hpc]; exact hout.1)]
    dsimp only [advanceMai]; rw [hpc, hx22, hx18]
    have hwd : (⟨(18#32 : Word32).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 18 := by decide
    have haddr : addrOffset (BitVec.ofNat 32 ((word_sha512_K + 8 * m) * 4)) 0 / 4 = word_sha512_K + 8 * m :=
      addrOffset_zero_div4 _ (by unfold word_sha512_K; omega)
    rw [hwd, haddr, dataIntact384_sha512_K hdata m hm,
        bv32_add_32 (word_sha512_K + 8 * m) (by unfold word_sha512_K; omega),
        show word_sha512_K + 8 * m + 8 = word_sha512_K + 8 * (m + 1) by omega]
    simp only [Nat.reduceAdd]
    rw [runN_succ, step_loopi (hp := hkdf384Prog_682)]
    rotate_left
    · rfl
    · rfl
    · decide
    · dsimp only; exact hout.2
    · decide
    rw [runN_zero]; dsimp only [advanceMai]; rw [hls]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, by simp [setW], fun r hr => by simp [setW, hr],
            by simp [setX], fun r hr => by simp [setX, hr]⟩
  dsimp only at hsetup
  generalize hs0_eq : runN hkdf384Prog o 2 s = s0 at hsetup ⊢
  rcases hsetup with ⟨pc0, hh0, hf0, cs0, ls0, dm0, ic0, w180, wr0, x180, gp0⟩
  have hwin0 : WindowMatches384 (sha384ScheduleWord blk) (4 * m) s0 := by
    intro k hk htk; have := hwin k hk htk
    unfold winLane384 at this ⊢
    rw [wr0 21 (by decide), wr0 12 (by decide), wr0 22 (by decide), wr0 13 (by decide),
        wr0 23 (by decide), wr0 14 (by decide), wr0 24 (by decide), wr0 15 (by decide)]
    exact this
  -- Round 0 (4 * m)
  have hr0 := sha384_round_spec o s0 (sha384ScheduleWord blk) (sha384RoundsUpTo blk st0 (4 * m)) (4 * m) 4
    ({ startPc := 681, endPc := 795, itersLeft := 20 - m } :: lsRest) (by omega)
    (sha384ScheduleWord_rec blk) pc0 hh0 hf0 ls0 (by omega)
    (by rw [wr0 19 (by decide), hw19]) (by rw [wr0 20 (by decide), hw20])
    (by rw [gp0 23 (by decide), hx23]) (by rw [gp0 28 (by decide), hx28])
    (by rw [wr0 8 (by decide), wr0 9 (by decide), hchk])
    (by rw [wr0 25 (by decide), wr0 16 (by decide), hefgh])
    (by rw [wr0 26 (by decide), wr0 17 (by decide), habcd]) hwin0
  dsimp only at hr0
  generalize hs1_eq : runN hkdf384Prog o (roundInsns384 (4 * m)) s0 = s1 at hr0 ⊢
  rcases hr0 with ⟨pc1, hh1, hf1, cs1, ls1, dm1, ic1, chk1, w191, w201, w311, w181, efgh1, abcd1, win1, x281, gp1⟩
  have hk0 : getLane64 (s0.wregs 18) 0 = sha512K.getD (4 * m) 0#64 := by rw [w180, getLane64_packLanes64_0]
  rw [hk0, ← sha384RoundsUpTo_succ] at efgh1 abcd1
  -- Round 1 (4 * m + 1)
  have hr1 := sha384_round_spec o s1 (sha384ScheduleWord blk) (sha384RoundsUpTo blk st0 (4 * m + 1)) (4 * m + 1) 3
    ({ startPc := 681, endPc := 795, itersLeft := 20 - m } :: lsRest) (by omega)
    (sha384ScheduleWord_rec blk) pc1 hh1 hf1 ls1 (by omega)
    w191 w201 (by rw [gp1 23 (by decide) (by decide) (by decide), gp0 23 (by decide), hx23]) x281
    chk1 efgh1 abcd1 win1
  dsimp only at hr1
  generalize hs2_eq : runN hkdf384Prog o (roundInsns384 (4 * m + 1)) s1 = s2 at hr1 ⊢
  rcases hr1 with ⟨pc2, hh2, hf2, cs2, ls2, dm2, ic2, chk2, w192, w202, w312, w182, efgh2, abcd2, win2, x282, gp2⟩
  have hk1 : getLane64 (s1.wregs 18) 0 = sha512K.getD (4 * m + 1) 0#64 := by
    rw [w181, w180]; unfold bnRshiOp getLane64 packLanes64; bv_decide
  rw [hk1, ← sha384RoundsUpTo_succ] at efgh2 abcd2
  -- Round 2 (4 * m + 2)
  have hr2 := sha384_round_spec o s2 (sha384ScheduleWord blk) (sha384RoundsUpTo blk st0 (4 * m + 2)) (4 * m + 2) 2
    ({ startPc := 681, endPc := 795, itersLeft := 20 - m } :: lsRest) (by omega)
    (sha384ScheduleWord_rec blk) pc2 hh2 hf2 ls2 (by omega)
    w192 w202 (by rw [gp2 23 (by decide) (by decide) (by decide), gp1 23 (by decide) (by decide) (by decide), gp0 23 (by decide), hx23]) x282
    chk2 efgh2 abcd2 win2
  dsimp only at hr2
  generalize hs3_eq : runN hkdf384Prog o (roundInsns384 (4 * m + 2)) s2 = s3 at hr2 ⊢
  rcases hr2 with ⟨pc3, hh3, hf3, cs3, ls3, dm3, ic3, chk3, w193, w203, w313, w183, efgh3, abcd3, win3, x283, gp3⟩
  have hk2 : getLane64 (s2.wregs 18) 0 = sha512K.getD (4 * m + 2) 0#64 := by
    rw [w182, w181, w180]; unfold bnRshiOp getLane64 packLanes64; bv_decide
  rw [hk2, ← sha384RoundsUpTo_succ] at efgh3 abcd3
  -- Round 3 (4 * m + 3)
  have hr3 := sha384_round_spec o s3 (sha384ScheduleWord blk) (sha384RoundsUpTo blk st0 (4 * m + 3)) (4 * m + 3) 1
    ({ startPc := 681, endPc := 795, itersLeft := 20 - m } :: lsRest) (by omega)
    (sha384ScheduleWord_rec blk) pc3 hh3 hf3 ls3 (by omega)
    w193 w203 (by rw [gp3 23 (by decide) (by decide) (by decide), gp2 23 (by decide) (by decide) (by decide), gp1 23 (by decide) (by decide) (by decide), gp0 23 (by decide), hx23]) x283
    chk3 efgh3 abcd3 win3
  dsimp only at hr3
  generalize hs4_eq : runN hkdf384Prog o (roundInsns384 (4 * m + 3)) s3 = s4 at hr3 ⊢
  rcases hr3 with ⟨pc4, hh4, hf4, cs4, ls4, dm4, ic4, chk4, w194, w204, w314, w184, efgh4, abcd4, win4, x284, gp4⟩
  have hk3 : getLane64 (s3.wregs 18) 0 = sha512K.getD (4 * m + 3) 0#64 := by
    rw [w183, w182, w181, w180]; unfold bnRshiOp getLane64 packLanes64; bv_decide
  rw [hk3, ← sha384RoundsUpTo_succ] at efgh4 abcd4
  -- Final nop at pc 795 (outer loop end!)
  have hm4 : 4 * m + 3 + 1 = 4 * (m + 1) := by omega
  by_cases h19 : m < 19
  · have hgt : 20 - m > 1 := by omega
    rw [runN_succ, step_nop_loopEnd_gt1 hh4 hf4 (by rw [pc4]; exact hkdf384Prog_795) ls4 pc4 hgt]
    rw [runN_zero]; dsimp only
    rw [show (if m < 19 then 681 else 796) = 681 by simp [h19],
        show (if m < 19 then { startPc := 681, endPc := 795, itersLeft := 20 - (m + 1) } :: lsRest else lsRest) =
             { startPc := 681, endPc := 795, itersLeft := 20 - (m + 1) } :: lsRest by simp [h19],
        show 20 - m - 1 = 20 - (m + 1) by omega]
    refine ⟨rfl, rfl, rfl,
      cs4.trans (cs3.trans (cs2.trans (cs1.trans cs0))), rfl,
      dm4.trans (dm3.trans (dm2.trans (dm1.trans dm0))),
      by omega, chk4, w194, w204, w314,
      by rw [← hm4]; exact efgh4, by rw [← hm4]; exact abcd4,
      by rw [← hm4]; exact win4,
      by rw [gp4 18 (by decide) (by decide) (by decide), gp3 18 (by decide) (by decide) (by decide), gp2 18 (by decide) (by decide) (by decide), gp1 18 (by decide) (by decide) (by decide), x180],
      by rw [gp4 22 (by decide) (by decide) (by decide), gp3 22 (by decide) (by decide) (by decide), gp2 22 (by decide) (by decide) (by decide), gp1 22 (by decide) (by decide) (by decide), gp0 22 (by decide), hx22],
      by rw [gp4 23 (by decide) (by decide) (by decide), gp3 23 (by decide) (by decide) (by decide), gp2 23 (by decide) (by decide) (by decide), gp1 23 (by decide) (by decide) (by decide), gp0 23 (by decide), hx23],
      by rw [← hm4]; exact x284,
      fun r h7 h18 h20 h28 => by rw [gp4 r h7 h20 h28, gp3 r h7 h20 h28, gp2 r h7 h20 h28, gp1 r h7 h20 h28, gp0 r h18]⟩
  · have heq : 20 - m = 1 := by omega
    rw [runN_succ, step_nop_loopEnd_eq1 hh4 hf4 (by rw [pc4]; exact hkdf384Prog_795) ls4 pc4 heq]
    rw [runN_zero]; dsimp only
    rw [show (if m < 19 then 681 else 796) = 796 by simp [h19],
        show (if m < 19 then { startPc := 681, endPc := 795, itersLeft := 20 - (m + 1) } :: lsRest else lsRest) = lsRest by simp [h19],
        pc4]
    refine ⟨rfl, rfl, rfl,
      cs4.trans (cs3.trans (cs2.trans (cs1.trans cs0))), rfl,
      dm4.trans (dm3.trans (dm2.trans (dm1.trans dm0))),
      by omega, chk4, w194, w204, w314,
      by rw [← hm4]; exact efgh4, by rw [← hm4]; exact abcd4,
      by rw [← hm4]; exact win4,
      by rw [gp4 18 (by decide) (by decide) (by decide), gp3 18 (by decide) (by decide) (by decide), gp2 18 (by decide) (by decide) (by decide), gp1 18 (by decide) (by decide) (by decide), x180],
      by rw [gp4 22 (by decide) (by decide) (by decide), gp3 22 (by decide) (by decide) (by decide), gp2 22 (by decide) (by decide) (by decide), gp1 22 (by decide) (by decide) (by decide), gp0 22 (by decide), hx22],
      by rw [gp4 23 (by decide) (by decide) (by decide), gp3 23 (by decide) (by decide) (by decide), gp2 23 (by decide) (by decide) (by decide), gp1 23 (by decide) (by decide) (by decide), gp0 23 (by decide), hx23],
      by rw [← hm4]; exact x284,
      fun r h7 h18 h20 h28 => by rw [gp4 r h7 h20 h28, gp3 r h7 h20 h28, gp2 r h7 h20 h28, gp1 r h7 h20 h28, gp0 r h18]⟩

private theorem sha384_outer_loop_spec (o : Oracles) (s : State)
    (blk : Fin 16 → Word64) (st0 : Sha384State) (k : Nat) (lsRest : List LoopFrame)
    (hk : k ≤ 20)
    (hpc : s.pc = 681) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : s.loopStack = { startPc := 681, endPc := 795, itersLeft := 20 } :: lsRest)
    (hdata : DataIntact384 s.dmem)
    (hw19 : s.wregs 19 = carry64MaskVal) (hw20 : s.wregs 20 = lane64Mask)
    (hx18 : s.gprs 18 = BitVec.ofNat 32 (word_sha512_K * 4))
    (hx22 : s.gprs 22 = 18#32) (hx23 : s.gprs 23 = 0x2F#32) (hx28 : s.gprs 28 = 64#32)
    (hchk : s.wregs 8 = s.wregs 9)
    (hefgh : s.wregs 25 ^^^ s.wregs 16 = packSha384Efgh st0)
    (habcd : s.wregs 26 ^^^ s.wregs 17 = packSha384Abcd st0)
    (hwin : WindowMatches384 (sha384ScheduleWord blk) 0 s) :
    let s' := runN hkdf384Prog o (outerTotalInsns384 k) s
    s'.pc = (if k < 20 then 681 else 796) ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    s'.loopStack = (if k < 20 then { startPc := 681, endPc := 795, itersLeft := 20 - k } :: lsRest else lsRest) ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + outerTotalInsns384 k ∧
    s'.wregs 8 = s'.wregs 9 ∧
    s'.wregs 19 = carry64MaskVal ∧
    s'.wregs 20 = lane64Mask ∧
    s'.wregs 25 ^^^ s'.wregs 16 = packSha384Efgh (sha384RoundsUpTo blk st0 (4 * k)) ∧
    s'.wregs 26 ^^^ s'.wregs 17 = packSha384Abcd (sha384RoundsUpTo blk st0 (4 * k)) ∧
    WindowMatches384 (sha384ScheduleWord blk) (4 * k) s' ∧
    s'.gprs 18 = BitVec.ofNat 32 ((word_sha512_K + 8 * k) * 4) ∧
    s'.gprs 22 = 18#32 ∧ s'.gprs 23 = 0x2F#32 ∧
    s'.gprs 28 = BitVec.ofNat 32 (64 - 4 * k) ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 18 → r ≠ 20 → r ≠ 28 → s'.gprs r = s.gprs r) := by
  induction k with
  | zero =>
    dsimp only [sha384RoundsUpTo, List.range_zero, List.foldl_nil]
    rw [show outerTotalInsns384 0 = 0 by decide, runN_zero]
    exact ⟨hpc, hhalt, hfault, rfl, hls, rfl, by omega, hchk, hw19, hw20, hefgh, habcd, hwin,
           by simpa using hx18, hx22, hx23, by simpa using hx28, fun _ _ _ _ _ => rfl⟩
  | succ k ih =>
    have hk20 : k < 20 := by omega
    have hsplit : outerTotalInsns384 (k + 1) = outerTotalInsns384 k + outerIterInsns384 k := by
      unfold outerTotalInsns384 outerIterInsns384; split <;> split <;> split <;> omega
    dsimp only
    rw [hsplit, runN_add]
    have hprev := ih (by omega)
    dsimp only at hprev
    rw [show (if k < 20 then 681 else 796) = 681 by simp [hk20],
        show (if k < 20 then { startPc := 681, endPc := 795, itersLeft := 20 - k } :: lsRest else lsRest) =
             { startPc := 681, endPc := 795, itersLeft := 20 - k } :: lsRest by simp [hk20]] at hprev
    generalize hsA_eq : runN hkdf384Prog o (outerTotalInsns384 k) s = sA at hprev ⊢
    rcases hprev with ⟨pcA, hhA, hfA, csA, lsA, dmA, icA, chkA, w19A, w20A, efghA, abcdA, winA, x18A, x22A, x23A, x28A, gpA⟩
    have hstep := sha384_outer_iter_spec o sA blk st0 k lsRest hk20 pcA hhA hfA lsA
      (dmA ▸ hdata) w19A w20A x18A x22A x23A x28A chkA efghA abcdA winA
    dsimp only at hstep
    rcases hstep with ⟨pcB, hhB, hfB, csB, lsB, dmB, icB, chkB, w19B, w20B, _, efghB, abcdB, winB, x18B, x22B, x23B, x28B, gpB⟩
    have hiff : (k + 1 < 20) ↔ (k < 19) := by omega
    refine ⟨by simpa [hiff] using pcB, hhB, hfB, csB.trans csA, by simpa [hiff] using lsB, dmB.trans dmA,
      by omega, chkB, w19B, w20B, efghB, abcdB, winB, x18B, x22B, x23B, x28B,
      fun r h7 h18 h20 h28 => by rw [gpB r h7 h18 h20 h28, gpA r h7 h18 h20 h28]⟩

-- ============================================================================
-- 2. `sha384_process_block_masked` (pc 662..850, 49,088 instructions)
-- ============================================================================

private theorem process_block_prologue (o : Oracles) (s : State)
    (hpc : s.pc = pc_sha384_process_block_masked)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 475 850)
    (hw8 : s.wregs 8 = bswap32MaskVal) (hw9 : s.wregs 9 = swap32In64MaskVal)
    (hw20 : s.wregs 20 = lane64Mask) (hw31 : s.wregs 31 = 0#256) :
    let s' := runN hkdf384Prog o 19 s
    s'.pc = 681 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    s'.loopStack = { startPc := 681, endPc := 795, itersLeft := 20 } :: s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.insnCnt = s.insnCnt + 19 ∧
    s'.wregs 8 = s'.wregs 9 ∧
    s'.wregs 25 = dmemReadWdr s.dmem word_state_s0 ∧
    s'.wregs 26 = dmemReadWdr s.dmem (word_state_s0 + 8) ∧
    s'.wregs 16 = dmemReadWdr s.dmem word_state_s1 ∧
    s'.wregs 17 = dmemReadWdr s.dmem (word_state_s1 + 8) ∧
    s'.gprs 18 = BitVec.ofNat 32 (word_sha512_K * 4) ∧
    s'.gprs 22 = 18#32 ∧ s'.gprs 28 = 64#32 ∧
    (∀ r : RegIdx, r ≠ 3 → r ≠ 4 → r ≠ 18 → r ≠ 22 → r ≠ 28 → s'.gprs r = s.gprs r) ∧
    (∀ r : RegIdx, r ≠ 8 → r ≠ 9 → r ≠ 16 → r ≠ 17 → r ≠ 25 → r ≠ 26 → s'.wregs r = s.wregs r) := by
  have hpc' : s.pc = 662 := hpc
  dsimp only
  rw [runN_succ, step_lui hhalt hfault (by rw [hpc']; exact hkdf384Prog_662) (by decide) (by decide)
      (loopEndNe_of_outside hls (by rw [hpc']; decide) (by rw [hpc']; decide))]
  dsimp only [advanceMai]; rw [hpc']; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_663)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 3 _ (by decide), Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_664)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_665)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 4 _ (by decide), setX_ne _ _ _ _ (show (3 : RegIdx) ≠ 4 by decide), setX_self _ 3 _ (by decide),
             Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_666)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_667)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 4 _ (by decide), setX_ne _ _ _ _ (show (3 : RegIdx) ≠ 4 by decide), setX_self _ 3 _ (by decide),
             Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_668)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_669)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 3 _ (by decide), Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_670)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_671)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 4 _ (by decide), setX_ne _ _ _ _ (show (3 : RegIdx) ≠ 4 by decide), setX_self _ 3 _ (by decide),
             Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_672)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_673)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 4 _ (by decide), setX_ne _ _ _ _ (show (3 : RegIdx) ≠ 4 by decide), setX_self _ 3 _ (by decide),
             Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_674)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_675)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 18 _ (by decide), Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_676)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_677)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep step_bnRshi hkdf384Prog_678 hls
  sstep step_bnAnd hkdf384Prog_679 hls
  rw [runN_succ, step_loopi (hp := hkdf384Prog_680)]
  rotate_left; · rfl
  · rfl
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  · decide
  rw [runN_zero]; dsimp only [advanceMai]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [setW, hw31, hw8, hw20, hw9]; exact init_chk384_eq
  · simp [setW]; rw [show addrOffset 2880#32 0 / 4 = word_state_s0 by decide]
  · simp [setW]; rw [show addrOffset 2880#32 32 / 4 = word_state_s0 + 8 by decide]
  · simp [setW]; rw [show addrOffset 2944#32 0 / 4 = word_state_s1 by decide]
  · simp [setW]; rw [show addrOffset 2944#32 32 / 4 = word_state_s1 + 8 by decide]
  · simp [setX]; decide
  · simp [setX]
  · simp [setX]
  · intro r h3 h4 h18 h22 h28; simp [setX, h3, h4, h18, h22, h28]
  · intro r h8 h9 h16 h17 h25 h26; simp [setW, h8, h9, h16, h17, h25, h26]

private theorem fg0_z_true_and_2f_8 (c m l : Bool) :
    ((flagsToWord32 { c := c, m := m, l := l, z := true } &&& 0x2F#32) &&& 0x00000008#32 == 0#32) = false := by
  cases c <;> cases m <;> cases l <;> decide

private theorem process_block_epilogue_1 (o : Oracles) (s : State)
    (hpc : s.pc = 796) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 475 850)
    (hdata : DataIntact384 s.dmem)
    (hchk : s.wregs 8 = s.wregs 9)
    (hx23 : s.gprs 23 = 0x2F#32) :
    let s' := runN hkdf384Prog o 31 s
    s'.pc = pc_sec_add64 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = 827 :: s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.insnCnt = s.insnCnt + 31 ∧
    s'.wregs 8 = bswap32MaskVal ∧ s'.wregs 9 = swap32In64MaskVal ∧
    s'.wregs 0 = dmemReadWdr s.dmem word_state_s0 ∧
    s'.wregs 2 = s.wregs 25 ∧
    s'.wregs 1 = dmemReadWdr s.dmem word_state_s1 ∧
    s'.wregs 3 = s.wregs 16 ∧
    s'.wregs 28 = dmemReadWdr s.dmem (word_state_s0 + 8) ∧
    s'.wregs 29 = dmemReadWdr s.dmem (word_state_s1 + 8) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 16 → s'.gprs r = s.gprs r) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 8 → r ≠ 9 →
                   r ≠ 27 → r ≠ 28 → r ≠ 29 → r ≠ 30 → r ≠ 31 → s'.wregs r = s.wregs r) := by
  dsimp only
  -- FI check (pc 796..800): bn.cmp w8, w9 ; csrrs x2, FG0 ; and x2, x2, x23 ; andi x2, x2, 8 ; beq x2, x0, _fault_384
  rw [runN_succ, step_bnCmp hhalt hfault (by rw [hpc]; exact hkdf384Prog_796)
      (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [setFlags, shiftWord256, advanceMai]; rw [hpc, hchk]; simp only [BitVec.shiftLeft_zero, BitVec.sub_self, beq_self_eq_true, Nat.reduceAdd]
  rw [runN_succ, step_csrrs_fg0 (hp := hkdf384Prog_797)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_and (hp := hkdf384Prog_798)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 2 _ (by decide), setX_ne _ _ _ _ (show (23 : RegIdx) ≠ 2 by decide), hx23, Nat.reduceAdd]
  rw [runN_succ, step_andi_reg (hp := hkdf384Prog_799)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 2 _ (by decide), Nat.reduceAdd]
  rw [runN_succ, step_beq_zero (hp := hkdf384Prog_800)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 2 _ (by decide), fg0_z_true_and_2f_8, Bool.false_eq_true, ite_false, Nat.reduceAdd]
  -- Restore w8, w9 (pc 801..808)
  rw [runN_succ, step_lui (hp := hkdf384Prog_801)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_802)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 3 _ (by decide), Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_803)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_804)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 4 _ (by decide), setX_ne _ _ _ _ (show (3 : RegIdx) ≠ 4 by decide), setX_self _ 3 _ (by decide),
             Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_805)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_806)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 3 _ (by decide), Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_807)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_808)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 4 _ (by decide), setX_ne _ _ _ _ (show (3 : RegIdx) ≠ 4 by decide), setX_self _ 3 _ (by decide),
             Nat.reduceAdd]
  -- Reload saved state into w30, w28, w27, w29 (pc 809..820)
  rw [runN_succ, step_lui (hp := hkdf384Prog_809)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_810)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 16 _ (by decide), Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_811)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_812)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 2 _ (by decide), setX_ne _ _ _ _ (show (16 : RegIdx) ≠ 2 by decide), setX_self _ 16 _ (by decide),
             Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_813)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_814)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 2 _ (by decide), setX_ne _ _ _ _ (show (16 : RegIdx) ≠ 2 by decide), setX_self _ 16 _ (by decide),
             Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_815)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_816)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 16 _ (by decide), Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_817)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_818)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 2 _ (by decide), setX_ne _ _ _ _ (show (16 : RegIdx) ≠ 2 by decide), setX_self _ 16 _ (by decide),
             Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_819)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_820)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 2 _ (by decide), setX_ne _ _ _ _ (show (16 : RegIdx) ≠ 2 by decide), setX_self _ 16 _ (by decide),
             Nat.reduceAdd]
  -- Move efgh operands and call sec_add64 (pc 821..826)
  sstep step_bnMov hkdf384Prog_821 hls
  sstep step_bnMov hkdf384Prog_822 hls
  sstep step_bnXor hkdf384Prog_823 hls
  sstep step_bnMov hkdf384Prog_824 hls
  sstep step_bnMov hkdf384Prog_825 hls
  rw [runN_succ, step_jal_call (hp := hkdf384Prog_826)]
  rotate_left; · rfl
  · rfl
  · dsimp only; decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  rw [runN_zero]; dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [setW]; rw [show addrOffset 192#32 0 / 4 = word_bswap32_mask by decide]; exact dataIntact384_bswap32_mask hdata
  · simp [setW]; rw [show addrOffset 224#32 0 / 4 = word_swap32_in_64_mask by decide]; exact dataIntact384_swap32_in_64_mask hdata
  · simp [setW]; rw [show addrOffset 2880#32 0 / 4 = word_state_s0 by decide]
  · simp [setW]
  · simp [setW]; rw [show addrOffset 2944#32 0 / 4 = word_state_s1 by decide]
  · simp [setW]
  · simp [setW]; rw [show addrOffset 2880#32 32 / 4 = word_state_s0 + 8 by decide]
  · simp [setW]; rw [show addrOffset 2944#32 32 / 4 = word_state_s1 + 8 by decide]
  · intro r h2 h3 h4 h16; simp [setX, h2, h3, h4, h16]
  · intro r h0 h1 h2 h3 h8 h9 h27 h28 h29 h30 h31
    simp [setW, h0, h1, h2, h3, h8, h9, h27, h28, h29, h30, h31]

private theorem process_block_epilogue_2 (o : Oracles) (s : State)
    (hpc : s.pc = 827) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 475 850) :
    let s' := runN hkdf384Prog o 14 s
    s'.pc = pc_sec_add64 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = 841 :: s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = dmemWriteWdr (dmemWriteWdr s.dmem word_state_s0 (s.wregs 0)) word_state_s1 (s.wregs 1) ∧
    s'.insnCnt = s.insnCnt + 14 ∧
    s'.wregs 0 = s.wregs 28 ∧ s'.wregs 2 = s.wregs 26 ∧
    s'.wregs 1 = s.wregs 29 ∧ s'.wregs 3 = s.wregs 17 ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 16 → r ≠ 18 → s'.gprs r = s.gprs r) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 31 → s'.wregs r = s.wregs r) := by
  dsimp only
  rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdf384Prog_827) (by decide) (by decide)
      (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_828)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 16 _ (by decide), Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_829)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnSid_noinc (hp := hkdf384Prog_830)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 2 _ (by decide), setX_ne _ _ _ _ (show (16 : RegIdx) ≠ 2 by decide), setX_self _ 16 _ (by decide),
             Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_831)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_832)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 16 _ (by decide), Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_833)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnSid_noinc (hp := hkdf384Prog_834)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 18 _ (by decide), setX_ne _ _ _ _ (show (16 : RegIdx) ≠ 18 by decide), setX_self _ 16 _ (by decide),
             Nat.reduceAdd]
  sstep step_bnMov hkdf384Prog_835 hls
  sstep step_bnMov hkdf384Prog_836 hls
  sstep step_bnXor hkdf384Prog_837 hls
  sstep step_bnMov hkdf384Prog_838 hls
  sstep step_bnMov hkdf384Prog_839 hls
  rw [runN_succ, step_jal_call (hp := hkdf384Prog_840)]
  rotate_left; · rfl
  · rfl
  · dsimp only; decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  rw [runN_zero]; dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [setW]
  · simp [setW]
  · simp [setW]
  · simp [setW]
  · intro r h2 h16 h18; simp [setX, h2, h16, h18]
  · intro r h0 h1 h2 h3 h31; simp [setW, h0, h1, h2, h3, h31]

private theorem process_block_epilogue_3 (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = 841) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 475 850) :
    let s' := runN hkdf384Prog o 10 s
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = dmemWriteWdr (dmemWriteWdr s.dmem (word_state_s0 + 8) (s.wregs 0)) (word_state_s1 + 8) (s.wregs 1) ∧
    s'.wregs = s.wregs ∧ s'.insnCnt = s.insnCnt + 10 ∧
    s'.gprs 2 = 0#32 ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 16 → s'.gprs r = s.gprs r) := by
  dsimp only
  rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdf384Prog_841) (by decide) (by decide)
      (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_842)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 16 _ (by decide), Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_843)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnSid_noinc (hp := hkdf384Prog_844)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 2 _ (by decide), setX_ne _ _ _ _ (show (16 : RegIdx) ≠ 2 by decide), setX_self _ 16 _ (by decide),
             Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_845)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_846)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 16 _ (by decide), Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_847)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnSid_noinc (hp := hkdf384Prog_848)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 3 _ (by decide), setX_ne _ _ _ _ (show (16 : RegIdx) ≠ 3 by decide), setX_self _ 16 _ (by decide),
             Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_849)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_ret (hp := hkdf384Prog_850)]
  · rw [runN_zero]; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, by simp [setX], ?_⟩
    intro r h2 h3 h16; simp [setX, h2, h3, h16]
  · rfl
  · rfl
  · exact hcs
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)

theorem sha384_process_block_masked_spec (o : Oracles) (s : State)
    (blk : Fin 16 → Word64) (st0 : Sha384State) (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_sha384_process_block_masked)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 475 850)
    (hdata : DataIntact384 s.dmem)
    (hw8 : s.wregs 8 = bswap32MaskVal) (hw9 : s.wregs 9 = swap32In64MaskVal)
    (hw19 : s.wregs 19 = carry64MaskVal) (hw20 : s.wregs 20 = lane64Mask) (hw31 : s.wregs 31 = 0#256)
    (hx23 : s.gprs 23 = 0x2F#32)
    (hefgh0 : dmemReadWdr s.dmem word_state_s0 ^^^ dmemReadWdr s.dmem word_state_s1 = packSha384Efgh st0)
    (habcd0 : dmemReadWdr s.dmem (word_state_s0 + 8) ^^^ dmemReadWdr s.dmem (word_state_s1 + 8) = packSha384Abcd st0)
    (hwin : WindowMatches384 (sha384ScheduleWord blk) 0 s) :
    let s' := runN hkdf384Prog o 49088 s
    let st' := sha384Compress st0 blk
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.insnCnt = s.insnCnt + 49088 ∧
    dmemReadWdr s'.dmem word_state_s0 ^^^ dmemReadWdr s'.dmem word_state_s1 = packSha384Efgh st' ∧
    dmemReadWdr s'.dmem (word_state_s0 + 8) ^^^ dmemReadWdr s'.dmem (word_state_s1 + 8) = packSha384Abcd st' ∧
    (∀ w, w < 720 ∨ 752 ≤ w → s'.dmem w = s.dmem w) ∧
    s'.wregs 8 = bswap32MaskVal ∧ s'.wregs 9 = swap32In64MaskVal ∧
    s'.wregs 19 = carry64MaskVal ∧ s'.wregs 20 = lane64Mask ∧ s'.wregs 31 = 0#256 ∧
    s'.gprs 2 = 0#32 ∧ s'.gprs 23 = 0x2F#32 ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 7 → r ≠ 16 → r ≠ 18 → r ≠ 20 → r ≠ 22 → r ≠ 28 → s'.gprs r = s.gprs r) := by
  have hsteps : (49088 : Nat) = 19 + outerTotalInsns384 20 + 31 + 85 + 14 + 85 + 10 := by
    unfold outerTotalInsns384; simp
  dsimp only
  rw [hsteps,
      runN_add (a := 19 + outerTotalInsns384 20 + 31 + 85 + 14 + 85),
      runN_add (a := 19 + outerTotalInsns384 20 + 31 + 85 + 14),
      runN_add (a := 19 + outerTotalInsns384 20 + 31 + 85),
      runN_add (a := 19 + outerTotalInsns384 20 + 31),
      runN_add (a := 19 + outerTotalInsns384 20),
      runN_add (a := 19)]
  have hp := process_block_prologue o s hpc hhalt hfault hls hw8 hw9 hw20 hw31
  dsimp only at hp
  generalize hs1_eq : runN hkdf384Prog o 19 s = s1 at hp ⊢
  rcases hp with ⟨pc1, hh1, hf1, cs1, ls1, dm1, ic1, chk1, w251, w261, w161, w171, x181, x221, x281, gp1, wr1⟩
  have hwin1 : WindowMatches384 (sha384ScheduleWord blk) 0 s1 := by
    intro k hk htk; have := hwin k hk htk; unfold winLane384 at this ⊢
    rw [wr1 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        wr1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        wr1 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        wr1 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        wr1 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        wr1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        wr1 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        wr1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact this
  have hloop := sha384_outer_loop_spec o s1 blk st0 20 s.loopStack (by omega) pc1 hh1 hf1 ls1
    (dm1 ▸ hdata) (by rw [wr1 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw19])
    (by rw [wr1 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw20])
    x181 x221 (by rw [gp1 23 (by decide) (by decide) (by decide) (by decide) (by decide), hx23]) x281 chk1
    (by rw [w251, w161, hefgh0]) (by rw [w261, w171, habcd0]) hwin1
  dsimp only at hloop
  generalize hs2_eq : runN hkdf384Prog o (outerTotalInsns384 20) s1 = s2 at hloop ⊢
  rcases hloop with ⟨pc2, hh2, hf2, cs2, ls2, dm2, ic2, chk2, w192, w202, efgh2, abcd2, _, _, _, x232, _, gp2⟩
  have he1 := process_block_epilogue_1 o s2 pc2 hh2 hf2 (by rw [ls2]; exact hls) (dm2 ▸ dm1 ▸ hdata) chk2 x232
  dsimp only at he1
  generalize hs3_eq : runN hkdf384Prog o 31 s2 = s3 at he1 ⊢
  rcases he1 with ⟨pc3, hh3, hf3, cs3, ls3, dm3, ic3, w83, w93, w03, w23, w13, w33, w283, w293, gp3, wr3⟩
  have hw19_3 : s3.wregs 19 = carry64MaskVal := by
    rw [wr3 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w192]
  have hw20_3 : s3.wregs 20 = lane64Mask := by
    rw [wr3 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w202]
  have hx23_3 : s3.gprs 23 = 0x2F#32 := by rw [gp3 23 (by decide) (by decide) (by decide) (by decide), x232]
  have ha1 := sec_add64_spec o s3 827 s2.callStack pc3 hh3 hf3 cs3 (by decide)
    (loopEndOutside_mono (by rw [ls3, ls2]; exact hls) (by decide) (by decide)) hw19_3 hx23_3
  dsimp only at ha1
  generalize hs4_eq : runN hkdf384Prog o 85 s3 = s4 at ha1 ⊢
  rcases ha1 with ⟨pc4, hh4, hf4, cs4, ls4, dm4, ic4, sum4, w314, gp4, wr4⟩
  have he2 := process_block_epilogue_2 o s4 pc4 hh4 hf4 (by rw [ls4, ls3, ls2]; exact hls)
  dsimp only at he2
  generalize hs5_eq : runN hkdf384Prog o 14 s4 = s5 at he2 ⊢
  rcases he2 with ⟨pc5, hh5, hf5, cs5, ls5, dm5, ic5, w05, w25, w15, w35, gp5, wr5⟩
  have hw19_5 : s5.wregs 19 = carry64MaskVal := by
    rw [wr5 19 (by decide) (by decide) (by decide) (by decide) (by decide),
        wr4 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw19_3]
  have hx23_5 : s5.gprs 23 = 0x2F#32 := by rw [gp5 23 (by decide) (by decide) (by decide), gp4 23 (by decide), hx23_3]
  have ha2 := sec_add64_spec o s5 841 s4.callStack pc5 hh5 hf5 cs5 (by decide)
    (loopEndOutside_mono (by rw [ls5, ls4, ls3, ls2]; exact hls) (by decide) (by decide)) hw19_5 hx23_5
  dsimp only at ha2
  generalize hs6_eq : runN hkdf384Prog o 85 s5 = s6 at ha2 ⊢
  rcases ha2 with ⟨pc6, hh6, hf6, cs6, ls6, dm6, ic6, sum6, w316, gp6, wr6⟩
  have he3 := process_block_epilogue_3 o s6 retPc cs pc6 hh6 hf6
    (cs6.trans (cs4.trans (cs2.trans (cs1.trans hcs)))) hret (by rw [ls6, ls5, ls4, ls3, ls2]; exact hls)
  dsimp only at he3
  generalize hs7_eq : runN hkdf384Prog o 10 s6 = s7 at he3 ⊢
  rcases he3 with ⟨pc7, hh7, hf7, cs7, ls7, dm7, wr7, ic7, x27, gp7⟩
  have houter20 : outerTotalInsns384 20 = 48844 := by unfold outerTotalInsns384; decide
  have hvec := vecAdd64_packSha384 st0 (sha384RoundsUpTo blk st0 80)
  have hdm_s4 : s4.dmem = s.dmem := dm4.trans (dm3.trans (dm2.trans dm1))
  have hefgh_out : s4.wregs 0 ^^^ s4.wregs 1 = packSha384Efgh (sha384Compress st0 blk) := by
    rw [sum4, w03, w13, w23, w33, dm2, dm1, hefgh0, efgh2, hvec.1]; rfl
  have habcd_out : s6.wregs 0 ^^^ s6.wregs 1 = packSha384Abcd (sha384Compress st0 blk) := by
    have hw28_4 : s4.wregs 28 = dmemReadWdr s.dmem (word_state_s0 + 8) := by
      rw [wr4 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w283, dm2, dm1]
    have hw29_4 : s4.wregs 29 = dmemReadWdr s.dmem (word_state_s1 + 8) := by
      rw [wr4 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w293, dm2, dm1]
    have hw26_4 : s4.wregs 26 = s2.wregs 26 := by
      rw [wr4 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr3 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hw17_4 : s4.wregs 17 = s2.wregs 17 := by
      rw [wr4 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          wr3 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [sum6, w05, w15, w25, w35, hw28_4, hw29_4, hw26_4, hw17_4, habcd0, abcd2, hvec.2]; rfl
  have hdm_full : s7.dmem =
      dmemWriteWdr (dmemWriteWdr (dmemWriteWdr (dmemWriteWdr s.dmem word_state_s0 (s4.wregs 0))
        word_state_s1 (s4.wregs 1)) (word_state_s0 + 8) (s6.wregs 0)) (word_state_s1 + 8) (s6.wregs 1) := by
    rw [dm7, dm6, dm5, hdm_s4]
  refine ⟨pc7, hh7, hf7, cs7, ls7.trans (ls6.trans (ls5.trans (ls4.trans (ls3.trans ls2)))),
    by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, x27, ?_, ?_⟩
  · rw [hdm_full]
    rw [dmemReadWdr_writeWdr_disjoint _ (word_state_s1 + 8) word_state_s0 _ (Or.inl (by unfold word_state_s0 word_state_s1; omega)),
        dmemReadWdr_writeWdr_disjoint _ (word_state_s0 + 8) word_state_s0 _ (Or.inl (by unfold word_state_s0; omega)),
        dmemReadWdr_writeWdr_disjoint _ word_state_s1 word_state_s0 _ (Or.inl (by unfold word_state_s0 word_state_s1; omega)),
        dmemReadWdr_writeWdr,
        dmemReadWdr_writeWdr_disjoint _ (word_state_s1 + 8) word_state_s1 _ (Or.inl (by unfold word_state_s1; omega)),
        dmemReadWdr_writeWdr_disjoint _ (word_state_s0 + 8) word_state_s1 _ (Or.inr (by unfold word_state_s0 word_state_s1; omega)),
        dmemReadWdr_writeWdr]
    exact hefgh_out
  · rw [hdm_full]
    rw [dmemReadWdr_writeWdr_disjoint _ (word_state_s1 + 8) (word_state_s0 + 8) _ (Or.inl (by unfold word_state_s0 word_state_s1; omega)),
        dmemReadWdr_writeWdr, dmemReadWdr_writeWdr]
    exact habcd_out
  · intro w hw
    rw [hdm_full]
    unfold word_state_s0 word_state_s1
    rw [dmemWriteWdr_out_range _ 744 w _ (by omega),
        dmemWriteWdr_out_range _ 728 w _ (by omega),
        dmemWriteWdr_out_range _ 736 w _ (by omega),
        dmemWriteWdr_out_range _ 720 w _ (by omega)]
  · rw [wr7, wr6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        wr5 8 (by decide) (by decide) (by decide) (by decide) (by decide),
        wr4 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w83]
  · rw [wr7, wr6 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        wr5 9 (by decide) (by decide) (by decide) (by decide) (by decide),
        wr4 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w93]
  · rw [wr7, wr6 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw19_5]
  · rw [wr7, wr6 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        wr5 20 (by decide) (by decide) (by decide) (by decide) (by decide),
        wr4 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hw20_3]
  · rw [wr7, w316]
  · rw [gp7 23 (by decide) (by decide) (by decide), gp6 23 (by decide), hx23_5]
  · intro r h2 h3 h4 h7 h16 h18 h20 h22 h28
    rw [gp7 r h2 h3 h16, gp6 r h20, gp5 r h2 h16 h18, gp4 r h20, gp3 r h2 h3 h4 h16, gp2 r h7 h18 h20 h28, gp1 r h3 h4 h18 h22 h28]

-- ============================================================================
-- 3. `sha384_masked` (pc 428..473, `27 + numBlocks * 49271` instructions)
-- ============================================================================

private theorem load_bswap_4wdrs_s0 (o : Oracles) (s : State) (base : Nat)
    (hpc : s.pc = 448) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 448 455)
    (hbase : base + 32 ≤ 1024)
    (hx2 : s.gprs 2 = 0#32) (hx10 : s.gprs 10 = BitVec.ofNat 32 (base * 4))
    (hw8 : s.wregs 8 = bswap32MaskVal) (hw9 : s.wregs 9 = swap32In64MaskVal) :
    let s' := runN hkdf384Prog o 90 s
    s'.pc = 456 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.insnCnt = s.insnCnt + 90 ∧
    s'.gprs 10 = BitVec.ofNat 32 ((base + 32) * 4) ∧
    (∀ r : RegIdx, r ≠ 10 → s'.gprs r = s.gprs r) ∧
    s'.wregs 21 = bswap64Wdr (dmemReadWdr s.dmem base) ∧
    s'.wregs 22 = bswap64Wdr (dmemReadWdr s.dmem (base + 8)) ∧
    s'.wregs 23 = bswap64Wdr (dmemReadWdr s.dmem (base + 16)) ∧
    s'.wregs 24 = bswap64Wdr (dmemReadWdr s.dmem (base + 24)) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → s'.wregs r = s.wregs r) := by
  have iter : ∀ (s0 : State) (b it : Nat),
      s0.pc = 449 → s0.halted = false → s0.faulted = false →
      s0.loopStack = { startPc := 449, endPc := 454, itersLeft := it } :: s.loopStack →
      it ≥ 1 → b + 8 ≤ 1024 →
      s0.gprs 2 = 0#32 → s0.gprs 10 = BitVec.ofNat 32 (b * 4) →
      s0.wregs 8 = bswap32MaskVal → s0.wregs 9 = swap32In64MaskVal →
      let s1 := runN hkdf384Prog o 22 s0
      s1.pc = (if it > 1 then 449 else 455) ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = s0.callStack ∧
      s1.loopStack = (if it > 1 then { startPc := 449, endPc := 454, itersLeft := it - 1 } :: s.loopStack else s.loopStack) ∧
      s1.dmem = s0.dmem ∧ s1.insnCnt = s0.insnCnt + 22 ∧
      s1.gprs 10 = BitVec.ofNat 32 ((b + 8) * 4) ∧
      (∀ r : RegIdx, r ≠ 10 → s1.gprs r = s0.gprs r) ∧
      s1.wregs 21 = s0.wregs 22 ∧ s1.wregs 22 = s0.wregs 23 ∧
      s1.wregs 23 = s0.wregs 24 ∧ s1.wregs 24 = bswap64Wdr (dmemReadWdr s0.dmem b) ∧
      (∀ r : RegIdx, r ≠ 0 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 21 → r ≠ 22 → r ≠ 23 → r ≠ 24 → s1.wregs r = s0.wregs r) := by
    intro s0 b it h0 hh0 hf0 hls0 hit hb hx20 hx100 hw80 hw90
    have hout : LoopEndOutside s0.loopStack 449 453 := by rw [hls0]; dsimp only [LoopEndOutside]; exact Or.inr (by omega)
    have houtB : LoopEndOutside s0.loopStack 475 490 := by rw [hls0]; dsimp only [LoopEndOutside]; exact Or.inl (by omega)
    dsimp only
    rw [show (22 : Nat) = 2 + 16 + 4 by omega, runN_add (a := 2 + 16), runN_add (a := 2)]
    have hpre :
        let sA := runN hkdf384Prog o 2 s0
        sA.pc = pc_bswap64_w0 ∧ sA.halted = false ∧ sA.faulted = false ∧
        sA.callStack = 451 :: s0.callStack ∧ sA.loopStack = s0.loopStack ∧
        sA.dmem = s0.dmem ∧ sA.insnCnt = s0.insnCnt + 2 ∧
        sA.gprs 10 = BitVec.ofNat 32 ((b + 8) * 4) ∧ (∀ r : RegIdx, r ≠ 10 → sA.gprs r = s0.gprs r) ∧
        sA.wregs 0 = dmemReadWdr s0.dmem b ∧ (∀ r : RegIdx, r ≠ 0 → sA.wregs r = s0.wregs r) := by
      dsimp only
      rw [runN_succ, step_bnLid_incS hh0 hf0 (by rw [h0]; exact hkdf384Prog_449) (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hout (by rw [h0]; decide) (by rw [h0]; decide))]
      dsimp only [advanceMai]; rw [h0, hx20, hx100, addrOffset_zero_div4 b (by omega), bv32_add_32 b hb]
      simp only [show (⟨(0#32 : Word32).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 0 by decide, Nat.reduceAdd]
      rw [runN_succ, step_jal_call (hp := hkdf384Prog_450)]
      rotate_left; · rfl
      · rfl
      · dsimp only; decide
      · dsimp only; exact loopEndNe_of_outside hout (by decide) (by decide)
      rw [runN_zero]; dsimp only
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, by simp [setX], fun r hr => by simp [setX, hr],
             by simp [setW], fun r hr => by simp [setW, hr]⟩
    dsimp only at hpre
    generalize hsA_eq : runN hkdf384Prog o 2 s0 = sA at hpre ⊢
    rcases hpre with ⟨pcA, hhA, hfA, csA, lsA, dmA, icA, x10A, gpA, w0A, wrA⟩
    have hbs := bswap64_w0_spec o sA 451 s0.callStack pcA hhA hfA csA (by decide) (lsA ▸ houtB)
      (by rw [wrA 8 (by decide), hw80]) (by rw [wrA 9 (by decide), hw90])
    dsimp only at hbs
    generalize hsB_eq : runN hkdf384Prog o 16 sA = sB at hbs ⊢
    rcases hbs with ⟨pcB, hhB, hfB, csB, lsB, dmB, gpB, icB, w0B, wrB⟩
    have hlsB : sB.loopStack = { startPc := 449, endPc := 454, itersLeft := it } :: s.loopStack := lsB.trans (lsA.trans hls0)
    have houtB2 : LoopEndOutside sB.loopStack 449 453 := lsB ▸ lsA ▸ hout
    rw [runN_succ, step_bnMov hhB hfB (by rw [pcB]; exact hkdf384Prog_451)
        (loopEndNe_of_outside houtB2 (by rw [pcB]; decide) (by rw [pcB]; decide))]
    dsimp only [advanceMai]; rw [pcB]; simp only [Nat.reduceAdd]
    sstep step_bnMov hkdf384Prog_452 houtB2
    sstep step_bnMov hkdf384Prog_453 houtB2
    by_cases hgt : it > 1
    · rw [runN_succ, step_bnMov_loopEnd_gt1 (hp := hkdf384Prog_454) (f := { startPc := 449, endPc := 454, itersLeft := it }) (rest := s.loopStack)]
      rotate_left; · rfl
      · rfl
      · exact hlsB
      · rfl
      · exact hgt
      rw [runN_zero]; dsimp only; rw [show (if it > 1 then 449 else 455) = 449 by simp [hgt],
        show (if it > 1 then { startPc := 449, endPc := 454, itersLeft := it - 1 } :: s.loopStack else s.loopStack) =
             { startPc := 449, endPc := 454, itersLeft := it - 1 } :: s.loopStack by simp [hgt]]
      refine ⟨rfl, rfl, rfl, csB, rfl, dmB.trans dmA, by omega, by rw [gpB, x10A], fun r hr => by rw [gpB, gpA r hr],
        by simp [setW, wrB 22 (by decide) (by decide) (by decide) (by decide) (by decide), wrA 22 (by decide)],
        by simp [setW, wrB 23 (by decide) (by decide) (by decide) (by decide) (by decide), wrA 23 (by decide)],
        by simp [setW, wrB 24 (by decide) (by decide) (by decide) (by decide) (by decide), wrA 24 (by decide)],
        by simp [setW, w0B, w0A],
        fun r h0' h4 h5 h6 h7 h21 h22 h23 h24 => by simp [setW, h21, h22, h23, h24, wrB r h0' h4 h5 h6 h7, wrA r h0']⟩
    · have heq : it = 1 := by omega
      rw [runN_succ, step_bnMov_loopEnd_eq1 (hp := hkdf384Prog_454) (f := { startPc := 449, endPc := 454, itersLeft := it }) (rest := s.loopStack)]
      rotate_left; · rfl
      · rfl
      · exact hlsB
      · rfl
      · exact heq
      rw [runN_zero]; dsimp only; rw [show (if it > 1 then 449 else 455) = 455 by simp [hgt],
        show (if it > 1 then { startPc := 449, endPc := 454, itersLeft := it - 1 } :: s.loopStack else s.loopStack) = s.loopStack by simp [hgt]]
      refine ⟨rfl, rfl, rfl, csB, rfl, dmB.trans dmA, by omega, by rw [gpB, x10A], fun r hr => by rw [gpB, gpA r hr],
        by simp [setW, wrB 22 (by decide) (by decide) (by decide) (by decide) (by decide), wrA 22 (by decide)],
        by simp [setW, wrB 23 (by decide) (by decide) (by decide) (by decide) (by decide), wrA 23 (by decide)],
        by simp [setW, wrB 24 (by decide) (by decide) (by decide) (by decide) (by decide), wrA 24 (by decide)],
        by simp [setW, w0B, w0A],
        fun r h0' h4 h5 h6 h7 h21 h22 h23 h24 => by simp [setW, h21, h22, h23, h24, wrB r h0' h4 h5 h6 h7, wrA r h0']⟩
  dsimp only
  rw [show (90 : Nat) = 1 + 22 + 22 + 22 + 22 + 1 by omega,
      runN_add (a := 1 + 22 + 22 + 22 + 22), runN_add (a := 1 + 22 + 22 + 22),
      runN_add (a := 1 + 22 + 22), runN_add (a := 1 + 22), runN_add (a := 1)]
  have hstart :
      let s0 := runN hkdf384Prog o 1 s
      s0.pc = 449 ∧ s0.halted = false ∧ s0.faulted = false ∧ s0.callStack = s.callStack ∧
      s0.loopStack = { startPc := 449, endPc := 454, itersLeft := 4 } :: s.loopStack ∧
      s0.dmem = s.dmem ∧ s0.gprs = s.gprs ∧ s0.wregs = s.wregs ∧ s0.insnCnt = s.insnCnt + 1 := by
    dsimp only
    rw [runN_succ, step_loopi hhalt hfault (by rw [hpc]; exact hkdf384Prog_448) (by decide)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide)) (by decide)]
    rw [runN_zero]; dsimp only [advanceMai]; rw [hpc]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at hstart
  generalize hs0_eq : runN hkdf384Prog o 1 s = s0 at hstart ⊢
  rcases hstart with ⟨pc0, hh0, hf0, cs0, ls0, dm0, gp0, wr0, ic0⟩
  have h1 := iter s0 base 4 pc0 hh0 hf0 ls0 (by omega) (by omega) (gp0 ▸ hx2) (gp0 ▸ hx10) (wr0 ▸ hw8) (wr0 ▸ hw9)
  dsimp only at h1; generalize hs1_eq : runN hkdf384Prog o 22 s0 = s1 at h1 ⊢
  rcases h1 with ⟨pc1, hh1, hf1, cs1, ls1, dm1, ic1, x101, gp1, _, _, _, w241, wr1⟩
  have h2 := iter s1 (base + 8) 3 pc1 hh1 hf1 ls1 (by omega) (by omega) (by rw [gp1 2 (by decide), gp0, hx2]) x101
    (by rw [wr1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr0, hw8])
    (by rw [wr1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr0, hw9])
  dsimp only at h2; generalize hs2_eq : runN hkdf384Prog o 22 s1 = s2 at h2 ⊢
  rcases h2 with ⟨pc2, hh2, hf2, cs2, ls2, dm2, ic2, x102, gp2, _, _, w232, w242, wr2⟩
  have h3 := iter s2 (base + 16) 2 pc2 hh2 hf2 ls2 (by omega) (by omega) (by rw [gp2 2 (by decide), gp1 2 (by decide), gp0, hx2]) (by rw [show base + 8 + 8 = base + 16 by omega] at x102; exact x102)
    (by rw [wr2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr0, hw8])
    (by rw [wr2 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr0, hw9])
  dsimp only at h3; generalize hs3_eq : runN hkdf384Prog o 22 s2 = s3 at h3 ⊢
  rcases h3 with ⟨pc3, hh3, hf3, cs3, ls3, dm3, ic3, x103, gp3, _, w223, w233, w243, wr3⟩
  have h4 := iter s3 (base + 24) 1 pc3 hh3 hf3 ls3 (by omega) (by omega) (by rw [gp3 2 (by decide), gp2 2 (by decide), gp1 2 (by decide), gp0, hx2]) (by rw [show base + 16 + 8 = base + 24 by omega] at x103; exact x103)
    (by rw [wr3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr0, hw8])
    (by rw [wr3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr2 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr0, hw9])
  dsimp only at h4; generalize hs4_eq : runN hkdf384Prog o 22 s3 = s4 at h4 ⊢
  rcases h4 with ⟨pc4, hh4, hf4, cs4, ls4, dm4, ic4, x104, gp4, w214, w224, w234, w244, wr4⟩
  rw [runN_succ, step_bnWsrr_urnd hh4 hf4 (by rw [pc4]; exact hkdf384Prog_455)
      (loopEndNe_of_outside (by rw [ls4]; exact hls) (by rw [pc4]; decide) (by rw [pc4]; decide))]
  rw [runN_zero]; dsimp only [advanceMai]; rw [pc4]
  refine ⟨rfl, rfl, rfl, cs4.trans (cs3.trans (cs2.trans (cs1.trans cs0))), ls4,
    dm4.trans (dm3.trans (dm2.trans (dm1.trans dm0))), by omega,
    by rw [show base + 24 + 8 = base + 32 by omega] at x104; exact x104,
    fun r hr => by rw [gp4 r hr, gp3 r hr, gp2 r hr, gp1 r hr, gp0],
    by simp [setW, w214, w223, w232, w241, dm0],
    by simp [setW, w224, w233, w242, dm1, dm0],
    by simp [setW, w234, w243, dm2, dm1, dm0],
    by simp [setW, w244, dm3, dm2, dm1, dm0],
    fun r h0' h4' h5' h6' h7' h21 h22 h23 h24 => by
      simp [setW, h0', wr4 r h0' h4' h5' h6' h7' h21 h22 h23 h24,
            wr3 r h0' h4' h5' h6' h7' h21 h22 h23 h24,
            wr2 r h0' h4' h5' h6' h7' h21 h22 h23 h24,
            wr1 r h0' h4' h5' h6' h7' h21 h22 h23 h24, wr0]⟩

private theorem load_bswap_4wdrs_s1 (o : Oracles) (s : State) (base : Nat)
    (hpc : s.pc = 456) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 456 463)
    (hbase : base + 32 ≤ 1024)
    (hx2 : s.gprs 2 = 0#32) (hx11 : s.gprs 11 = BitVec.ofNat 32 (base * 4))
    (hw8 : s.wregs 8 = bswap32MaskVal) (hw9 : s.wregs 9 = swap32In64MaskVal) :
    let s' := runN hkdf384Prog o 90 s
    s'.pc = 464 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.insnCnt = s.insnCnt + 90 ∧
    s'.gprs 11 = BitVec.ofNat 32 ((base + 32) * 4) ∧
    (∀ r : RegIdx, r ≠ 11 → s'.gprs r = s.gprs r) ∧
    s'.wregs 12 = bswap64Wdr (dmemReadWdr s.dmem base) ∧
    s'.wregs 13 = bswap64Wdr (dmemReadWdr s.dmem (base + 8)) ∧
    s'.wregs 14 = bswap64Wdr (dmemReadWdr s.dmem (base + 16)) ∧
    s'.wregs 15 = bswap64Wdr (dmemReadWdr s.dmem (base + 24)) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → s'.wregs r = s.wregs r) := by
  have iter : ∀ (s0 : State) (b it : Nat),
      s0.pc = 457 → s0.halted = false → s0.faulted = false →
      s0.loopStack = { startPc := 457, endPc := 462, itersLeft := it } :: s.loopStack →
      it ≥ 1 → b + 8 ≤ 1024 →
      s0.gprs 2 = 0#32 → s0.gprs 11 = BitVec.ofNat 32 (b * 4) →
      s0.wregs 8 = bswap32MaskVal → s0.wregs 9 = swap32In64MaskVal →
      let s1 := runN hkdf384Prog o 22 s0
      s1.pc = (if it > 1 then 457 else 463) ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = s0.callStack ∧
      s1.loopStack = (if it > 1 then { startPc := 457, endPc := 462, itersLeft := it - 1 } :: s.loopStack else s.loopStack) ∧
      s1.dmem = s0.dmem ∧ s1.insnCnt = s0.insnCnt + 22 ∧
      s1.gprs 11 = BitVec.ofNat 32 ((b + 8) * 4) ∧
      (∀ r : RegIdx, r ≠ 11 → s1.gprs r = s0.gprs r) ∧
      s1.wregs 12 = s0.wregs 13 ∧ s1.wregs 13 = s0.wregs 14 ∧
      s1.wregs 14 = s0.wregs 15 ∧ s1.wregs 15 = bswap64Wdr (dmemReadWdr s0.dmem b) ∧
      (∀ r : RegIdx, r ≠ 0 → r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → s1.wregs r = s0.wregs r) := by
    intro s0 b it h0 hh0 hf0 hls0 hit hb hx20 hx110 hw80 hw90
    have hout : LoopEndOutside s0.loopStack 457 461 := by rw [hls0]; dsimp only [LoopEndOutside]; exact Or.inr (by omega)
    have houtB : LoopEndOutside s0.loopStack 475 490 := by rw [hls0]; dsimp only [LoopEndOutside]; exact Or.inl (by omega)
    dsimp only
    rw [show (22 : Nat) = 2 + 16 + 4 by omega, runN_add (a := 2 + 16), runN_add (a := 2)]
    have hpre :
        let sA := runN hkdf384Prog o 2 s0
        sA.pc = pc_bswap64_w0 ∧ sA.halted = false ∧ sA.faulted = false ∧
        sA.callStack = 459 :: s0.callStack ∧ sA.loopStack = s0.loopStack ∧
        sA.dmem = s0.dmem ∧ sA.insnCnt = s0.insnCnt + 2 ∧
        sA.gprs 11 = BitVec.ofNat 32 ((b + 8) * 4) ∧ (∀ r : RegIdx, r ≠ 11 → sA.gprs r = s0.gprs r) ∧
        sA.wregs 0 = dmemReadWdr s0.dmem b ∧ (∀ r : RegIdx, r ≠ 0 → sA.wregs r = s0.wregs r) := by
      dsimp only
      rw [runN_succ, step_bnLid_incS hh0 hf0 (by rw [h0]; exact hkdf384Prog_457) (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hout (by rw [h0]; decide) (by rw [h0]; decide))]
      dsimp only [advanceMai]; rw [h0, hx20, hx110, addrOffset_zero_div4 b (by omega), bv32_add_32 b hb]
      simp only [show (⟨(0#32 : Word32).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 0 by decide, Nat.reduceAdd]
      rw [runN_succ, step_jal_call (hp := hkdf384Prog_458)]
      rotate_left; · rfl
      · rfl
      · dsimp only; decide
      · dsimp only; exact loopEndNe_of_outside hout (by decide) (by decide)
      rw [runN_zero]; dsimp only
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by omega, by simp [setX], fun r hr => by simp [setX, hr],
             by simp [setW], fun r hr => by simp [setW, hr]⟩
    dsimp only at hpre
    generalize hsA_eq : runN hkdf384Prog o 2 s0 = sA at hpre ⊢
    rcases hpre with ⟨pcA, hhA, hfA, csA, lsA, dmA, icA, x11A, gpA, w0A, wrA⟩
    have hbs := bswap64_w0_spec o sA 459 s0.callStack pcA hhA hfA csA (by decide) (lsA ▸ houtB)
      (by rw [wrA 8 (by decide), hw80]) (by rw [wrA 9 (by decide), hw90])
    dsimp only at hbs
    generalize hsB_eq : runN hkdf384Prog o 16 sA = sB at hbs ⊢
    rcases hbs with ⟨pcB, hhB, hfB, csB, lsB, dmB, gpB, icB, w0B, wrB⟩
    have hlsB : sB.loopStack = { startPc := 457, endPc := 462, itersLeft := it } :: s.loopStack := lsB.trans (lsA.trans hls0)
    have houtB2 : LoopEndOutside sB.loopStack 457 461 := lsB ▸ lsA ▸ hout
    rw [runN_succ, step_bnMov hhB hfB (by rw [pcB]; exact hkdf384Prog_459)
        (loopEndNe_of_outside houtB2 (by rw [pcB]; decide) (by rw [pcB]; decide))]
    dsimp only [advanceMai]; rw [pcB]; simp only [Nat.reduceAdd]
    sstep step_bnMov hkdf384Prog_460 houtB2
    sstep step_bnMov hkdf384Prog_461 houtB2
    by_cases hgt : it > 1
    · rw [runN_succ, step_bnMov_loopEnd_gt1 (hp := hkdf384Prog_462) (f := { startPc := 457, endPc := 462, itersLeft := it }) (rest := s.loopStack)]
      rotate_left; · rfl
      · rfl
      · exact hlsB
      · rfl
      · exact hgt
      rw [runN_zero]; dsimp only; rw [show (if it > 1 then 457 else 463) = 457 by simp [hgt],
        show (if it > 1 then { startPc := 457, endPc := 462, itersLeft := it - 1 } :: s.loopStack else s.loopStack) =
             { startPc := 457, endPc := 462, itersLeft := it - 1 } :: s.loopStack by simp [hgt]]
      refine ⟨rfl, rfl, rfl, csB, rfl, dmB.trans dmA, by omega, by rw [gpB, x11A], fun r hr => by rw [gpB, gpA r hr],
        by simp [setW, wrB 13 (by decide) (by decide) (by decide) (by decide) (by decide), wrA 13 (by decide)],
        by simp [setW, wrB 14 (by decide) (by decide) (by decide) (by decide) (by decide), wrA 14 (by decide)],
        by simp [setW, wrB 15 (by decide) (by decide) (by decide) (by decide) (by decide), wrA 15 (by decide)],
        by simp [setW, w0B, w0A],
        fun r h0' h4 h5 h6 h7 h12 h13 h14 h15 => by simp [setW, h12, h13, h14, h15, wrB r h0' h4 h5 h6 h7, wrA r h0']⟩
    · have heq : it = 1 := by omega
      rw [runN_succ, step_bnMov_loopEnd_eq1 (hp := hkdf384Prog_462) (f := { startPc := 457, endPc := 462, itersLeft := it }) (rest := s.loopStack)]
      rotate_left; · rfl
      · rfl
      · exact hlsB
      · rfl
      · exact heq
      rw [runN_zero]; dsimp only; rw [show (if it > 1 then 457 else 463) = 463 by simp [hgt],
        show (if it > 1 then { startPc := 457, endPc := 462, itersLeft := it - 1 } :: s.loopStack else s.loopStack) = s.loopStack by simp [hgt]]
      refine ⟨rfl, rfl, rfl, csB, rfl, dmB.trans dmA, by omega, by rw [gpB, x11A], fun r hr => by rw [gpB, gpA r hr],
        by simp [setW, wrB 13 (by decide) (by decide) (by decide) (by decide) (by decide), wrA 13 (by decide)],
        by simp [setW, wrB 14 (by decide) (by decide) (by decide) (by decide) (by decide), wrA 14 (by decide)],
        by simp [setW, wrB 15 (by decide) (by decide) (by decide) (by decide) (by decide), wrA 15 (by decide)],
        by simp [setW, w0B, w0A],
        fun r h0' h4 h5 h6 h7 h12 h13 h14 h15 => by simp [setW, h12, h13, h14, h15, wrB r h0' h4 h5 h6 h7, wrA r h0']⟩
  dsimp only
  rw [show (90 : Nat) = 1 + 22 + 22 + 22 + 22 + 1 by omega,
      runN_add (a := 1 + 22 + 22 + 22 + 22), runN_add (a := 1 + 22 + 22 + 22),
      runN_add (a := 1 + 22 + 22), runN_add (a := 1 + 22), runN_add (a := 1)]
  have hstart :
      let s0 := runN hkdf384Prog o 1 s
      s0.pc = 457 ∧ s0.halted = false ∧ s0.faulted = false ∧ s0.callStack = s.callStack ∧
      s0.loopStack = { startPc := 457, endPc := 462, itersLeft := 4 } :: s.loopStack ∧
      s0.dmem = s.dmem ∧ s0.gprs = s.gprs ∧ s0.wregs = s.wregs ∧ s0.insnCnt = s.insnCnt + 1 := by
    dsimp only
    rw [runN_succ, step_loopi hhalt hfault (by rw [hpc]; exact hkdf384Prog_456) (by decide)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide)) (by decide)]
    rw [runN_zero]; dsimp only [advanceMai]; rw [hpc]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at hstart
  generalize hs0_eq : runN hkdf384Prog o 1 s = s0 at hstart ⊢
  rcases hstart with ⟨pc0, hh0, hf0, cs0, ls0, dm0, gp0, wr0, ic0⟩
  have h1 := iter s0 base 4 pc0 hh0 hf0 ls0 (by omega) (by omega) (gp0 ▸ hx2) (gp0 ▸ hx11) (wr0 ▸ hw8) (wr0 ▸ hw9)
  dsimp only at h1; generalize hs1_eq : runN hkdf384Prog o 22 s0 = s1 at h1 ⊢
  rcases h1 with ⟨pc1, hh1, hf1, cs1, ls1, dm1, ic1, x111, gp1, _, _, _, w151, wr1⟩
  have h2 := iter s1 (base + 8) 3 pc1 hh1 hf1 ls1 (by omega) (by omega) (by rw [gp1 2 (by decide), gp0, hx2]) x111
    (by rw [wr1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr0, hw8])
    (by rw [wr1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr0, hw9])
  dsimp only at h2; generalize hs2_eq : runN hkdf384Prog o 22 s1 = s2 at h2 ⊢
  rcases h2 with ⟨pc2, hh2, hf2, cs2, ls2, dm2, ic2, x112, gp2, _, _, w142, w152, wr2⟩
  have h3 := iter s2 (base + 16) 2 pc2 hh2 hf2 ls2 (by omega) (by omega) (by rw [gp2 2 (by decide), gp1 2 (by decide), gp0, hx2]) (by rw [show base + 8 + 8 = base + 16 by omega] at x112; exact x112)
    (by rw [wr2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr0, hw8])
    (by rw [wr2 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr0, hw9])
  dsimp only at h3; generalize hs3_eq : runN hkdf384Prog o 22 s2 = s3 at h3 ⊢
  rcases h3 with ⟨pc3, hh3, hf3, cs3, ls3, dm3, ic3, x113, gp3, _, w133, w143, w153, wr3⟩
  have h4 := iter s3 (base + 24) 1 pc3 hh3 hf3 ls3 (by omega) (by omega) (by rw [gp3 2 (by decide), gp2 2 (by decide), gp1 2 (by decide), gp0, hx2]) (by rw [show base + 16 + 8 = base + 24 by omega] at x113; exact x113)
    (by rw [wr3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr0, hw8])
    (by rw [wr3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr2 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), wr0, hw9])
  dsimp only at h4; generalize hs4_eq : runN hkdf384Prog o 22 s3 = s4 at h4 ⊢
  rcases h4 with ⟨pc4, hh4, hf4, cs4, ls4, dm4, ic4, x114, gp4, w124, w134, w144, w154, wr4⟩
  rw [runN_succ, step_bnWsrr_urnd hh4 hf4 (by rw [pc4]; exact hkdf384Prog_463)
      (loopEndNe_of_outside (by rw [ls4]; exact hls) (by rw [pc4]; decide) (by rw [pc4]; decide))]
  rw [runN_zero]; dsimp only [advanceMai]; rw [pc4]
  refine ⟨rfl, rfl, rfl, cs4.trans (cs3.trans (cs2.trans (cs1.trans cs0))), ls4,
    dm4.trans (dm3.trans (dm2.trans (dm1.trans dm0))), by omega,
    by rw [show base + 24 + 8 = base + 32 by omega] at x114; exact x114,
    fun r hr => by rw [gp4 r hr, gp3 r hr, gp2 r hr, gp1 r hr, gp0],
    by simp [setW, w124, w133, w142, w151, dm0],
    by simp [setW, w134, w143, w152, dm1, dm0],
    by simp [setW, w144, w153, dm2, dm1, dm0],
    by simp [setW, w154, dm3, dm2, dm1, dm0],
    fun r h0' h4' h5' h6' h7' h12 h13 h14 h15 => by
      simp [setW, h0', wr4 r h0' h4' h5' h6' h7' h12 h13 h14 h15,
            wr3 r h0' h4' h5' h6' h7' h12 h13 h14 h15,
            wr2 r h0' h4' h5' h6' h7' h12 h13 h14 h15,
            wr1 r h0' h4' h5' h6' h7' h12 h13 h14 h15, wr0]⟩

private theorem windowMatches384_init_dmem (dm : Dmem) (s0Base s1Base idx : Nat) (s : State)
    (h21 : s.wregs 21 = bswap64Wdr (dmemReadWdr dm (s0Base + 32 * idx)))
    (h22 : s.wregs 22 = bswap64Wdr (dmemReadWdr dm (s0Base + 32 * idx + 8)))
    (h23 : s.wregs 23 = bswap64Wdr (dmemReadWdr dm (s0Base + 32 * idx + 16)))
    (h24 : s.wregs 24 = bswap64Wdr (dmemReadWdr dm (s0Base + 32 * idx + 24)))
    (h12 : s.wregs 12 = bswap64Wdr (dmemReadWdr dm (s1Base + 32 * idx)))
    (h13 : s.wregs 13 = bswap64Wdr (dmemReadWdr dm (s1Base + 32 * idx + 8)))
    (h14 : s.wregs 14 = bswap64Wdr (dmemReadWdr dm (s1Base + 32 * idx + 16)))
    (h15 : s.wregs 15 = bswap64Wdr (dmemReadWdr dm (s1Base + 32 * idx + 24))) :
    WindowMatches384 (sha384ScheduleWord (dmemBlock384 dm s0Base s1Base idx)) 0 s := by
  have hlane : ∀ (v : Word256) (l : Nat), l < 4 → getLane64 (bswap64Wdr v) l = bswap64 (getLane64 v l) := by
    intro v l hl
    unfold bswap64Wdr
    by_cases h0 : l = 0
    · subst h0; exact getLane64_packLanes64_0 _ _ _ _
    · by_cases h1 : l = 1
      · subst h1; exact getLane64_packLanes64_1 _ _ _ _
      · by_cases h2 : l = 2
        · subst h2; exact getLane64_packLanes64_2 _ _ _ _
        · have h3 : l = 3 := by omega
          subst h3; exact getLane64_packLanes64_3 _ _ _ _
  intro k hk _
  simp only [Nat.zero_add]
  rw [show sha384ScheduleWord (dmemBlock384 dm s0Base s1Base idx) k = dmemBlock384 dm s0Base s1Base idx ⟨k, hk⟩ by
        conv => lhs; unfold sha384ScheduleWord; simp [hk]]
  unfold winLane384 dmemBlock384
  by_cases c1 : k < 4
  · rw [show (if k < 4 then _ else _) = getLane64 (s.wregs 21 ^^^ s.wregs 12) k by simp [c1]]
    rw [h21, h12, ← bswap64Wdr_xor, hlane _ k c1]
    simp [show k / 4 = 0 by omega, show k % 4 = k by omega]
  · by_cases c2 : k < 8
    · rw [show (if k < 4 then _ else if k < 8 then _ else _) = getLane64 (s.wregs 22 ^^^ s.wregs 13) (k - 4) by simp [c1, c2]]
      rw [h22, h13, ← bswap64Wdr_xor, hlane _ (k - 4) (by omega)]
      simp [show k / 4 = 1 by omega, show k % 4 = k - 4 by omega]
    · by_cases c3 : k < 12
      · rw [show (if k < 4 then _ else if k < 8 then _ else if k < 12 then _ else _) = getLane64 (s.wregs 23 ^^^ s.wregs 14) (k - 8) by simp [c1, c2, c3]]
        rw [h23, h14, ← bswap64Wdr_xor, hlane _ (k - 8) (by omega)]
        simp [show k / 4 = 2 by omega, show k % 4 = k - 8 by omega]
      · rw [show (if k < 4 then _ else if k < 8 then _ else if k < 12 then _ else _) = getLane64 (s.wregs 24 ^^^ s.wregs 15) (k - 12) by simp [c1, c2, c3]]
        rw [h24, h15, ← bswap64Wdr_xor, hlane _ (k - 12) (by omega)]
        simp [show k / 4 = 3 by omega, show k % 4 = k - 12 by omega]

private theorem sha384_one_block_spec (o : Oracles) (sA : State)
    (dm0 : Dmem) (s0Base s1Base k iters : Nat) (stA : Sha384State) (lsRest : List LoopFrame)
    (hiters : 1 ≤ iters)
    (hs0_hi : s0Base + 32 * (k + 1) ≤ 720) (hs1_hi : s1Base + 32 * (k + 1) ≤ 720)
    (pcA : sA.pc = 448) (hhA : sA.halted = false) (hfA : sA.faulted = false)
    (lsA : sA.loopStack = { startPc := 448, endPc := 465, itersLeft := iters } :: lsRest)
    (hdataA : DataIntact384 sA.dmem)
    (hdmA_msg : ∀ w, w < 720 → sA.dmem w = dm0 w)
    (w8A : sA.wregs 8 = bswap32MaskVal) (w9A : sA.wregs 9 = swap32In64MaskVal)
    (w19A : sA.wregs 19 = carry64MaskVal) (w20A : sA.wregs 20 = lane64Mask) (w31A : sA.wregs 31 = 0#256)
    (x2A : sA.gprs 2 = 0#32) (x23A : sA.gprs 23 = 0x2F#32)
    (x10A : sA.gprs 10 = BitVec.ofNat 32 ((s0Base + 32 * k) * 4))
    (x11A : sA.gprs 11 = BitVec.ofNat 32 ((s1Base + 32 * k) * 4))
    (efghA : dmemReadWdr sA.dmem word_state_s0 ^^^ dmemReadWdr sA.dmem word_state_s1 = packSha384Efgh stA)
    (abcdA : dmemReadWdr sA.dmem (word_state_s0 + 8) ^^^ dmemReadWdr sA.dmem (word_state_s1 + 8) = packSha384Abcd stA) :
    let sF := runN hkdf384Prog o 49270 sA
    let stF := sha384Compress stA (dmemBlock384 dm0 s0Base s1Base k)
    sF.pc = (if iters > 1 then 448 else 466) ∧
    sF.halted = false ∧ sF.faulted = false ∧
    sF.callStack = sA.callStack ∧
    sF.loopStack = (if iters > 1 then { startPc := 448, endPc := 465, itersLeft := iters - 1 } :: lsRest else lsRest) ∧
    sF.insnCnt = sA.insnCnt + 49270 ∧
    dmemReadWdr sF.dmem word_state_s0 ^^^ dmemReadWdr sF.dmem word_state_s1 = packSha384Efgh stF ∧
    dmemReadWdr sF.dmem (word_state_s0 + 8) ^^^ dmemReadWdr sF.dmem (word_state_s1 + 8) = packSha384Abcd stF ∧
    (∀ w, w < 720 ∨ 752 ≤ w → sF.dmem w = sA.dmem w) ∧
    sF.wregs 8 = bswap32MaskVal ∧ sF.wregs 9 = swap32In64MaskVal ∧
    sF.wregs 19 = carry64MaskVal ∧ sF.wregs 20 = lane64Mask ∧ sF.wregs 31 = 0#256 ∧
    sF.gprs 2 = 0#32 ∧ sF.gprs 23 = 0x2F#32 ∧
    sF.gprs 10 = BitVec.ofNat 32 ((s0Base + 32 * (k + 1)) * 4) ∧
    sF.gprs 11 = BitVec.ofNat 32 ((s1Base + 32 * (k + 1)) * 4) ∧
    (∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 29 ∨ r = 30 → sF.gprs r = sA.gprs r) := by
  dsimp only
  rw [show (49270 : Nat) = 90 + 90 + 1 + 49088 + 1 by decide,
      runN_add (a := 90 + 90 + 1 + 49088),
      runN_add (a := 90 + 90 + 1),
      runN_add (a := 90 + 90),
      runN_add (a := 90)]
  have hlsA_448 : LoopEndOutside sA.loopStack 448 455 := by rw [lsA]; dsimp only [LoopEndOutside]; exact Or.inr (by omega)
  have hlsA_456 : LoopEndOutside sA.loopStack 456 463 := by rw [lsA]; dsimp only [LoopEndOutside]; exact Or.inr (by omega)
  have hlsA_475 : LoopEndOutside sA.loopStack 475 850 := by rw [lsA]; dsimp only [LoopEndOutside]; exact Or.inl (by omega)
  have hne464 : LoopEndNe sA.loopStack 464 := by rw [lsA]; dsimp only [LoopEndNe]; omega
  have hreadA : ∀ base, base + 8 ≤ 720 → dmemReadWdr sA.dmem base = dmemReadWdr dm0 base := by
    intro base hbase; unfold dmemReadWdr
    rw [hdmA_msg base (by omega), hdmA_msg (base + 1) (by omega), hdmA_msg (base + 2) (by omega),
        hdmA_msg (base + 3) (by omega), hdmA_msg (base + 4) (by omega), hdmA_msg (base + 5) (by omega),
        hdmA_msg (base + 6) (by omega), hdmA_msg (base + 7) (by omega)]
  have hl0 := load_bswap_4wdrs_s0 o sA (s0Base + 32 * k) pcA hhA hfA hlsA_448 (by omega) x2A x10A w8A w9A
  dsimp only at hl0
  rcases (⟨runN hkdf384Prog o 90 sA, rfl⟩ : ∃ x, runN hkdf384Prog o 90 sA = x) with ⟨sB, hsB_eq⟩
  rw [hsB_eq] at hl0 ⊢
  rcases hl0 with ⟨pcB, hhB, hfB, csB, lsB, dmB, icB, x10B, gpB, w21B, w22B, w23B, w24B, wrB⟩
  have hl1 := load_bswap_4wdrs_s1 o sB (s1Base + 32 * k) pcB hhB hfB (by rw [lsB]; exact hlsA_456) (by omega)
    (by rw [gpB 2 (by decide), x2A]) (by rw [gpB 11 (by decide), x11A])
    (by rw [wrB 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w8A])
    (by rw [wrB 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w9A])
  dsimp only at hl1
  rcases (⟨runN hkdf384Prog o 90 sB, rfl⟩ : ∃ x, runN hkdf384Prog o 90 sB = x) with ⟨sC, hsC_eq⟩
  rw [hsC_eq] at hl1 ⊢
  rcases hl1 with ⟨pcC, hhC, hfC, csC, lsC, dmC, icC, x11C, gpC, w12C, w13C, w14C, w15C, wrC⟩
  have hcall :
      let sD := runN hkdf384Prog o 1 sC
      sD.pc = pc_sha384_process_block_masked ∧ sD.halted = false ∧ sD.faulted = false ∧
      sD.callStack = 465 :: sC.callStack ∧ sD.loopStack = sC.loopStack ∧
      sD.dmem = sC.dmem ∧ sD.gprs = sC.gprs ∧ sD.wregs = sC.wregs ∧ sD.insnCnt = sC.insnCnt + 1 := by
    dsimp only
    rw [runN_succ, step_jal_call hhC hfC (by rw [pcC]; exact hkdf384Prog_464) (by rw [pcC]; decide) (by rw [pcC, lsC, lsB]; exact hne464)]
    rw [runN_zero]; dsimp only [advanceMai]; rw [pcC]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at hcall
  rcases (⟨runN hkdf384Prog o 1 sC, rfl⟩ : ∃ x, runN hkdf384Prog o 1 sC = x) with ⟨sD, hsD_eq⟩
  rw [hsD_eq] at hcall ⊢
  rcases hcall with ⟨pcD, hhD, hfD, csD, lsD, dmD, gpD, wrD, icD⟩
  have hwinD : WindowMatches384 (sha384ScheduleWord (dmemBlock384 dm0 s0Base s1Base k)) 0 sD := by
    refine windowMatches384_init_dmem dm0 s0Base s1Base k sD ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [wrD, wrC 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w21B, hreadA _ (by omega)]
    · rw [wrD, wrC 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w22B, hreadA _ (by omega)]
    · rw [wrD, wrC 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w23B, hreadA _ (by omega)]
    · rw [wrD, wrC 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w24B, hreadA _ (by omega)]
    · rw [wrD, w12C, dmB, hreadA _ (by omega)]
    · rw [wrD, w13C, dmB, hreadA _ (by omega)]
    · rw [wrD, w14C, dmB, hreadA _ (by omega)]
    · rw [wrD, w15C, dmB, hreadA _ (by omega)]
  have hblk := sha384_process_block_masked_spec o sD (dmemBlock384 dm0 s0Base s1Base k)
    stA 465 sC.callStack pcD hhD hfD csD (by decide)
    (by rw [lsD, lsC, lsB]; exact hlsA_475) (dmD ▸ dmC ▸ dmB ▸ hdataA)
    (by rw [wrD, wrC 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            wrB 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w8A])
    (by rw [wrD, wrC 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            wrB 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w9A])
    (by rw [wrD, wrC 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            wrB 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w19A])
    (by rw [wrD, wrC 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            wrB 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w20A])
    (by rw [wrD, wrC 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            wrB 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), w31A])
    (by rw [gpD, gpC 23 (by decide), gpB 23 (by decide), x23A])
    (by rw [dmD, dmC, dmB]; exact efghA) (by rw [dmD, dmC, dmB]; exact abcdA) hwinD
  dsimp only at hblk
  rcases (⟨runN hkdf384Prog o 49088 sD, rfl⟩ : ∃ x, runN hkdf384Prog o 49088 sD = x) with ⟨sE, hsE_eq⟩
  rw [hsE_eq] at hblk ⊢
  rcases hblk with ⟨pcE, hhE, hfE, csE, lsE, icE, efghE, abcdE, dmE, w8E, w9E, w19E, w20E, w31E, x2E, x23E, gpE⟩
  have hlsE : sE.loopStack = { startPc := 448, endPc := 465, itersLeft := iters } :: lsRest :=
    lsE.trans (lsD.trans (lsC.trans (lsB.trans lsA)))
  by_cases hgt : iters > 1
  · rw [runN_succ, step_nop_loopEnd_gt1 hhE hfE (by rw [pcE]; exact hkdf384Prog_465) hlsE pcE hgt]
    rw [runN_zero]; dsimp only [advanceMai]
    rw [show (if iters > 1 then 448 else 466) = 448 by simp [hgt],
        show (if iters > 1 then { startPc := 448, endPc := 465, itersLeft := iters - 1 } :: lsRest else lsRest) =
             { startPc := 448, endPc := 465, itersLeft := iters - 1 } :: lsRest by simp [hgt]]
    refine ⟨rfl, rfl, rfl, csE.trans (csC.trans csB), rfl, by omega, efghE, abcdE,
      fun w hw => by rw [dmE w hw, dmD, dmC, dmB],
      w8E, w9E, w19E, w20E, w31E, x2E, x23E,
      by rw [gpE 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), gpD, gpC 10 (by decide), x10B, show s0Base + 32 * k + 32 = s0Base + 32 * (k + 1) by omega],
      by rw [gpE 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), gpD, x11C, show s1Base + 32 * k + 32 = s1Base + 32 * (k + 1) by omega],
      fun r hr => by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rw [gpE _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), gpD, gpC _ (by decide), gpB _ (by decide)]⟩
  · have heq : iters = 1 := by omega
    rw [runN_succ, step_nop_loopEnd_eq1 hhE hfE (by rw [pcE]; exact hkdf384Prog_465) hlsE pcE heq]
    rw [runN_zero]; dsimp only [advanceMai]
    rw [show (if iters > 1 then 448 else 466) = 466 by simp [hgt],
        show (if iters > 1 then { startPc := 448, endPc := 465, itersLeft := iters - 1 } :: lsRest else lsRest) = lsRest by simp [hgt],
        pcE]
    refine ⟨rfl, rfl, rfl, csE.trans (csC.trans csB), rfl, by omega, efghE, abcdE,
      fun w hw => by rw [dmE w hw, dmD, dmC, dmB],
      w8E, w9E, w19E, w20E, w31E, x2E, x23E,
      by rw [gpE 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), gpD, gpC 10 (by decide), x10B, show s0Base + 32 * k + 32 = s0Base + 32 * (k + 1) by omega],
      by rw [gpE 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), gpD, x11C, show s1Base + 32 * k + 32 = s1Base + 32 * (k + 1) by omega],
      fun r hr => by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rw [gpE _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), gpD, gpC _ (by decide), gpB _ (by decide)]⟩

private theorem sha384_block_loop_spec (o : Oracles) (s : State)
    (dm0 : Dmem) (s0Base s1Base numBlocks k : Nat) (st0 : Sha384State) (lsRest : List LoopFrame)
    (hnb : 1 ≤ numBlocks) (hk : k ≤ numBlocks)
    (hs0_hi : s0Base + 32 * numBlocks ≤ 720) (hs1_hi : s1Base + 32 * numBlocks ≤ 720)
    (hpc : s.pc = 448) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : s.loopStack = { startPc := 448, endPc := 465, itersLeft := numBlocks } :: lsRest)
    (hdata : DataIntact384 s.dmem)
    (hdm_msg : ∀ w, w < 720 → s.dmem w = dm0 w)
    (hw8 : s.wregs 8 = bswap32MaskVal) (hw9 : s.wregs 9 = swap32In64MaskVal)
    (hw19 : s.wregs 19 = carry64MaskVal) (hw20 : s.wregs 20 = lane64Mask) (hw31 : s.wregs 31 = 0#256)
    (hx2 : s.gprs 2 = 0#32) (hx23 : s.gprs 23 = 0x2F#32)
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (s0Base * 4))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (s1Base * 4))
    (hefgh0 : dmemReadWdr s.dmem word_state_s0 ^^^ dmemReadWdr s.dmem word_state_s1 = packSha384Efgh st0)
    (habcd0 : dmemReadWdr s.dmem (word_state_s0 + 8) ^^^ dmemReadWdr s.dmem (word_state_s1 + 8) = packSha384Abcd st0) :
    let s' := runN hkdf384Prog o (k * 49270) s
    let st' := sha384DmemBlocks dm0 s0Base s1Base st0 k
    s'.pc = (if k < numBlocks then 448 else 466) ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    s'.loopStack = (if k < numBlocks then { startPc := 448, endPc := 465, itersLeft := numBlocks - k } :: lsRest else lsRest) ∧
    s'.insnCnt = s.insnCnt + k * 49270 ∧
    dmemReadWdr s'.dmem word_state_s0 ^^^ dmemReadWdr s'.dmem word_state_s1 = packSha384Efgh st' ∧
    dmemReadWdr s'.dmem (word_state_s0 + 8) ^^^ dmemReadWdr s'.dmem (word_state_s1 + 8) = packSha384Abcd st' ∧
    (∀ w, w < 720 ∨ 752 ≤ w → s'.dmem w = s.dmem w) ∧
    s'.wregs 8 = bswap32MaskVal ∧ s'.wregs 9 = swap32In64MaskVal ∧
    s'.wregs 19 = carry64MaskVal ∧ s'.wregs 20 = lane64Mask ∧ s'.wregs 31 = 0#256 ∧
    s'.gprs 2 = 0#32 ∧ s'.gprs 23 = 0x2F#32 ∧
    s'.gprs 10 = BitVec.ofNat 32 ((s0Base + 32 * k) * 4) ∧
    s'.gprs 11 = BitVec.ofNat 32 ((s1Base + 32 * k) * 4) ∧
    (∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 29 ∨ r = 30 → s'.gprs r = s.gprs r) := by
  induction k with
  | zero =>
    dsimp only [sha384DmemBlocks, List.range_zero, List.foldl_nil]
    rw [Nat.zero_mul, runN_zero]
    rw [show (if 0 < numBlocks then 448 else 466) = 448 by simp [show 0 < numBlocks by omega],
        show (if 0 < numBlocks then { startPc := 448, endPc := 465, itersLeft := numBlocks - 0 } :: lsRest else lsRest) =
             { startPc := 448, endPc := 465, itersLeft := numBlocks } :: lsRest by simp [show 0 < numBlocks by omega],
        Nat.add_zero]
    exact ⟨hpc, hhalt, hfault, rfl, hls, rfl, hefgh0, habcd0, fun _ _ => rfl,
           hw8, hw9, hw19, hw20, hw31, hx2, hx23, hx10, hx11, fun _ _ => rfl⟩
  | succ k ih =>
    have hkn : k < numBlocks := by omega
    dsimp only
    rw [show (k + 1) * 49270 = k * 49270 + 49270 by omega, runN_add (a := k * 49270)]
    have hprev := ih (by omega)
    dsimp only at hprev
    rw [show (if k < numBlocks then 448 else 466) = 448 by simp [hkn],
        show (if k < numBlocks then { startPc := 448, endPc := 465, itersLeft := numBlocks - k } :: lsRest else lsRest) =
             { startPc := 448, endPc := 465, itersLeft := numBlocks - k } :: lsRest by simp [hkn]] at hprev
    rcases (⟨runN hkdf384Prog o (k * 49270) s, rfl⟩ : ∃ x, runN hkdf384Prog o (k * 49270) s = x) with ⟨sA, hsA_eq⟩
    rw [hsA_eq] at hprev ⊢
    rcases hprev with ⟨pcA, hhA, hfA, csA, lsA, icA, efghA, abcdA, dmA, w8A, w9A, w19A, w20A, w31A, x2A, x23A, x10A, x11A, gpA⟩
    have h1 := sha384_one_block_spec o sA dm0 s0Base s1Base k (numBlocks - k)
      (sha384DmemBlocks dm0 s0Base s1Base st0 k) lsRest (by omega) (by omega) (by omega)
      pcA hhA hfA lsA
      (fun i hi => by rw [dmA i (Or.inl (by omega))]; exact hdata i hi)
      (fun w hw => by rw [dmA w (Or.inl hw)]; exact hdm_msg w hw)
      w8A w9A w19A w20A w31A x2A x23A x10A x11A efghA abcdA
    dsimp only at h1
    rcases (⟨runN hkdf384Prog o 49270 sA, rfl⟩ : ∃ x, runN hkdf384Prog o 49270 sA = x) with ⟨sF, hsF_eq⟩
    rw [hsF_eq] at h1 ⊢
    rcases h1 with ⟨pcF, hhF, hfF, csF, lsF, icF, efghF, abcdF, dmF, w8F, w9F, w19F, w20F, w31F, x2F, x23F, x10F, x11F, gpF⟩
    have hiff : (numBlocks - k > 1) ↔ (k + 1 < numBlocks) := by omega
    rw [sha384DmemBlocks_succ]
    refine ⟨?_, hhF, hfF, csF.trans csA, ?_, by rw [icF, icA]; omega, efghF, abcdF,
      fun w hw => by rw [dmF w hw, dmA w hw],
      w8F, w9F, w19F, w20F, w31F, x2F, x23F, x10F, x11F,
      fun r hr => by rw [gpF r hr, gpA r hr]⟩
    · by_cases hk1 : k + 1 < numBlocks
      · rw [pcF, show (if numBlocks - k > 1 then 448 else 466) = 448 by simp [hiff.mpr hk1],
            show (if k + 1 < numBlocks then 448 else 466) = 448 by simp [hk1]]
      · rw [pcF, show (if numBlocks - k > 1 then 448 else 466) = 466 by simp [mt hiff.mp hk1],
            show (if k + 1 < numBlocks then 448 else 466) = 466 by simp [hk1]]
    · by_cases hk1 : k + 1 < numBlocks
      · rw [lsF, show (if numBlocks - k > 1 then { startPc := 448, endPc := 465, itersLeft := numBlocks - k - 1 } :: lsRest else lsRest) =
               { startPc := 448, endPc := 465, itersLeft := numBlocks - k - 1 } :: lsRest by simp [hiff.mpr hk1],
            show (if k + 1 < numBlocks then { startPc := 448, endPc := 465, itersLeft := numBlocks - (k + 1) } :: lsRest else lsRest) =
               { startPc := 448, endPc := 465, itersLeft := numBlocks - (k + 1) } :: lsRest by simp [hk1],
            show numBlocks - k - 1 = numBlocks - (k + 1) by omega]
      · rw [lsF, show (if numBlocks - k > 1 then { startPc := 448, endPc := 465, itersLeft := numBlocks - k - 1 } :: lsRest else lsRest) = lsRest by simp [mt hiff.mp hk1],
            show (if k + 1 < numBlocks then { startPc := 448, endPc := 465, itersLeft := numBlocks - (k + 1) } :: lsRest else lsRest) = lsRest by simp [hk1]]

private theorem sha384_prologue (o : Oracles) (s : State) (numBlocks : Nat)
    (hnb : 1 ≤ numBlocks) (hnb_lt : numBlocks < 2^32)
    (hpc : s.pc = pc_sha384_masked) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 428 850)
    (hdata : DataIntact384 s.dmem)
    (hx30 : s.gprs 30 = BitVec.ofNat 32 numBlocks) :
    let s' := runN hkdf384Prog o 20 s
    s'.pc = 448 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    s'.loopStack = { startPc := 448, endPc := 465, itersLeft := numBlocks } :: s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.insnCnt = s.insnCnt + 20 ∧
    s'.wregs 8 = bswap32MaskVal ∧ s'.wregs 9 = swap32In64MaskVal ∧
    s'.wregs 19 = carry64MaskVal ∧ s'.wregs 20 = lane64Mask ∧ s'.wregs 31 = 0#256 ∧
    s'.gprs 2 = 0#32 ∧ s'.gprs 23 = 0x2F#32 ∧
    s'.gprs 29 = BitVec.ofNat 32 s.insnCnt ∧ s'.gprs 30 = BitVec.ofNat 32 numBlocks ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 23 → r ≠ 29 → s'.gprs r = s.gprs r) := by
  have hpc' : s.pc = 428 := hpc
  have hnz : (BitVec.ofNat 32 numBlocks == 0#32) = false := by
    simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
  have hnb_toNat : (BitVec.ofNat 32 numBlocks).toNat = numBlocks := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnb_lt]
  dsimp only
  rw [runN_succ, step_csrrs_insnCnt hhalt hfault (by rw [hpc']; exact hkdf384Prog_428) (by decide) (by decide)
      (loopEndNe_of_outside hls (by rw [hpc']; decide) (by rw [hpc']; decide))]
  dsimp only [advanceMai]; rw [hpc']; simp only [Nat.reduceAdd]
  rw [runN_succ, step_beq_zero (hp := hkdf384Prog_429)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_ne _ _ _ _ (show (30 : RegIdx) ≠ 29 by decide), hx30, hnz, Bool.false_eq_true, ite_false, Nat.reduceAdd]
  sstep step_bnXor hkdf384Prog_430 hls
  simp only [BitVec.xor_self]
  sstep step_bnNot hkdf384Prog_431 hls
  simp only [setW_self]
  sstep step_bnRshi hkdf384Prog_432 hls
  simp only [setW_self, setW_ne _ _ _ _ (show (31 : RegIdx) ≠ 20 by decide), lane64Mask_eq]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_433)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_434)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_435)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_436)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 3 _ (by decide), Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_437)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_438)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 4 _ (by decide), setX_ne _ _ _ _ (show (3 : RegIdx) ≠ 4 by decide), setX_self _ 3 _ (by decide),
             Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_439)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_440)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 4 _ (by decide), Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_441)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_442)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 3 _ (by decide), setX_ne _ _ _ _ (show (4 : RegIdx) ≠ 3 by decide), setX_self _ 4 _ (by decide),
             Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_443)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_444)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [setX_self _ 3 _ (by decide), Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_445)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_446)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 4 _ (by decide), setX_ne _ _ _ _ (show (3 : RegIdx) ≠ 4 by decide), setX_self _ 3 _ (by decide),
             Nat.reduceAdd]
  rw [runN_succ, step_loop (hp := hkdf384Prog_447)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; simp [setX, hx30, hnb_toNat]; omega
  · decide
  rw [runN_zero]; dsimp only [advanceMai]
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [setX, hx30, hnb_toNat]
  · simp [setW]; rw [show addrOffset 192#32 0 / 4 = word_bswap32_mask by decide]; exact dataIntact384_bswap32_mask hdata
  · simp [setW]; rw [show addrOffset 224#32 0 / 4 = word_swap32_in_64_mask by decide]; exact dataIntact384_swap32_in_64_mask hdata
  · simp [setW]; rw [show addrOffset 256#32 0 / 4 = word_carry64_mask by decide]; exact dataIntact384_carry64_mask hdata
  · simp [setW]
  · simp [setW]
  · simp [setX]
  · simp [setX]
  · simp [setX]
  · simp [setX, hx30]
  · intro r h2 h3 h4 h23 h29; simp [setX, h2, h3, h4, h23, h29]

private theorem add_49271_loop_spec (o : Oracles) (s : State) (n k : Nat) (c0 : Nat) (lsRest : List LoopFrame)
    (hn : 1 ≤ n) (hk : k ≤ n)
    (hpc : s.pc = 469) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : s.loopStack = { startPc := 469, endPc := 469, itersLeft := n } :: lsRest)
    (hx3 : s.gprs 3 = BitVec.ofNat 32 49271)
    (hx29 : s.gprs 29 = BitVec.ofNat 32 c0) :
    let s' := runN hkdf384Prog o k s
    s'.pc = (if k < n then 469 else 470) ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    s'.loopStack = (if k < n then { startPc := 469, endPc := 469, itersLeft := n - k } :: lsRest else lsRest) ∧
    s'.dmem = s.dmem ∧ s'.insnCnt = s.insnCnt + k ∧
    s'.gprs 3 = BitVec.ofNat 32 49271 ∧
    s'.gprs 29 = BitVec.ofNat 32 (c0 + k * 49271) ∧
    (∀ r : RegIdx, r ≠ 29 → s'.gprs r = s.gprs r) := by
  induction k with
  | zero =>
    rw [runN_zero]; dsimp only
    rw [show (if 0 < n then 469 else 470) = 469 by simp [show 0 < n by omega],
        show (if 0 < n then { startPc := 469, endPc := 469, itersLeft := n - 0 } :: lsRest else lsRest) =
             { startPc := 469, endPc := 469, itersLeft := n } :: lsRest by simp [show 0 < n by omega],
        Nat.add_zero, Nat.zero_mul, Nat.add_zero]
    exact ⟨hpc, hhalt, hfault, rfl, hls, rfl, rfl, hx3, hx29, fun _ _ => rfl⟩
  | succ k ih =>
    have hkn : k < n := by omega
    dsimp only
    rw [runN_add (a := k) (b := 1)]
    have hprev := ih (by omega)
    dsimp only at hprev
    rw [show (if k < n then 469 else 470) = 469 by simp [hkn],
        show (if k < n then { startPc := 469, endPc := 469, itersLeft := n - k } :: lsRest else lsRest) =
             { startPc := 469, endPc := 469, itersLeft := n - k } :: lsRest by simp [hkn]] at hprev
    generalize hsA_eq : runN hkdf384Prog o k s = sA at hprev ⊢
    rcases hprev with ⟨pcA, hhA, hfA, csA, lsA, dmA, icA, x3A, x29A, gpA⟩
    have hsum : BitVec.ofNat 32 (c0 + k * 49271) + BitVec.ofNat 32 49271 = BitVec.ofNat 32 (c0 + (k + 1) * 49271) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, show c0 + k * 49271 + 49271 = c0 + (k + 1) * 49271 by omega]
    by_cases hk1 : k + 1 < n
    · have hgt : n - k > 1 := by omega
      rw [runN_succ, step_add_loopEnd_gt1 hhA hfA (by rw [pcA]; exact hkdf384Prog_469) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) lsA pcA hgt]
      rw [runN_zero]; dsimp only
      rw [show (if k + 1 < n then 469 else 470) = 469 by simp [hk1],
          show (if k + 1 < n then { startPc := 469, endPc := 469, itersLeft := n - (k + 1) } :: lsRest else lsRest) =
               { startPc := 469, endPc := 469, itersLeft := n - (k + 1) } :: lsRest by simp [hk1],
          show n - k - 1 = n - (k + 1) by omega]
      exact ⟨rfl, rfl, rfl, csA, rfl, dmA, by omega, by simp [setX, x3A], by simp [setX, x29A, x3A, hsum], fun r hr => by simp [setX, hr, gpA r hr]⟩
    · have heq : n - k = 1 := by omega
      rw [runN_succ, step_add_loopEnd_eq1 hhA hfA (by rw [pcA]; exact hkdf384Prog_469) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) lsA pcA heq]
      rw [runN_zero]; dsimp only
      rw [show (if k + 1 < n then 469 else 470) = 470 by simp [hk1],
          show (if k + 1 < n then { startPc := 469, endPc := 469, itersLeft := n - (k + 1) } :: lsRest else lsRest) = lsRest by simp [hk1],
          pcA]
      exact ⟨rfl, rfl, rfl, csA, rfl, dmA, by omega, by simp [setX, x3A], by simp [setX, x29A, x3A, hsum], fun r hr => by simp [setX, hr, gpA r hr]⟩

/-- Complete Hoare specification of `sha384_masked` (`pc 428..473`, `27 + numBlocks * 49271` insns),
    proving exact functional correctness against `sha384DmemBlocks` and passing BOTH FI checks. -/
theorem sha384_masked_spec (o : Oracles) (s : State)
    (s0Base s1Base numBlocks : Nat) (st0 : Sha384State) (retPc : Nat) (cs : List Nat)
    (hnb : 1 ≤ numBlocks) (hnb_lt : numBlocks < 2^32)
    (hs0_hi : s0Base + 32 * numBlocks ≤ 720) (hs1_hi : s1Base + 32 * numBlocks ≤ 720)
    (hpc : s.pc = pc_sha384_masked)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 428 850)
    (hdata : DataIntact384 s.dmem)
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (s0Base * 4))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (s1Base * 4))
    (hx30 : s.gprs 30 = BitVec.ofNat 32 numBlocks)
    (hefgh0 : dmemReadWdr s.dmem word_state_s0 ^^^ dmemReadWdr s.dmem word_state_s1 = packSha384Efgh st0)
    (habcd0 : dmemReadWdr s.dmem (word_state_s0 + 8) ^^^ dmemReadWdr s.dmem (word_state_s1 + 8) = packSha384Abcd st0) :
    let s' := runN hkdf384Prog o (27 + numBlocks * 49271) s
    let st' := sha384DmemBlocks s.dmem s0Base s1Base st0 numBlocks
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.insnCnt = s.insnCnt + (27 + numBlocks * 49271) ∧
    dmemReadWdr s'.dmem word_state_s0 ^^^ dmemReadWdr s'.dmem word_state_s1 = packSha384Efgh st' ∧
    dmemReadWdr s'.dmem (word_state_s0 + 8) ^^^ dmemReadWdr s'.dmem (word_state_s1 + 8) = packSha384Abcd st' ∧
    (∀ w, w < 720 ∨ 752 ≤ w → s'.dmem w = s.dmem w) ∧
    (∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 → s'.gprs r = s.gprs r) := by
  have hsteps : 27 + numBlocks * 49271 = 20 + numBlocks * 49270 + 3 + numBlocks + 4 := by omega
  have h49271 : (0x0000c000#32 + 0x00000077#32 : Word32) = BitVec.ofNat 32 49271 := by decide
  have hnb_toNat : (BitVec.ofNat 32 numBlocks).toNat = numBlocks := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnb_lt]
  dsimp only
  rw [hsteps,
      runN_add (a := 20 + numBlocks * 49270 + 3 + numBlocks),
      runN_add (a := 20 + numBlocks * 49270 + 3),
      runN_add (a := 20 + numBlocks * 49270),
      runN_add (a := 20)]
  have hp := sha384_prologue o s numBlocks hnb hnb_lt hpc hhalt hfault hls hdata hx30
  dsimp only at hp
  generalize hs1_eq : runN hkdf384Prog o 20 s = s1 at hp ⊢
  rcases hp with ⟨pc1, hh1, hf1, cs1, ls1, dm1, ic1, w81, w91, w191, w201, w311, x21, x231, x291, x301, gp1⟩
  have hbl := sha384_block_loop_spec o s1 s.dmem s0Base s1Base numBlocks numBlocks st0 s.loopStack
    hnb (Nat.le_refl _) hs0_hi hs1_hi pc1 hh1 hf1 ls1 (dm1 ▸ hdata) (fun w _ => by rw [dm1])
    w81 w91 w191 w201 w311 x21 x231
    (by rw [gp1 10 (by decide) (by decide) (by decide) (by decide) (by decide), hx10])
    (by rw [gp1 11 (by decide) (by decide) (by decide) (by decide) (by decide), hx11])
    (by rw [dm1]; exact hefgh0) (by rw [dm1]; exact habcd0)
  dsimp only at hbl
  rw [show (if numBlocks < numBlocks then 448 else 466) = 466 by simp,
      show (if numBlocks < numBlocks then { startPc := 448, endPc := 465, itersLeft := numBlocks - numBlocks } :: s.loopStack else s.loopStack) = s.loopStack by simp] at hbl
  generalize hs2_eq : runN hkdf384Prog o (numBlocks * 49270) s1 = s2 at hbl ⊢
  rcases hbl with ⟨pc2, hh2, hf2, cs2, ls2, ic2, efgh2, abcd2, dm2, _, _, _, _, _, _, _, _, _, gp2⟩
  -- 3 insns at pc 466..468: lui/addi x3, 49271 ; loop x30, 1
  have hls2 : LoopEndOutside s2.loopStack 428 850 := ls2 ▸ hls
  have hfi_pre :
      let s3 := runN hkdf384Prog o 3 s2
      s3.pc = 469 ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = s2.callStack ∧
      s3.loopStack = { startPc := 469, endPc := 469, itersLeft := numBlocks } :: s.loopStack ∧
      s3.dmem = s2.dmem ∧ s3.insnCnt = s2.insnCnt + 3 ∧
      s3.gprs 3 = BitVec.ofNat 32 49271 ∧ s3.gprs 29 = BitVec.ofNat 32 s.insnCnt ∧
      (∀ r : RegIdx, r ≠ 3 → s3.gprs r = s2.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hh2 hf2 (by rw [pc2]; exact hkdf384Prog_466) (by decide) (by decide)
        (loopEndNe_of_outside hls2 (by rw [pc2]; decide) (by rw [pc2]; decide))]
    dsimp only [advanceMai]; rw [pc2]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_467)]
    rotate_left; · rfl
    · rfl
    · decide
    · decide
    · decide
    · dsimp only; exact loopEndNe_of_outside hls2 (by decide) (by decide)
    dsimp only [advanceMai]; simp only [setX_self _ 3 _ (by decide), Nat.reduceAdd]
    rw [runN_succ, step_loop (hp := hkdf384Prog_468)]
    rotate_left; · rfl
    · rfl
    · decide
    · decide
    · dsimp only; simp [setX, gp2 30 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), x301, hnb_toNat]; omega
    · decide
    rw [runN_zero]; dsimp only [advanceMai]; rw [ls2]
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, by omega, ?_, ?_, fun r hr => by simp [setX, hr]⟩
    · simp [setX, gp2 30 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), x301, hnb_toNat]
    · simp [setX, h49271]
    · simp [setX, gp2 29 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), x291]
  dsimp only at hfi_pre
  generalize hs3_eq : runN hkdf384Prog o 3 s2 = s3 at hfi_pre ⊢
  rcases hfi_pre with ⟨pc3, hh3, hf3, cs3, ls3, dm3, ic3, x33, x293, gp3⟩
  have hadd := add_49271_loop_spec o s3 numBlocks numBlocks s.insnCnt s.loopStack hnb (Nat.le_refl _) pc3 hh3 hf3 ls3 x33 x293
  dsimp only at hadd
  rw [show (if numBlocks < numBlocks then 469 else 470) = 470 by simp,
      show (if numBlocks < numBlocks then { startPc := 469, endPc := 469, itersLeft := numBlocks - numBlocks } :: s.loopStack else s.loopStack) = s.loopStack by simp] at hadd
  generalize hs4_eq : runN hkdf384Prog o numBlocks s3 = s4 at hadd ⊢
  rcases hadd with ⟨pc4, hh4, hf4, cs4, ls4, dm4, ic4, _, x294, gp4⟩
  -- Final 4 insns at pc 470..473: addi x29, +24 ; csrrs x2, INSN_CNT ; bne x2, x29, _fault_384 ; ret
  have hls4 : LoopEndOutside s4.loopStack 428 850 := ls4 ▸ hls
  have hic4_plus1 : s4.insnCnt + 1 = s.insnCnt + numBlocks * 49271 + 24 := by omega
  have hfi_eq : BitVec.ofNat 32 (s.insnCnt + numBlocks * 49271) + 0x00000018#32 =
                BitVec.ofNat 32 (s4.insnCnt + 1) := by
    rw [hic4_plus1]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [runN_succ, step_addi_reg hh4 hf4 (by rw [pc4]; exact hkdf384Prog_470) (by decide) (by decide) (by decide)
      (loopEndNe_of_outside hls4 (by rw [pc4]; decide) (by rw [pc4]; decide))]
  dsimp only [advanceMai]; simp only [show (29 : RegIdx).val ≠ 0 by decide, ite_false]; rw [pc4, x294, hfi_eq]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_csrrs_insnCnt (hp := hkdf384Prog_471)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls4 (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bne_reg (hp := hkdf384Prog_472)]
  rotate_left; · rfl
  · rfl
  · decide
  · decide
  · decide
  · decide
  · dsimp only; exact loopEndNe_of_outside hls4 (by decide) (by decide)
  dsimp only [advanceMai]
  simp only [setX_self _ 2 _ (by decide), setX_ne _ _ _ _ (show (29 : RegIdx) ≠ 2 by decide),
             setX_self _ 29 _ (by decide), bne_self_eq_false, Bool.false_eq_true, ite_false, Nat.reduceAdd]
  rw [runN_succ, step_ret (hp := hkdf384Prog_473)]
  · rw [runN_zero]; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, ls4, by omega,
      by rw [dm4, dm3]; exact efgh2, by rw [dm4, dm3]; exact abcd2,
      fun w hw => by rw [dm4, dm3, dm2 w hw, dm1],
      fun r hr => by
        rcases hr with rfl | rfl | rfl | rfl <;>
          (simp [setX]; rw [gp4 _ (by decide), gp3 _ (by decide), gp2 _ (by simp), gp1 _ (by decide) (by decide) (by decide) (by decide) (by decide)])⟩
  · rfl
  · rfl
  · exact cs4.trans (cs3.trans (cs2.trans (cs1.trans hcs)))
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls4 (by decide) (by decide)

end OtbnHkdf384.Sha384BlockProof
