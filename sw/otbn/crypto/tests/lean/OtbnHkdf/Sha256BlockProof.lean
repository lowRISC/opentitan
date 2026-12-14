-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  Machine-checked Hoare specifications of:
    1. `sha256_process_block_masked` (pc 516..648, exact 18,353 instructions):
       64 rounds (8 outer x 8 inner) + final state accumulation matching FIPS 180-4 `sha256Compress`.
    2. `sha256_masked` (pc 340..398, exact 45 + numBlocks * 18,417 instructions):
       multi-block SHA-256 over Boolean-shared DMEM blocks, including BOTH FI checks
       (redundancy checksum `w9 == w10` and `INSN_CNT == 34 + numBlocks * 18,417`).
-/
import OtbnHkdf.Spec
import OtbnHkdf.OtbnISA
import OtbnHkdf.Program
import OtbnHkdf.Lemmas
import OtbnHkdf.SymExec
import OtbnHkdf.SymExecExtra
import OtbnHkdf.Sha256Subroutines
import OtbnHkdf.Sha256RoundProof

namespace OtbnHkdf.Sha256BlockProof
open OtbnHkdf.ISA
open OtbnHkdf.Program
open OtbnHkdf.Spec hiding Word32
open OtbnHkdf.Lemmas
open OtbnHkdf.SymExec
open OtbnHkdf.SymExec.StepRules
open OtbnHkdf.Sha256Subroutines
open OtbnHkdf.Sha256RoundProof

-- ============================================================================
-- Top-level algebraic helpers (fast O(1) bv_decide, zero local context)
-- ============================================================================

theorem getLane32_dmemReadWdr (dm : Dmem) (base k : Nat) (hk : k < 8) :
    getLane32 (dmemReadWdr dm base) k = dm (base + k) := by
  unfold dmemReadWdr
  match k with
  | 0 => simp [getLane32_packLanes32_0]
  | 1 => simp [getLane32_packLanes32_1]
  | 2 => simp [getLane32_packLanes32_2]
  | 3 => simp [getLane32_packLanes32_3]
  | 4 => simp [getLane32_packLanes32_4]
  | 5 => simp [getLane32_packLanes32_5]
  | 6 => simp [getLane32_packLanes32_6]
  | 7 => simp [getLane32_packLanes32_7]
  | n + 8 => omega

theorem getLane32_bswap32Lanes (w : Word256) (k : Nat) (hk : k < 8) :
    getLane32 (bswap32Lanes w) k = bswap32 (getLane32 w k) := by
  unfold bswap32Lanes
  match k with
  | 0 => simp [getLane32_packLanes32_0]
  | 1 => simp [getLane32_packLanes32_1]
  | 2 => simp [getLane32_packLanes32_2]
  | 3 => simp [getLane32_packLanes32_3]
  | 4 => simp [getLane32_packLanes32_4]
  | 5 => simp [getLane32_packLanes32_5]
  | 6 => simp [getLane32_packLanes32_6]
  | 7 => simp [getLane32_packLanes32_7]
  | n + 8 => omega

theorem w9_eq_w10_init :
    bnRshiOp 0#256 lane0Mask 24 = bnRshiOp 0#256 bswap32MaskVal 224 := by
  decide

theorem fg0_z_flag_and8 (a : Word256) :
    (flagsToWord32 { c := a.toNat < a.toNat, m := (a - a).msb, l := (a - a).getLsbD 0, z := (a - a) == 0#256 } &&& 8#32 == 0#32) = false := by
  have h1 : a - a = 0#256 := BitVec.sub_self a
  have h2 : ¬ (a.toNat < a.toNat) := Nat.lt_irrefl _
  simp [h1, h2, flagsToWord32]

theorem fi_const_18417 :
    (0x00004000#32 : Word32) + 0x000007F1#32 = 18417#32 := by
  bv_decide

theorem fi_insnCnt_eq (cnt n : Nat) :
    ((BitVec.ofNat 32 cnt + BitVec.ofNat 32 (n * 18417)) + 0x2F#32 + 0x17#32 + 0x18#32 + 0xFFFFFFC4#32) =
    BitVec.ofNat 32 (cnt + 34 + n * 18417) := by
  have h1 : ∀ x y : Word32,
      (x + y) + 0x2F#32 + 0x17#32 + 0x18#32 + 0xFFFFFFC4#32 = x + 34#32 + y := by
    intro x y; bv_decide
  rw [h1, ← BitVec.ofNat_add, ← BitVec.ofNat_add]

theorem bv32_add_const (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) :=
  (BitVec.ofNat_add a b).symm

/-- Extract the `blockIdx`-th 16-word big-endian SHA-256 block from two masked DMEM buffers. -/
def dmemBlockAt (dm : Dmem) (w0 w1 blockIdx : Nat) : Fin 16 → Word32 :=
  fun i => bswap32 (dm (w0 + 16 * blockIdx + i.val) ^^^ dm (w1 + 16 * blockIdx + i.val))

theorem windowAt_init_dmem (dm : Dmem) (w0 w1 blockIdx : Nat) :
    let blk := dmemBlockAt dm w0 w1 blockIdx
    WindowAt (bswap32Lanes (dmemReadWdr dm (w0 + 16 * blockIdx)))
             (bswap32Lanes (dmemReadWdr dm (w1 + 16 * blockIdx)))
             (bswap32Lanes (dmemReadWdr dm (w0 + 16 * blockIdx + 8)))
             (bswap32Lanes (dmemReadWdr dm (w1 + 16 * blockIdx + 8)))
             (buildSchedule blk) 0 := by
  dsimp only
  constructor
  · intro k hk _
    rw [← bswap32Lanes_xor, getLane32_bswap32Lanes _ k hk, getLane32_xor,
        getLane32_dmemReadWdr dm _ k hk, getLane32_dmemReadWdr dm _ k hk]
    simpa [dmemBlockAt] using (buildSchedule_init (dmemBlockAt dm w0 w1 blockIdx) k (by omega)).symm
  · intro k hk _
    rw [← bswap32Lanes_xor, getLane32_bswap32Lanes _ k hk, getLane32_xor,
        getLane32_dmemReadWdr dm _ k hk, getLane32_dmemReadWdr dm _ k hk]
    have h := (buildSchedule_init (dmemBlockAt dm w0 w1 blockIdx) (8 + k) (by omega)).symm
    simpa [dmemBlockAt, Nat.add_assoc] using h

/-- Fold SHA-256 rounds `start .. start + count - 1`. -/
def sha256RoundsFrom (blk : Fin 16 → Word32) (start count : Nat) (st : ShaState) : ShaState :=
  let w := buildSchedule blk
  (List.range count).foldl (fun cur i => sha256Round cur sha256K[start + i]! w[start + i]!) st

theorem sha256RoundsFrom_zero (blk : Fin 16 → Word32) (start : Nat) (st : ShaState) :
    sha256RoundsFrom blk start 0 st = st := rfl


theorem foldl_range_succ_left {α : Type} (f : α → Nat → α) (start count : Nat) (init : α) :
    (List.range (count + 1)).foldl (fun cur i => f cur (start + i)) init =
    (List.range count).foldl (fun cur i => f cur (start + 1 + i)) (f init start) := by
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.add_zero]
  congr 1
  funext cur i
  congr 1; omega

theorem sha256RoundsFrom_succ_left (blk : Fin 16 → Word32) (start count : Nat) (st : ShaState) :
    sha256RoundsFrom blk start (count + 1) st =
    sha256RoundsFrom blk (start + 1) count
      (sha256Round st sha256K[start]! (buildSchedule blk)[start]!) :=
  foldl_range_succ_left (fun cur idx => sha256Round cur sha256K[idx]! (buildSchedule blk)[idx]!) start count st

theorem sha256RoundsFrom_add (blk : Fin 16 → Word32) (start a b : Nat) (st : ShaState) :
    sha256RoundsFrom blk start (a + b) st =
    sha256RoundsFrom blk (start + a) b (sha256RoundsFrom blk start a st) := by
  induction a generalizing start st with
  | zero => simp [sha256RoundsFrom_zero]
  | succ m ih =>
    rw [show m + 1 + b = (m + b) + 1 by omega, sha256RoundsFrom_succ_left,
        sha256RoundsFrom_succ_left, ih (start + 1)]
    congr 1; omega

theorem sha256Compress_eq_roundsFrom (st : ShaState) (blk : Fin 16 → Word32) :
    sha256Compress st blk = addShaState st (sha256RoundsFrom blk 0 64 st) := by
  unfold sha256Compress sha256RoundsFrom
  simp only [Nat.zero_add]

-- ============================================================================
-- 1. Inner 8-round loop (`loopi 8, 111` at pc 526..636)
-- ============================================================================

def innerStepsPerRound (outer : Nat) : Nat := if outer < 6 then 308 else 219

theorem innerRoundSteps_eq_outer (outer j : Nat) (hj : j < 8) :
    innerRoundSteps (8 * outer + j) = innerStepsPerRound outer := by
  unfold innerRoundSteps innerStepsPerRound
  by_cases h : outer < 6
  · have hlt : 8 * outer + j < 48 := by omega
    simp [h, hlt]
  · have hge : ¬(8 * outer + j < 48) := by omega
    simp [h, hge]

theorem sha256_inner_loop_spec (o : Oracles) (blk : Fin 16 → Word32) (outer : Nat)
    (rest : List LoopFrame) (houter : outer < 8) :
    ∀ (k : Nat), 1 ≤ k → k ≤ 8 →
    ∀ (s : State) (st : ShaState),
    let j := 8 - k
    s.pc = 526 →
    s.halted = false → s.faulted = false →
    s.loopStack = { startPc := 526, endPc := 636, itersLeft := k } :: rest →
    s.wregs 20 = lane0Mask →
    s.wregs 31 = 0#256 →
    s.wregs 23 ^^^ s.wregs 13 = packShaState st →
    s.wregs 9 = s.wregs 10 →
    WindowAt (s.wregs 21) (s.wregs 11) (s.wregs 22) (s.wregs 12) (buildSchedule blk) (8 * outer + j) →
    KWindowAt (s.wregs 19) outer j →
    s.gprs 21 = 0x2F#32 →
    s.gprs 28 = BitVec.ofNat 32 (48 - (8 * outer + j)) →
    let s' := runN hkdfProg o (k * innerStepsPerRound outer) s
    s'.pc = 637 ∧
    s'.loopStack = rest ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + k * innerStepsPerRound outer ∧
    s'.wregs 31 = 0#256 ∧
    s'.wregs 20 = lane0Mask ∧
    s'.wregs 9 = s'.wregs 10 ∧
    (s'.wregs 23 ^^^ s'.wregs 13) = packShaState (sha256RoundsFrom blk (8 * outer + j) k st) ∧
    WindowAt (s'.wregs 21) (s'.wregs 11) (s'.wregs 22) (s'.wregs 12) (buildSchedule blk) (8 * (outer + 1)) ∧
    (∀ r : RegIdx, r ∈ [8, 20, 29, 30] → s'.wregs r = s.wregs r) ∧
    s'.gprs 28 = BitVec.ofNat 32 (48 - 8 * (outer + 1)) ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 20 → r ≠ 28 → s'.gprs r = s.gprs r) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hle s st
    dsimp only
    intro hpc hh hf hls hw20 hw31 hst hchk hwin hkwin hx21 hx28
    have hj : 8 - (m + 1) < 8 := by omega
    have hkeq : 8 - (8 - (m + 1)) = m + 1 := by omega
    have h1 := sha256_inner_round_spec o s blk st outer (8 - (m + 1)) rest houter hj
                 hpc hh hf (by rw [hls, hkeq]) hw20 hw31 hst hchk hwin hkwin hx21 hx28
    dsimp only at h1
    rw [innerRoundSteps_eq_outer outer (8 - (m + 1)) hj] at h1
    cases m with
    | zero =>
      -- Base case: k = 1, j = 7 (exits inner loop directly to pc 637!)
      rw [Nat.one_mul]
      rcases h1 with ⟨hpc1, hls1, hh1, hf1, hcs1, hdm1, hcnt1, hw31_1, hw20_1, hchk1, hst1, hwin1, _hk1, hpres1, hx28_1, hg1⟩
      have heq8 : 8 * outer + 7 + 1 = 8 * (outer + 1) := by omega
      rw [heq8] at hwin1 hx28_1
      refine ⟨by simpa using hpc1, by simpa using hls1, hh1, hf1, hcs1, hdm1, hcnt1, hw31_1, hw20_1, hchk1, ?_, hwin1, hpres1, hx28_1, hg1⟩
      rw [sha256RoundsFrom_succ_left, sha256RoundsFrom_zero]
      exact hst1
    | succ m' =>
      -- Inductive step: k = m' + 2, j < 7 -> jumps back to pc 526 with itersLeft = m' + 1
      have hmul : (m' + 2) * innerStepsPerRound outer = innerStepsPerRound outer + (m' + 1) * innerStepsPerRound outer := by
        rw [show m' + 2 = (m' + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hmul, runN_add]
      have hjlt7 : 8 - (m' + 2) < 7 := by omega
      simp only [hjlt7, ite_true] at h1
      rcases (⟨runN hkdfProg o (innerStepsPerRound outer) s, rfl⟩ : ∃ x, runN hkdfProg o (innerStepsPerRound outer) s = x) with ⟨s1, hs1_eq⟩
      rw [hs1_eq] at h1 ⊢
      rcases h1 with ⟨hpc1, hls1, hh1, hf1, hcs1, hdm1, hcnt1, hw31_1, hw20_1, hchk1, hst1, hwin1, hkwin1, hpres1, hx28_1, hg1⟩
      have hj_next : 8 - (m' + 2) + 1 = 8 - (m' + 1) := by omega
      have h8_next : 8 * outer + (8 - (m' + 2)) + 1 = 8 * outer + (8 - (m' + 1)) := by omega
      have hit_next : 8 - (8 - (m' + 2) + 1) = m' + 1 := by omega
      rw [hit_next] at hls1
      rw [hj_next] at hkwin1
      rw [h8_next] at hwin1 hx28_1
      have hrec := ih (by omega) (by omega) s1
        (sha256Round st sha256K[8 * outer + (8 - (m' + 2))]! (buildSchedule blk)[8 * outer + (8 - (m' + 2))]!)
        hpc1 hh1 hf1 hls1 hw20_1 hw31_1 hst1 hchk1 hwin1 hkwin1
        (by rw [hg1 21 (by decide) (by decide) (by decide), hx21]) hx28_1
      dsimp only at hrec
      rcases hrec with ⟨hpc2, hls2, hh2, hf2, hcs2, hdm2, hcnt2, hw31_2, hw20_2, hchk2, hst2, hwin2, hpres2, hx28_2, hg2⟩
      refine ⟨hpc2, hls2, hh2, hf2, by rw [hcs2, hcs1], by rw [hdm2, hdm1],
              by rw [hcnt2, hcnt1]; omega, hw31_2, hw20_2, hchk2, ?_, hwin2,
              fun r hr => by rw [hpres2 r hr, hpres1 r hr], hx28_2,
              fun r h7 h20 h28 => by rw [hg2 r h7 h20 h28, hg1 r h7 h20 h28]⟩
      rw [sha256RoundsFrom_succ_left]
      have hst_eq : 8 * outer + (8 - (m' + 2)) + 1 = 8 * outer + (8 - (m' + 1)) := by omega
      rw [hst_eq]
      exact hst2

-- ============================================================================
-- 2. Outer 8-iteration loop (`loopi 8, 114` at pc 524..637)
-- ============================================================================

def outerIterSteps (outer : Nat) : Nat := if outer < 6 then 2467 else 1755

theorem outerIterSteps_eq (outer : Nat) :
    outerIterSteps outer = 2 + 8 * innerStepsPerRound outer + 1 := by
  unfold outerIterSteps innerStepsPerRound; split <;> rfl

theorem sha256_outer_iter_spec (o : Oracles) (s : State)
    (blk : Fin 16 → Word32) (st : ShaState) (outer : Nat) (rest : List LoopFrame)
    (houter : outer < 8)
    (hdata : DataIntact s.dmem)
    (hpc : s.pc = 524)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : s.loopStack = { startPc := 524, endPc := 637, itersLeft := 8 - outer } :: rest)
    (hw20 : s.wregs 20 = lane0Mask)
    (hw31 : s.wregs 31 = 0#256)
    (hst : s.wregs 23 ^^^ s.wregs 13 = packShaState st)
    (hchk : s.wregs 9 = s.wregs 10)
    (hwin : WindowAt (s.wregs 21) (s.wregs 11) (s.wregs 22) (s.wregs 12) (buildSchedule blk) (8 * outer))
    (hx18 : s.gprs 18 = BitVec.ofNat 32 (4 * (word_sha256_K + 8 * outer)))
    (hx21 : s.gprs 21 = 0x2F#32)
    (hx22 : s.gprs 22 = 19#32)
    (hx28 : s.gprs 28 = BitVec.ofNat 32 (48 - 8 * outer)) :
    let s' := runN hkdfProg o (outerIterSteps outer) s
    s'.pc = (if outer < 7 then 524 else 638) ∧
    s'.loopStack = (if outer < 7 then { startPc := 524, endPc := 637, itersLeft := 8 - (outer + 1) } :: rest else rest) ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + outerIterSteps outer ∧
    s'.wregs 31 = 0#256 ∧
    s'.wregs 20 = lane0Mask ∧
    s'.wregs 9 = s'.wregs 10 ∧
    (s'.wregs 23 ^^^ s'.wregs 13) = packShaState (sha256RoundsFrom blk (8 * outer) 8 st) ∧
    WindowAt (s'.wregs 21) (s'.wregs 11) (s'.wregs 22) (s'.wregs 12) (buildSchedule blk) (8 * (outer + 1)) ∧
    (∀ r : RegIdx, r ∈ [8, 20, 29, 30] → s'.wregs r = s.wregs r) ∧
    s'.gprs 18 = BitVec.ofNat 32 (4 * (word_sha256_K + 8 * (outer + 1))) ∧
    s'.gprs 28 = BitVec.ofNat 32 (48 - 8 * (outer + 1)) ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 18 → r ≠ 20 → r ≠ 28 → s'.gprs r = s.gprs r) := by
  dsimp only
  rw [outerIterSteps_eq, runN_add (a := 2 + 8 * innerStepsPerRound outer), runN_add (a := 2)]
  -- Step 524 (`bn.lid x22, 0(x18++)`) + Step 525 (`loopi 8, 111`)
  have hls_out : LoopEndOutside s.loopStack 524 525 := by rw [hls]; simp [LoopEndOutside]
  have hpre :
      let s1 := runN hkdfProg o 2 s
      s1.pc = 526 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = s.callStack ∧
      s1.loopStack = { startPc := 526, endPc := 636, itersLeft := 8 } :: s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.insnCnt = s.insnCnt + 2 ∧
      s1.wregs 20 = lane0Mask ∧ s1.wregs 31 = 0#256 ∧
      s1.wregs 23 ^^^ s1.wregs 13 = packShaState st ∧
      s1.wregs 9 = s1.wregs 10 ∧
      WindowAt (s1.wregs 21) (s1.wregs 11) (s1.wregs 22) (s1.wregs 12) (buildSchedule blk) (8 * outer) ∧
      KWindowAt (s1.wregs 19) outer 0 ∧
      (∀ r : RegIdx, r ∈ [8, 20, 29, 30] → s1.wregs r = s.wregs r) ∧
      s1.gprs 18 = BitVec.ofNat 32 (4 * (word_sha256_K + 8 * (outer + 1))) ∧
      (∀ r : RegIdx, r ≠ 18 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_bnLid_incS hhalt hfault (by rw [hpc]; exact hkdfProg_524)
          (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls_out (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_loopi (hp := hkdfProg_525)]
    · dsimp only [runN, advanceMai]
      have hidx : (⟨(s.gprs 22).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 19 := by
        apply Fin.ext; rw [hx22]; decide
      have haddr : addrOffset (s.gprs 18) 0 / 4 = word_sha256_K + 8 * outer := by
        unfold addrOffset; rw [hx18]; simp only [show BitVec.ofInt 32 0 = 0#32 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]
        unfold word_sha256_K; omega
      rw [hidx, haddr]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              by simp [setW, hw20], by simp [setW, hw31], by simp [setW, hst], by simp [setW, hchk],
              by simp [setW]; exact hwin, ?_, ?_, ?_, fun r hr => by simp [setX, hr]⟩
      · intro k hk
        simp only [setW_self, getLane32_dmemReadWdr s.dmem (word_sha256_K + 8 * outer) k (by omega), Nat.add_zero]
        have := dataIntact_sha256_K hdata (8 * outer + k) (by omega)
        simpa [Nat.add_assoc] using this
      · intro r hr
        have hne : r ≠ 19 := by intro h; subst h; simp at hr
        rw [setW_ne _ _ _ _ hne]
      · simp only [setX_ne_zero_self (r := 18) (h := by decide), hx18]
        have h32 : (32#32 : Word32) = BitVec.ofNat 32 32 := rfl
        rw [h32, bv32_add_const]
        congr 1; try omega
    · rfl
    · rfl
    · decide
    · dsimp only; exact loopEndNe_of_outside hls_out (by decide) (by decide)
    · decide
  rcases (⟨runN hkdfProg o 2 s, rfl⟩ : ∃ x, runN hkdfProg o 2 s = x) with ⟨s1, hs1_eq⟩
  rw [hs1_eq] at hpre ⊢
  rcases hpre with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hcnt1, hw20_1, hw31_1, hst1, hchk1, hwin1, hkwin1, hpres1, hx18_1, hg1⟩

  -- Run 8 inner rounds
  have hinner := sha256_inner_loop_spec o blk outer s.loopStack houter 8 (by omega) (by omega) s1 st
    hpc1 hh1 hf1 hls1 hw20_1 hw31_1 hst1 hchk1 hwin1 hkwin1
    (by rw [hg1 21 (by decide), hx21]) (by rw [hg1 28 (by decide), hx28]; simp)
  rcases (⟨runN hkdfProg o (8 * innerStepsPerRound outer) s1, rfl⟩ : ∃ x, runN hkdfProg o (8 * innerStepsPerRound outer) s1 = x) with ⟨s2, hs2_eq⟩
  rw [hs2_eq] at hinner ⊢
  rcases hinner with ⟨hpc2, hls2, hh2, hf2, hcs2, hdm2, hcnt2, hw31_2, hw20_2, hchk2, hst2, hwin2, hpres2, hx28_2, hg2⟩

  -- Final outer loop-end step (`pc 637`: nop)
  have hls2' : s2.loopStack = { startPc := 524, endPc := 637, itersLeft := 8 - outer } :: rest := by
    rw [hls2, hls]
  by_cases ho7 : outer < 7
  · rw [runN_succ, step_nop_loopEnd_gt1 hh2 hf2 (by rw [hpc2]; exact hkdfProg_637) hls2' hpc2 (by dsimp; omega)]
    dsimp only [runN, advanceMai]
    have hiters : 8 - outer - 1 = 8 - (outer + 1) := by omega
    refine ⟨by simp [ho7], by simp [ho7, hiters], rfl, rfl, by rw [hcs2, hcs1], by rw [hdm2, hdm1],
            by rw [hcnt2, hcnt1]; omega,
            hw31_2, hw20_2, hchk2, hst2, hwin2,
            fun r hr => by rw [hpres2 r hr, hpres1 r hr],
            by rw [hg2 18 (by decide) (by decide) (by decide), hx18_1],
            hx28_2,
            fun r h7 h18 h20 h28 => by rw [hg2 r h7 h20 h28, hg1 r h18]⟩
  · rw [runN_succ, step_nop_loopEnd_eq1 hh2 hf2 (by rw [hpc2]; exact hkdfProg_637) hls2' hpc2 (by dsimp; omega)]
    dsimp only [runN, advanceMai]
    refine ⟨by simp [ho7, hpc2], by simp [ho7], rfl, rfl, by rw [hcs2, hcs1], by rw [hdm2, hdm1],
            by rw [hcnt2, hcnt1]; omega,
            hw31_2, hw20_2, hchk2, hst2, hwin2,
            fun r hr => by rw [hpres2 r hr, hpres1 r hr],
            by rw [hg2 18 (by decide) (by decide) (by decide), hx18_1],
            hx28_2,
            fun r h7 h18 h20 h28 => by rw [hg2 r h7 h20 h28, hg1 r h18]⟩

def outerRemSteps (k : Nat) : Nat :=
  (List.range k).foldl (fun acc i => acc + outerIterSteps (8 - k + i)) 0

theorem outerRemSteps_8 : outerRemSteps 8 = 18312 := rfl

theorem outerRemSteps_succ (m : Nat) (hm : m < 8) :
    outerRemSteps (m + 1) = outerIterSteps (8 - (m + 1)) + outerRemSteps m := by
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => omega

theorem sha256_outer_loop_spec (o : Oracles) (blk : Fin 16 → Word32) (rest : List LoopFrame) :
    ∀ (k : Nat), 1 ≤ k → k ≤ 8 →
    ∀ (s : State) (st : ShaState),
    let outer := 8 - k
    DataIntact s.dmem →
    s.pc = 524 →
    s.halted = false → s.faulted = false →
    s.loopStack = { startPc := 524, endPc := 637, itersLeft := k } :: rest →
    s.wregs 20 = lane0Mask →
    s.wregs 31 = 0#256 →
    s.wregs 23 ^^^ s.wregs 13 = packShaState st →
    s.wregs 9 = s.wregs 10 →
    WindowAt (s.wregs 21) (s.wregs 11) (s.wregs 22) (s.wregs 12) (buildSchedule blk) (8 * outer) →
    s.gprs 18 = BitVec.ofNat 32 (4 * (word_sha256_K + 8 * outer)) →
    s.gprs 21 = 0x2F#32 →
    s.gprs 22 = 19#32 →
    s.gprs 28 = BitVec.ofNat 32 (48 - 8 * outer) →
    let s' := runN hkdfProg o (outerRemSteps k) s
    s'.pc = 638 ∧
    s'.loopStack = rest ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + outerRemSteps k ∧
    s'.wregs 31 = 0#256 ∧
    s'.wregs 20 = lane0Mask ∧
    s'.wregs 9 = s'.wregs 10 ∧
    (s'.wregs 23 ^^^ s'.wregs 13) = packShaState (sha256RoundsFrom blk (8 * outer) (8 * k) st) ∧
    (∀ r : RegIdx, r ∈ [8, 20, 29, 30] → s'.wregs r = s.wregs r) ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 18 → r ≠ 20 → r ≠ 28 → s'.gprs r = s.gprs r) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hle s st
    dsimp only
    intro hdata hpc hh hf hls hw20 hw31 hst hchk hwin hx18 hx21 hx22 hx28
    have houter : 8 - (m + 1) < 8 := by omega
    have hkeq : 8 - (8 - (m + 1)) = m + 1 := by omega
    have h1 := sha256_outer_iter_spec o s blk st (8 - (m + 1)) rest houter hdata
                 hpc hh hf (by rw [hls, hkeq]) hw20 hw31 hst hchk hwin hx18 hx21 hx22 hx28
    dsimp only at h1
    cases m with
    | zero =>
      have hr1 : outerRemSteps 1 = outerIterSteps 7 := rfl
      have h87 : 8 - (0 + 1) = 7 := rfl
      rw [h87] at h1
      rw [show outerRemSteps (0 + 1) = outerIterSteps 7 from hr1]
      rcases (⟨runN hkdfProg o (outerIterSteps 7) s, rfl⟩ : ∃ x, runN hkdfProg o (outerIterSteps 7) s = x) with ⟨s1, hs1_eq⟩
      rw [hs1_eq] at h1 ⊢
      rcases h1 with ⟨hpc1, hls1, hh1, hf1, hcs1, hdm1, hcnt1, hw31_1, hw20_1, hchk1, hst1, _hwin1, hpres1, _hx18, _hx28, hg1⟩
      refine ⟨by simpa using hpc1, by simpa using hls1, hh1, hf1, hcs1, hdm1, hcnt1,
              hw31_1, hw20_1, hchk1, ?_, hpres1, hg1⟩
      rw [show 8 * 1 = 8 from rfl]; exact hst1
    | succ m' =>
      rw [outerRemSteps_succ (m' + 1) (by omega), runN_add]
      have ho7 : 8 - (m' + 2) < 7 := by omega
      simp only [ho7, ite_true] at h1
      rcases (⟨runN hkdfProg o (outerIterSteps (8 - (m' + 2))) s, rfl⟩ : ∃ x, runN hkdfProg o (outerIterSteps (8 - (m' + 2))) s = x) with ⟨s1, hs1_eq⟩
      rw [hs1_eq] at h1 ⊢
      rcases h1 with ⟨hpc1, hls1, hh1, hf1, hcs1, hdm1, hcnt1, hw31_1, hw20_1, hchk1, hst1, hwin1, hpres1, hx18_1, hx28_1, hg1⟩
      have hnext : 8 - (m' + 2) + 1 = 8 - (m' + 1) := by omega
      have hit : 8 - (8 - (m' + 2) + 1) = m' + 1 := by omega
      rw [hit] at hls1
      rw [hnext] at hwin1 hx18_1 hx28_1
      have hrec := ih (by omega) (by omega) s1 (sha256RoundsFrom blk (8 * (8 - (m' + 2))) 8 st)
        (by rw [hdm1]; exact hdata) hpc1 hh1 hf1 hls1 hw20_1 hw31_1 hst1 hchk1 hwin1 hx18_1
        (by rw [hg1 21 (by decide) (by decide) (by decide) (by decide), hx21])
        (by rw [hg1 22 (by decide) (by decide) (by decide) (by decide), hx22])
        hx28_1
      dsimp only at hrec
      rcases hrec with ⟨hpc2, hls2, hh2, hf2, hcs2, hdm2, hcnt2, hw31_2, hw20_2, hchk2, hst2, hpres2, hg2⟩
      refine ⟨hpc2, hls2, hh2, hf2, by rw [hcs2, hcs1], by rw [hdm2, hdm1],
              by rw [hcnt2, hcnt1]; omega, hw31_2, hw20_2, hchk2, ?_,
              fun r hr => by rw [hpres2 r hr, hpres1 r hr],
              fun r h7 h18 h20 h28 => by rw [hg2 r h7 h18 h20 h28, hg1 r h7 h18 h20 h28]⟩
      have heq1 : 8 * (m' + 2) = 8 + 8 * (m' + 1) := by omega
      have heq2 : 8 * (8 - (m' + 2)) + 8 = 8 * (8 - (m' + 1)) := by omega
      rw [heq1, sha256RoundsFrom_add, heq2]
      exact hst2

-- ============================================================================
-- 3. `sha256_process_block_masked` (pc 516..648, exact 18,353 instructions)
-- ============================================================================

private theorem proc_prologue (o : Oracles) (s : State)
    (blk : Fin 16 → Word32) (initSt : ShaState)
    (hpc : s.pc = 516) (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 417 648)
    (hw20 : s.wregs 20 = lane0Mask)
    (hst : s.wregs 30 ^^^ s.wregs 29 = packShaState initSt)
    (hchk : s.wregs 9 = s.wregs 10)
    (hwin : WindowAt (s.wregs 21) (s.wregs 11) (s.wregs 22) (s.wregs 12) (buildSchedule blk) 0) :
    let s1 := runN hkdfProg o 8 s
    s1.pc = 524 ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧
    s1.loopStack = { startPc := 524, endPc := 637, itersLeft := 8 } :: s.loopStack ∧
    s1.dmem = s.dmem ∧ s1.insnCnt = s.insnCnt + 8 ∧
    s1.wregs 20 = lane0Mask ∧ s1.wregs 31 = 0#256 ∧
    s1.wregs 23 ^^^ s1.wregs 13 = packShaState initSt ∧
    s1.wregs 9 = s1.wregs 10 ∧
    WindowAt (s1.wregs 21) (s1.wregs 11) (s1.wregs 22) (s1.wregs 12) (buildSchedule blk) 0 ∧
    (∀ r : RegIdx, r ∈ [8, 20, 29, 30] → s1.wregs r = s.wregs r) ∧
    s1.gprs 18 = BitVec.ofNat 32 (4 * (word_sha256_K + 8 * 0)) ∧
    s1.gprs 22 = 19#32 ∧ s1.gprs 28 = BitVec.ofNat 32 48 ∧
    (∀ r : RegIdx, r ≠ 18 → r ≠ 22 → r ≠ 28 → s1.gprs r = s.gprs r) := by
  dsimp only
  rw [runN_succ, step_bnMov hhalt hfault (by rw [hpc]; exact hkdfProg_516)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  sstep step_bnXor hkdfProg_517 hls
  sstep step_bnMov hkdfProg_518 hls
  rw [runN_succ, step_lui (hp := hkdfProg_519)]
  rotate_left; rfl; rfl; decide; decide; dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_520)]
  rotate_left; rfl; rfl; decide; decide; decide; dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_521)]
  rotate_left; rfl; rfl; decide; decide; decide; dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_522)]
  rotate_left; rfl; rfl; decide; decide; decide; dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_loopi (hp := hkdfProg_523)]
  rotate_left; rfl; rfl; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)); decide
  dsimp only [runN, advanceMai]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          by simp [setW, hw20], by simp [setW], by simp [setW, hst], by simp [setW, hchk],
          by simp [setW]; exact hwin, ?_,
          by simp [setX, word_sha256_K], by simp [setX], by simp [setX],
          fun r h18 h22 h28 => by simp [setX, h18, h22, h28]⟩
  intro r hr
  have hne : r ≠ 13 ∧ r ≠ 23 ∧ r ≠ 31 :=
    ⟨by intro h; subst h; simp at hr, by intro h; subst h; simp at hr, by intro h; subst h; simp at hr⟩
  simp only [setW_ne _ _ _ _ hne.1, setW_ne _ _ _ _ hne.2.1, setW_ne _ _ _ _ hne.2.2]

private theorem proc_epilogueA (o : Oracles) (s2 : State)
    (initSt finSt : ShaState)
    (hpc2 : s2.pc = 638) (hh2 : s2.halted = false) (hf2 : s2.faulted = false)
    (hls2 : LoopEndOutside s2.loopStack 417 648)
    (hinit : s2.wregs 30 ^^^ s2.wregs 29 = packShaState initSt)
    (hfin : s2.wregs 23 ^^^ s2.wregs 13 = packShaState finSt)
    (hchk2 : s2.wregs 9 = s2.wregs 10) (hw20_2 : s2.wregs 20 = lane0Mask) :
    let s3 := runN hkdfProg o 6 s2
    s3.pc = pc_sec_add_start ∧ s3.halted = false ∧ s3.faulted = false ∧
    s3.callStack = 644 :: s2.callStack ∧ s3.loopStack = s2.loopStack ∧
    s3.dmem = s2.dmem ∧ s3.gprs = s2.gprs ∧ s3.insnCnt = s2.insnCnt + 6 ∧
    vecAdd32 (s3.wregs 0 ^^^ s3.wregs 1) (s3.wregs 2 ^^^ s3.wregs 3) =
      packShaState (addShaState initSt finSt) ∧
    s3.wregs 9 = s3.wregs 10 ∧ s3.wregs 20 = lane0Mask ∧ s3.wregs 8 = s2.wregs 8 := by
  dsimp only
  rw [runN_succ, step_bnMov hh2 hf2 (by rw [hpc2]; exact hkdfProg_638)
        (loopEndNe_of_outside hls2 (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
  dsimp only [advanceMai]; rw [hpc2]; simp only [Nat.reduceAdd]
  sstep step_bnMov hkdfProg_639 hls2
  sstep step_bnXor hkdfProg_640 hls2
  sstep step_bnMov hkdfProg_641 hls2
  sstep step_bnMov hkdfProg_642 hls2
  rw [runN_succ, step_jal_call (hp := hkdfProg_643)]
  · dsimp only [runN, advanceMai]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, ?_,
            by simp [setW, hchk2], by simp [setW, hw20_2], by simp [setW]⟩
    simp only [setW, ite_true, ite_false,
      show ¬((0 : RegIdx) = 3) by decide, show ¬((0 : RegIdx) = 1) by decide,
      show ¬((0 : RegIdx) = 31) by decide, show ¬((0 : RegIdx) = 2) by decide,
      show ¬((1 : RegIdx) = 3) by decide, show ¬((2 : RegIdx) = 3) by decide,
      show ¬((2 : RegIdx) = 1) by decide, show ¬((2 : RegIdx) = 31) by decide,
      show ¬((29 : RegIdx) = 31) by decide, show ¬((29 : RegIdx) = 2) by decide,
      show ¬((29 : RegIdx) = 0) by decide, show ¬((23 : RegIdx) = 0) by decide,
      show ¬((13 : RegIdx) = 1) by decide, show ¬((13 : RegIdx) = 31) by decide,
      show ¬((13 : RegIdx) = 2) by decide, show ¬((13 : RegIdx) = 0) by decide,
      hinit, hfin, vecAdd32_packShaState]
  · rfl
  · rfl
  · dsimp only; decide
  · dsimp only; exact loopEndNe_of_outside hls2 (by decide) (by decide)

private theorem proc_step644 (o : Oracles) (s4 : State)
    (hpc4 : s4.pc = 644) (hh4 : s4.halted = false) (hf4 : s4.faulted = false)
    (hls4 : LoopEndOutside s4.loopStack 417 648)
    (hbusy4 : s4.mai.busyCycles = 13) :
    let s5 := runN hkdfProg o 1 s4
    s5.pc = pc_sec_add_finish ∧ s5.halted = false ∧ s5.faulted = false ∧
    s5.callStack = 645 :: s4.callStack ∧ s5.loopStack = s4.loopStack ∧
    s5.dmem = s4.dmem ∧ s5.gprs = s4.gprs ∧ s5.wregs = s4.wregs ∧
    s5.insnCnt = s4.insnCnt + 1 ∧
    s5.mai.resS0 = s4.mai.resS0 ∧ s5.mai.resS1 = s4.mai.resS1 ∧ s5.mai.busyCycles = 11 := by
  dsimp only
  rw [runN_succ, step_jal_call hh4 hf4 (by rw [hpc4]; exact hkdfProg_644) (by rw [hpc4]; decide)
        (loopEndNe_of_outside hls4 (by rw [hpc4]; decide) (by rw [hpc4]; decide))]
  dsimp only [runN, advanceMai]
  exact ⟨rfl, rfl, rfl, by rw [hpc4], rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hbusy4]⟩

private theorem proc_epilogueB (o : Oracles) (s6 : State) (retPc : Nat) (cs : List Nat)
    (hpc6 : s6.pc = 645) (hh6 : s6.halted = false) (hf6 : s6.faulted = false)
    (hcs6 : s6.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls6 : LoopEndOutside s6.loopStack 417 648) :
    let s' := runN hkdfProg o 4 s6
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s6.loopStack ∧
    s'.dmem = s6.dmem ∧ s'.gprs = s6.gprs ∧ s'.insnCnt = s6.insnCnt + 4 ∧
    s'.wregs 31 = 0#256 ∧ s'.wregs 20 = s6.wregs 20 ∧ s'.wregs 8 = s6.wregs 8 ∧
    s'.wregs 9 = s6.wregs 9 ∧ s'.wregs 10 = s6.wregs 10 ∧
    s'.wregs 30 = s6.wregs 0 ∧ s'.wregs 29 = s6.wregs 1 := by
  dsimp only
  rw [runN_succ, step_bnMov hh6 hf6 (by rw [hpc6]; exact hkdfProg_645)
        (loopEndNe_of_outside hls6 (by rw [hpc6]; decide) (by rw [hpc6]; decide))]
  dsimp only [advanceMai]; rw [hpc6]; simp only [Nat.reduceAdd]
  sstep step_bnXor hkdfProg_646 hls6
  sstep step_bnMov hkdfProg_647 hls6
  rw [runN_succ, step_ret (hp := hkdfProg_648)]
  · dsimp only [runN, advanceMai]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega,
            by simp [setW], by simp [setW], by simp [setW], by simp [setW], by simp [setW],
            by simp [setW], by simp [setW]⟩
  · rfl
  · rfl
  · exact hcs6
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls6 (by decide) (by decide)

theorem sha256_process_block_masked_spec (o : Oracles) (s : State)
    (blk : Fin 16 → Word32) (initSt : ShaState) (retPc : Nat) (cs : List Nat)
    (hdata : DataIntact s.dmem)
    (hpc : s.pc = pc_sha256_process_block_masked)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 417 648)
    (hw20 : s.wregs 20 = lane0Mask)
    (hst : s.wregs 30 ^^^ s.wregs 29 = packShaState initSt)
    (hchk : s.wregs 9 = s.wregs 10)
    (hwin : WindowAt (s.wregs 21) (s.wregs 11) (s.wregs 22) (s.wregs 12) (buildSchedule blk) 0)
    (hx21 : s.gprs 21 = 0x2F#32) :
    let s' := runN hkdfProg o 18353 s
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + 18353 ∧
    s'.wregs 31 = 0#256 ∧
    s'.wregs 20 = lane0Mask ∧
    s'.wregs 8 = s.wregs 8 ∧
    s'.wregs 9 = s'.wregs 10 ∧
    (s'.wregs 30 ^^^ s'.wregs 29) = packShaState (sha256Compress initSt blk) ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 18 → r ≠ 20 → r ≠ 22 → r ≠ 28 → s'.gprs r = s.gprs r) := by
  have hls_sub : ∀ a b, 417 ≤ a → b ≤ 648 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  have hsplit : (18353 : Nat) = 8 + 18312 + 6 + 6 + 1 + 16 + 4 := by omega
  dsimp only
  rw [hsplit,
      runN_add (a := 8 + 18312 + 6 + 6 + 1 + 16),
      runN_add (a := 8 + 18312 + 6 + 6 + 1),
      runN_add (a := 8 + 18312 + 6 + 6),
      runN_add (a := 8 + 18312 + 6),
      runN_add (a := 8 + 18312),
      runN_add (a := 8)]
  have h1 := proc_prologue o s blk initSt hpc hhalt hfault hls hw20 hst hchk hwin
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hcnt1, hw20_1, hw31_1, hst1, hchk1, hwin1, hpres1, hx18_1, hx22_1, hx28_1, hg1⟩
  have h2 := sha256_outer_loop_spec o blk s.loopStack 8 (by omega) (by omega) (runN hkdfProg o 8 s) initSt
    (by rw [hdm1]; exact hdata) hpc1 hh1 hf1 hls1 hw20_1 hw31_1 hst1 hchk1 hwin1 hx18_1
    (by rw [hg1 21 (by decide) (by decide) (by decide), hx21]) hx22_1 hx28_1
  dsimp only at h2
  rw [outerRemSteps_8] at h2
  rcases (⟨runN hkdfProg o 18312 (runN hkdfProg o 8 s), rfl⟩ : ∃ x, runN hkdfProg o 18312 (runN hkdfProg o 8 s) = x) with ⟨s2, hs2_eq⟩
  rw [hs2_eq] at h2 ⊢
  rcases h2 with ⟨hpc2, hls2, hh2, hf2, hcs2, hdm2, hcnt2, _hw31_2, hw20_2, hchk2, hst2, hpres2, hg2⟩
  have hst2' : s2.wregs 23 ^^^ s2.wregs 13 = packShaState (sha256RoundsFrom blk 0 64 initSt) := by
    rw [show 8 * (8 - 8) = 0 from rfl, show 8 * 8 = 64 from rfl] at hst2; exact hst2
  have h3 := proc_epilogueA o s2 initSt (sha256RoundsFrom blk 0 64 initSt)
    hpc2 hh2 hf2 (by rw [hls2]; exact hls)
    (by rw [hpres2 30 (by decide), hpres1 30 (by decide), hpres2 29 (by decide), hpres1 29 (by decide), hst])
    hst2' hchk2 hw20_2
  dsimp only at h3
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hg3, hcnt3, hsum3, hchk3, hw20_3, hw8_3⟩
  have h4 := sec_add_start_spec o _ 644 (retPc :: cs) hpc3 hh3 hf3
    (by rw [hcs3, hcs2, hcs1, hcs]) (by decide)
    (by rw [hls3, hls2]; exact hls_sub 417 422 (by decide) (by decide))
    (by rw [hg3, hg2 21 (by decide) (by decide) (by decide) (by decide), hg1 21 (by decide) (by decide) (by decide), hx21])
  dsimp only at h4
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, hg4, hw4, hcnt4, hres0_4, hres1_4, hbusy4, _⟩
  have h5 := proc_step644 o _ hpc4 hh4 hf4 (by rw [hls4, hls3, hls2]; exact hls) hbusy4
  dsimp only at h5
  rcases h5 with ⟨hpc5, hh5, hf5, hcs5, hls5, hdm5, hg5, hw5, hcnt5, hres0_5, hres1_5, hbusy5⟩
  have h6 := sec_add_finish_spec o _ 645 (retPc :: cs) hpc5 hh5 hf5
    (by rw [hcs5, hcs4]) (by decide)
    (by rw [hls5, hls4, hls3, hls2]; exact hls_sub 423 429 (by decide) (by decide))
  have hwait6 : 7 + 3 * secAddWaitIters (runN hkdfProg o 1 (runN hkdfProg o 6 (runN hkdfProg o 6 s2))).mai.busyCycles = 16 := by
    rw [hbusy5]; decide
  rw [hwait6] at h6; dsimp only at h6
  rcases h6 with ⟨hpc6, hh6, hf6, hcs6, hls6, hdm6, hcnt6, _hmai6, hw0_6, hw1_6, _hw31_6, hwf6, hgf6⟩
  have h7 := proc_epilogueB o _ retPc cs hpc6 hh6 hf6 hcs6 hret (by rw [hls6, hls5, hls4, hls3, hls2]; exact hls)
  dsimp only at h7
  rcases h7 with ⟨hpc7, hh7, hf7, hcs7, hls7, hdm7, hg7, hcnt7, hw31_7, hw20_7, hw8_7, hw9_7, hw10_7, hw30_7, hw29_7⟩
  refine ⟨hpc7, hh7, hf7, hcs7,
          by rw [hls7, hls6, hls5, hls4, hls3, hls2],
          by rw [hdm7, hdm6, hdm5, hdm4, hdm3, hdm2, hdm1],
          by omega,
          hw31_7,
          by rw [hw20_7, hwf6 20 (by decide) (by decide) (by decide), hw5, hw4, hw20_3],
          by rw [hw8_7, hwf6 8 (by decide) (by decide) (by decide), hw5, hw4, hw8_3, hpres2 8 (by decide), hpres1 8 (by decide)],
          by rw [hw9_7, hw10_7, hwf6 9 (by decide) (by decide) (by decide), hwf6 10 (by decide) (by decide) (by decide), hw5, hw4, hchk3],
          ?_, ?_⟩
  · rw [hw30_7, hw29_7, hw0_6, hw1_6, hres0_5, hres1_5, hres0_4, hres1_4,
        BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, hsum3, sha256Compress_eq_roundsFrom]
  · intro r h7 h18 h20 h22 h28
    rw [hg7, hgf6 r h20, hg5, hg4, hg3, hg2 r h7 h18 h20 h28, hg1 r h18 h22 h28]

-- ============================================================================
-- 4. Multi-block `sha256_masked` (pc 340..398, exact 45 + numBlocks * 18,417 insns)
-- ============================================================================

/-- Helper: 1 iteration of `loopi 2, 3` (pc 365..367 or 370..372, 14 insns per WDR). -/
private theorem load_bswap_2wdr_s0 (o : Oracles) (s : State) (wBase : Nat)
    (hwBase : wBase < 516)
    (hpc : s.pc = 363)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 363 367)
    (hw8 : s.wregs 8 = bswap32MaskVal)
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * wBase))
    (hx23 : s.gprs 23 = 23#32) (hx6 : s.gprs 6 = 24#32) :
    let s' := runN hkdfProg o 30 s
    s'.pc = 368 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.insnCnt = s.insnCnt + 30 ∧
    s'.wregs 21 = bswap32Lanes (dmemReadWdr s.dmem wBase) ∧
    s'.wregs 22 = bswap32Lanes (dmemReadWdr s.dmem (wBase + 8)) ∧
    (∀ r : RegIdx, r ∈ [8, 9, 10, 20, 29, 30] → s'.wregs r = s.wregs r) ∧
    s'.gprs 10 = BitVec.ofNat 32 (4 * (wBase + 16)) ∧
    (∀ r : RegIdx, r ≠ 5 → r ≠ 10 → s'.gprs r = s.gprs r) := by
  have hsplit : (30 : Nat) = 2 + 2 + 11 + 1 + 2 + 11 + 1 := rfl
  dsimp only
  rw [hsplit,
      runN_add (a := 2 + 2 + 11 + 1 + 2 + 11),
      runN_add (a := 2 + 2 + 11 + 1 + 2),
      runN_add (a := 2 + 2 + 11 + 1),
      runN_add (a := 2 + 2 + 11),
      runN_add (a := 2 + 2),
      runN_add (a := 2)]
  -- 363: addi x5, x0, 21; 364: loopi 2, 3
  have h0 :
      let s0 := runN hkdfProg o 2 s
      s0.pc = 365 ∧ s0.halted = false ∧ s0.faulted = false ∧
      s0.callStack = s.callStack ∧
      s0.loopStack = { startPc := 365, endPc := 367, itersLeft := 2 } :: s.loopStack ∧
      s0.dmem = s.dmem ∧ s0.wregs = s.wregs ∧ s0.insnCnt = s.insnCnt + 2 ∧
      s0.gprs 5 = 21#32 ∧ (∀ r : RegIdx, r ≠ 5 → s0.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_addi_reg hhalt hfault (by rw [hpc]; exact hkdfProg_363) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_loopi (hp := hkdfProg_364)]
    · dsimp only [runN, advanceMai]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [setX], fun r hr => by simp [setX, hr]⟩
    · rfl
    · rfl
    · decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    · decide
  rcases (⟨runN hkdfProg o 2 s, rfl⟩ : ∃ x, runN hkdfProg o 2 s = x) with ⟨s0, hs0_eq⟩
  rw [hs0_eq] at h0 ⊢
  rcases h0 with ⟨hpc0, hh0, hf0, hcs0, hls0, hdm0, hw0, hcnt0, hx5_0, hg0⟩
  -- Iter 1 pre: 365 bn.lid x23, 0(x10++); 366 jal x1, 400
  have hls0_out : LoopEndOutside s0.loopStack 365 366 := by rw [hls0]; simp [LoopEndOutside]
  have h1a :
      let s1a := runN hkdfProg o 2 s0
      s1a.pc = pc_bswap32_w23 ∧ s1a.halted = false ∧ s1a.faulted = false ∧
      s1a.callStack = 367 :: s.callStack ∧ s1a.loopStack = s0.loopStack ∧
      s1a.dmem = s.dmem ∧ s1a.insnCnt = s.insnCnt + 4 ∧
      s1a.wregs 23 = dmemReadWdr s.dmem wBase ∧
      (∀ r : RegIdx, r ≠ 23 → s1a.wregs r = s.wregs r) ∧
      s1a.gprs 10 = BitVec.ofNat 32 (4 * (wBase + 8)) ∧
      (∀ r : RegIdx, r ≠ 10 → s1a.gprs r = s0.gprs r) := by
    dsimp only
    rw [runN_succ, step_bnLid_incS hh0 hf0 (by rw [hpc0]; exact hkdfProg_365) (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls0_out (by rw [hpc0]; decide) (by rw [hpc0]; decide))]
    dsimp only [advanceMai]; rw [hpc0]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_366)]
    · dsimp only [runN, advanceMai]
      have hidx : (⟨(s0.gprs 23).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 23 := by
        apply Fin.ext; rw [hg0 23 (by decide), hx23]; decide
      have haddr : addrOffset (s0.gprs 10) 0 / 4 = wBase := by
        unfold addrOffset; rw [hg0 10 (by decide), hx10]; simp only [show BitVec.ofInt 32 0 = 0#32 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]; omega
      rw [hidx, haddr, hdm0, hw0]
      refine ⟨rfl, rfl, rfl, by rw [hcs0], rfl, rfl, by try omega, by simp [setW],
              fun r hr => by simp [setW, hr], ?_, fun r hr => by simp [setX, hr]⟩
      simp only [setX_ne_zero_self (r := 10) (h := by decide), hg0 10 (by decide), hx10]
      rw [show (32#32 : Word32) = BitVec.ofNat 32 32 from rfl, bv32_add_const]; congr 1; try omega
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls0_out (by decide) (by decide)
  rcases (⟨runN hkdfProg o 2 s0, rfl⟩ : ∃ x, runN hkdfProg o 2 s0 = x) with ⟨s1a, hs1a_eq⟩
  rw [hs1a_eq] at h1a ⊢
  rcases h1a with ⟨hpc1a, hh1a, hf1a, hcs1a, hls1a, hdm1a, hcnt1a, hw23_1a, hwf1a, hx10_1a, hg1a⟩
  -- Iter 1 bswap32_w23 (11 insns)
  have h1b := bswap32_w23_spec o s1a 367 s.callStack hpc1a hh1a hf1a hcs1a (by decide)
                (by rw [hls1a, hls0]; simp [LoopEndOutside]) (by rw [hwf1a 8 (by decide), hw8])
  dsimp only at h1b
  rcases (⟨runN hkdfProg o 11 s1a, rfl⟩ : ∃ x, runN hkdfProg o 11 s1a = x) with ⟨s1b, hs1b_eq⟩
  rw [hs1b_eq] at h1b ⊢
  rcases h1b with ⟨hpc1b, hh1b, hf1b, hcs1b, hls1b, hdm1b, hg1b, hcnt1b, _hmai1b, hw24_1b, hwf1b⟩
  -- Iter 1 end: 367 bn.movr x5++, x6 (gt1 -> pc 365)
  have h1c :
      let s1c := runN hkdfProg o 1 s1b
      s1c.pc = 365 ∧ s1c.halted = false ∧ s1c.faulted = false ∧
      s1c.callStack = s.callStack ∧
      s1c.loopStack = { startPc := 365, endPc := 367, itersLeft := 1 } :: s.loopStack ∧
      s1c.dmem = s.dmem ∧ s1c.insnCnt = s.insnCnt + 16 ∧
      s1c.wregs 21 = bswap32Lanes (dmemReadWdr s.dmem wBase) ∧
      (∀ r : RegIdx, r ∈ [8, 9, 10, 20, 29, 30] → s1c.wregs r = s.wregs r) ∧
      s1c.gprs 5 = 22#32 ∧ s1c.gprs 10 = BitVec.ofNat 32 (4 * (wBase + 8)) ∧
      (∀ r : RegIdx, r ≠ 5 → r ≠ 10 → s1c.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_bnMovr_incD_loopEnd_gt1 hh1b hf1b (by rw [hpc1b]; exact hkdfProg_367)
          (by decide) (by decide) (by decide) (by decide) (by rw [hls1b, hls1a, hls0]) hpc1b (by decide)]
    dsimp only [runN, advanceMai]
    have hd : (⟨(s1b.gprs 5).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 21 := by
      apply Fin.ext; rw [hg1b, hg1a 5 (by decide), hx5_0]; decide
    have hs : (⟨(s1b.gprs 6).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 24 := by
      apply Fin.ext; rw [hg1b, hg1a 6 (by decide), hg0 6 (by decide), hx6]; decide
    rw [hd, hs]
    refine ⟨rfl, rfl, rfl, hcs1b, rfl, by rw [hdm1b, hdm1a], by rw [hcnt1b, hcnt1a]; try omega,
            by simp [setW, hw24_1b, hw23_1a], ?_,
            by simp [setX, hg1b, hg1a 5 (by decide), hx5_0],
            by simp [setX, hg1b, hx10_1a],
            fun r h5 h10 => by simp [setX, h5, hg1b, hg1a r h10, hg0 r h5]⟩
    intro r hr
    have hne : r ≠ 21 ∧ r ≠ 23 ∧ r ≠ 24 ∧ r ≠ 25 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    rw [setW_ne _ _ _ _ hne.1, hwf1b r hne.2.1 hne.2.2.1 hne.2.2.2, hwf1a r hne.2.1]
  rcases (⟨runN hkdfProg o 1 s1b, rfl⟩ : ∃ x, runN hkdfProg o 1 s1b = x) with ⟨s1c, hs1c_eq⟩
  rw [hs1c_eq] at h1c ⊢
  rcases h1c with ⟨hpc1c, hh1c, hf1c, hcs1c, hls1c, hdm1c, hcnt1c, hw21_1c, hpres1c, hx5_1c, hx10_1c, hg1c⟩

  -- Iter 2 pre: 365 bn.lid x23, 0(x10++); 366 jal x1, 400
  have hls1c_out : LoopEndOutside s1c.loopStack 365 366 := by rw [hls1c]; simp [LoopEndOutside]
  have h2a :
      let s2a := runN hkdfProg o 2 s1c
      s2a.pc = pc_bswap32_w23 ∧ s2a.halted = false ∧ s2a.faulted = false ∧
      s2a.callStack = 367 :: s.callStack ∧ s2a.loopStack = s1c.loopStack ∧
      s2a.dmem = s.dmem ∧ s2a.insnCnt = s.insnCnt + 18 ∧
      s2a.wregs 23 = dmemReadWdr s.dmem (wBase + 8) ∧
      (∀ r : RegIdx, r ≠ 23 → s2a.wregs r = s1c.wregs r) ∧
      s2a.gprs 10 = BitVec.ofNat 32 (4 * (wBase + 16)) ∧
      (∀ r : RegIdx, r ≠ 10 → s2a.gprs r = s1c.gprs r) := by
    dsimp only
    rw [runN_succ, step_bnLid_incS hh1c hf1c (by rw [hpc1c]; exact hkdfProg_365) (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls1c_out (by rw [hpc1c]; decide) (by rw [hpc1c]; decide))]
    dsimp only [advanceMai]; rw [hpc1c]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_366)]
    · dsimp only [runN, advanceMai]
      have hidx : (⟨(s1c.gprs 23).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 23 := by
        apply Fin.ext; rw [hg1c 23 (by decide) (by decide), hx23]; decide
      have haddr : addrOffset (s1c.gprs 10) 0 / 4 = wBase + 8 := by
        unfold addrOffset; rw [hx10_1c]; simp only [show BitVec.ofInt 32 0 = 0#32 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]; omega
      rw [hidx, haddr, hdm1c]
      refine ⟨rfl, rfl, rfl, by rw [hcs1c], rfl, rfl, by try omega, by simp [setW],
              fun r hr => by simp [setW, hr], ?_, fun r hr => by simp [setX, hr]⟩
      simp only [setX_ne_zero_self (r := 10) (h := by decide), hx10_1c]
      rw [show (32#32 : Word32) = BitVec.ofNat 32 32 from rfl, bv32_add_const]; congr 1; try omega
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls1c_out (by decide) (by decide)
  rcases (⟨runN hkdfProg o 2 s1c, rfl⟩ : ∃ x, runN hkdfProg o 2 s1c = x) with ⟨s2a, hs2a_eq⟩
  rw [hs2a_eq] at h2a ⊢
  rcases h2a with ⟨hpc2a, hh2a, hf2a, hcs2a, hls2a, hdm2a, hcnt2a, hw23_2a, hwf2a, hx10_2a, hg2a⟩
  -- Iter 2 bswap32_w23 (11 insns)
  have h2b := bswap32_w23_spec o s2a 367 s.callStack hpc2a hh2a hf2a hcs2a (by decide)
                (by rw [hls2a, hls1c]; simp [LoopEndOutside])
                (by rw [hwf2a 8 (by decide), hpres1c 8 (by decide), hw8])
  dsimp only at h2b
  rcases (⟨runN hkdfProg o 11 s2a, rfl⟩ : ∃ x, runN hkdfProg o 11 s2a = x) with ⟨s2b, hs2b_eq⟩
  rw [hs2b_eq] at h2b ⊢
  rcases h2b with ⟨hpc2b, hh2b, hf2b, hcs2b, hls2b, hdm2b, hg2b, hcnt2b, _hmai2b, hw24_2b, hwf2b⟩
  -- Iter 2 end: 367 bn.movr x5++, x6 (eq1 -> pc 368)
  rw [runN_succ, step_bnMovr_incD_loopEnd_eq1 hh2b hf2b (by rw [hpc2b]; exact hkdfProg_367)
        (by decide) (by decide) (by decide) (by decide) (by rw [hls2b, hls2a, hls1c]) hpc2b rfl]
  dsimp only [runN, advanceMai]
  have hd : (⟨(s2b.gprs 5).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 22 := by
    apply Fin.ext; rw [hg2b, hg2a 5 (by decide), hx5_1c]; decide
  have hs : (⟨(s2b.gprs 6).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 24 := by
    apply Fin.ext; rw [hg2b, hg2a 6 (by decide), hg1c 6 (by decide) (by decide), hx6]; decide
  rw [hd, hs]
  refine ⟨by rw [hpc2b], rfl, rfl, hcs2b, rfl, by rw [hdm2b, hdm2a], by rw [hcnt2b, hcnt2a]; try omega,
          by simp [setW, hwf2b 21 (by decide) (by decide) (by decide), hwf2a 21 (by decide), hw21_1c],
          by simp [setW, hw24_2b, hw23_2a], ?_,
          by simp [setX, hg2b, hx10_2a],
          fun r h5 h10 => by simp [setX, h5, hg2b, hg2a r h10, hg1c r h5 h10]⟩
  intro r hr
  have hne : r ≠ 22 ∧ r ≠ 23 ∧ r ≠ 24 ∧ r ≠ 25 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
  rw [setW_ne _ _ _ _ hne.1, hwf2b r hne.2.1 hne.2.2.1 hne.2.2.2, hwf2a r hne.2.1, hpres1c r hr]

private theorem load_bswap_2wdr_s1 (o : Oracles) (s : State) (wBase : Nat)
    (hwBase : wBase < 516)
    (hpc : s.pc = 368)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 368 372)
    (hw8 : s.wregs 8 = bswap32MaskVal)
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * wBase))
    (hx23 : s.gprs 23 = 23#32) (hx6 : s.gprs 6 = 24#32) :
    let s' := runN hkdfProg o 30 s
    s'.pc = 373 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧ s'.insnCnt = s.insnCnt + 30 ∧
    s'.wregs 11 = bswap32Lanes (dmemReadWdr s.dmem wBase) ∧
    s'.wregs 12 = bswap32Lanes (dmemReadWdr s.dmem (wBase + 8)) ∧
    (∀ r : RegIdx, r ∈ [8, 9, 10, 20, 21, 22, 29, 30] → s'.wregs r = s.wregs r) ∧
    s'.gprs 11 = BitVec.ofNat 32 (4 * (wBase + 16)) ∧
    (∀ r : RegIdx, r ≠ 5 → r ≠ 11 → s'.gprs r = s.gprs r) := by
  have hsplit : (30 : Nat) = 2 + 2 + 11 + 1 + 2 + 11 + 1 := rfl
  dsimp only
  rw [hsplit,
      runN_add (a := 2 + 2 + 11 + 1 + 2 + 11),
      runN_add (a := 2 + 2 + 11 + 1 + 2),
      runN_add (a := 2 + 2 + 11 + 1),
      runN_add (a := 2 + 2 + 11),
      runN_add (a := 2 + 2),
      runN_add (a := 2)]
  -- 368: addi x5, x0, 11; 369: loopi 2, 3
  have h0 :
      let s0 := runN hkdfProg o 2 s
      s0.pc = 370 ∧ s0.halted = false ∧ s0.faulted = false ∧
      s0.callStack = s.callStack ∧
      s0.loopStack = { startPc := 370, endPc := 372, itersLeft := 2 } :: s.loopStack ∧
      s0.dmem = s.dmem ∧ s0.wregs = s.wregs ∧ s0.insnCnt = s.insnCnt + 2 ∧
      s0.gprs 5 = 11#32 ∧ (∀ r : RegIdx, r ≠ 5 → s0.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_addi_reg hhalt hfault (by rw [hpc]; exact hkdfProg_368) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_loopi (hp := hkdfProg_369)]
    · dsimp only [runN, advanceMai]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [setX], fun r hr => by simp [setX, hr]⟩
    · rfl
    · rfl
    · decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    · decide
  rcases (⟨runN hkdfProg o 2 s, rfl⟩ : ∃ x, runN hkdfProg o 2 s = x) with ⟨s0, hs0_eq⟩
  rw [hs0_eq] at h0 ⊢
  rcases h0 with ⟨hpc0, hh0, hf0, hcs0, hls0, hdm0, hw0, hcnt0, hx5_0, hg0⟩
  have hls0_out : LoopEndOutside s0.loopStack 370 371 := by rw [hls0]; simp [LoopEndOutside]
  have h1a :
      let s1a := runN hkdfProg o 2 s0
      s1a.pc = pc_bswap32_w23 ∧ s1a.halted = false ∧ s1a.faulted = false ∧
      s1a.callStack = 372 :: s.callStack ∧ s1a.loopStack = s0.loopStack ∧
      s1a.dmem = s.dmem ∧ s1a.insnCnt = s.insnCnt + 4 ∧
      s1a.wregs 23 = dmemReadWdr s.dmem wBase ∧
      (∀ r : RegIdx, r ≠ 23 → s1a.wregs r = s.wregs r) ∧
      s1a.gprs 11 = BitVec.ofNat 32 (4 * (wBase + 8)) ∧
      (∀ r : RegIdx, r ≠ 11 → s1a.gprs r = s0.gprs r) := by
    dsimp only
    rw [runN_succ, step_bnLid_incS hh0 hf0 (by rw [hpc0]; exact hkdfProg_370) (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls0_out (by rw [hpc0]; decide) (by rw [hpc0]; decide))]
    dsimp only [advanceMai]; rw [hpc0]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_371)]
    · dsimp only [runN, advanceMai]
      have hidx : (⟨(s0.gprs 23).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 23 := by
        apply Fin.ext; rw [hg0 23 (by decide), hx23]; decide
      have haddr : addrOffset (s0.gprs 11) 0 / 4 = wBase := by
        unfold addrOffset; rw [hg0 11 (by decide), hx11]; simp only [show BitVec.ofInt 32 0 = 0#32 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]; omega
      rw [hidx, haddr, hdm0, hw0]
      refine ⟨rfl, rfl, rfl, by rw [hcs0], rfl, rfl, by try omega, by simp [setW],
              fun r hr => by simp [setW, hr], ?_, fun r hr => by simp [setX, hr]⟩
      simp only [setX_ne_zero_self (r := 11) (h := by decide), hg0 11 (by decide), hx11]
      rw [show (32#32 : Word32) = BitVec.ofNat 32 32 from rfl, bv32_add_const]; congr 1; try omega
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls0_out (by decide) (by decide)
  rcases (⟨runN hkdfProg o 2 s0, rfl⟩ : ∃ x, runN hkdfProg o 2 s0 = x) with ⟨s1a, hs1a_eq⟩
  rw [hs1a_eq] at h1a ⊢
  rcases h1a with ⟨hpc1a, hh1a, hf1a, hcs1a, hls1a, hdm1a, hcnt1a, hw23_1a, hwf1a, hx11_1a, hg1a⟩
  have h1b := bswap32_w23_spec o s1a 372 s.callStack hpc1a hh1a hf1a hcs1a (by decide)
                (by rw [hls1a, hls0]; simp [LoopEndOutside]) (by rw [hwf1a 8 (by decide), hw8])
  dsimp only at h1b
  rcases (⟨runN hkdfProg o 11 s1a, rfl⟩ : ∃ x, runN hkdfProg o 11 s1a = x) with ⟨s1b, hs1b_eq⟩
  rw [hs1b_eq] at h1b ⊢
  rcases h1b with ⟨hpc1b, hh1b, hf1b, hcs1b, hls1b, hdm1b, hg1b, hcnt1b, _hmai1b, hw24_1b, hwf1b⟩
  have h1c :
      let s1c := runN hkdfProg o 1 s1b
      s1c.pc = 370 ∧ s1c.halted = false ∧ s1c.faulted = false ∧
      s1c.callStack = s.callStack ∧
      s1c.loopStack = { startPc := 370, endPc := 372, itersLeft := 1 } :: s.loopStack ∧
      s1c.dmem = s.dmem ∧ s1c.insnCnt = s.insnCnt + 16 ∧
      s1c.wregs 11 = bswap32Lanes (dmemReadWdr s.dmem wBase) ∧
      (∀ r : RegIdx, r ∈ [8, 9, 10, 20, 21, 22, 29, 30] → s1c.wregs r = s.wregs r) ∧
      s1c.gprs 5 = 12#32 ∧ s1c.gprs 11 = BitVec.ofNat 32 (4 * (wBase + 8)) ∧
      (∀ r : RegIdx, r ≠ 5 → r ≠ 11 → s1c.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_bnMovr_incD_loopEnd_gt1 hh1b hf1b (by rw [hpc1b]; exact hkdfProg_372)
          (by decide) (by decide) (by decide) (by decide) (by rw [hls1b, hls1a, hls0]) hpc1b (by decide)]
    dsimp only [runN, advanceMai]
    have hd : (⟨(s1b.gprs 5).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 11 := by
      apply Fin.ext; rw [hg1b, hg1a 5 (by decide), hx5_0]; decide
    have hs : (⟨(s1b.gprs 6).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 24 := by
      apply Fin.ext; rw [hg1b, hg1a 6 (by decide), hg0 6 (by decide), hx6]; decide
    rw [hd, hs]
    refine ⟨rfl, rfl, rfl, hcs1b, rfl, by rw [hdm1b, hdm1a], by rw [hcnt1b, hcnt1a]; try omega,
            by simp [setW, hw24_1b, hw23_1a], ?_,
            by simp [setX, hg1b, hg1a 5 (by decide), hx5_0],
            by simp [setX, hg1b, hx11_1a],
            fun r h5 h11 => by simp [setX, h5, hg1b, hg1a r h11, hg0 r h5]⟩
    intro r hr
    have hne : r ≠ 11 ∧ r ≠ 23 ∧ r ≠ 24 ∧ r ≠ 25 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    rw [setW_ne _ _ _ _ hne.1, hwf1b r hne.2.1 hne.2.2.1 hne.2.2.2, hwf1a r hne.2.1]
  rcases (⟨runN hkdfProg o 1 s1b, rfl⟩ : ∃ x, runN hkdfProg o 1 s1b = x) with ⟨s1c, hs1c_eq⟩
  rw [hs1c_eq] at h1c ⊢
  rcases h1c with ⟨hpc1c, hh1c, hf1c, hcs1c, hls1c, hdm1c, hcnt1c, hw11_1c, hpres1c, hx5_1c, hx11_1c, hg1c⟩

  have hls1c_out : LoopEndOutside s1c.loopStack 370 371 := by rw [hls1c]; simp [LoopEndOutside]
  have h2a :
      let s2a := runN hkdfProg o 2 s1c
      s2a.pc = pc_bswap32_w23 ∧ s2a.halted = false ∧ s2a.faulted = false ∧
      s2a.callStack = 372 :: s.callStack ∧ s2a.loopStack = s1c.loopStack ∧
      s2a.dmem = s.dmem ∧ s2a.insnCnt = s.insnCnt + 18 ∧
      s2a.wregs 23 = dmemReadWdr s.dmem (wBase + 8) ∧
      (∀ r : RegIdx, r ≠ 23 → s2a.wregs r = s1c.wregs r) ∧
      s2a.gprs 11 = BitVec.ofNat 32 (4 * (wBase + 16)) ∧
      (∀ r : RegIdx, r ≠ 11 → s2a.gprs r = s1c.gprs r) := by
    dsimp only
    rw [runN_succ, step_bnLid_incS hh1c hf1c (by rw [hpc1c]; exact hkdfProg_370) (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls1c_out (by rw [hpc1c]; decide) (by rw [hpc1c]; decide))]
    dsimp only [advanceMai]; rw [hpc1c]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_371)]
    · dsimp only [runN, advanceMai]
      have hidx : (⟨(s1c.gprs 23).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 23 := by
        apply Fin.ext; rw [hg1c 23 (by decide) (by decide), hx23]; decide
      have haddr : addrOffset (s1c.gprs 11) 0 / 4 = wBase + 8 := by
        unfold addrOffset; rw [hx11_1c]; simp only [show BitVec.ofInt 32 0 = 0#32 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]; omega
      rw [hidx, haddr, hdm1c]
      refine ⟨rfl, rfl, rfl, by rw [hcs1c], rfl, rfl, by try omega, by simp [setW],
              fun r hr => by simp [setW, hr], ?_, fun r hr => by simp [setX, hr]⟩
      simp only [setX_ne_zero_self (r := 11) (h := by decide), hx11_1c]
      rw [show (32#32 : Word32) = BitVec.ofNat 32 32 from rfl, bv32_add_const]; congr 1; try omega
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls1c_out (by decide) (by decide)
  rcases (⟨runN hkdfProg o 2 s1c, rfl⟩ : ∃ x, runN hkdfProg o 2 s1c = x) with ⟨s2a, hs2a_eq⟩
  rw [hs2a_eq] at h2a ⊢
  rcases h2a with ⟨hpc2a, hh2a, hf2a, hcs2a, hls2a, hdm2a, hcnt2a, hw23_2a, hwf2a, hx11_2a, hg2a⟩
  have h2b := bswap32_w23_spec o s2a 372 s.callStack hpc2a hh2a hf2a hcs2a (by decide)
                (by rw [hls2a, hls1c]; simp [LoopEndOutside])
                (by rw [hwf2a 8 (by decide), hpres1c 8 (by decide), hw8])
  dsimp only at h2b
  rcases (⟨runN hkdfProg o 11 s2a, rfl⟩ : ∃ x, runN hkdfProg o 11 s2a = x) with ⟨s2b, hs2b_eq⟩
  rw [hs2b_eq] at h2b ⊢
  rcases h2b with ⟨hpc2b, hh2b, hf2b, hcs2b, hls2b, hdm2b, hg2b, hcnt2b, _hmai2b, hw24_2b, hwf2b⟩
  rw [runN_succ, step_bnMovr_incD_loopEnd_eq1 hh2b hf2b (by rw [hpc2b]; exact hkdfProg_372)
        (by decide) (by decide) (by decide) (by decide) (by rw [hls2b, hls2a, hls1c]) hpc2b rfl]
  dsimp only [runN, advanceMai]
  have hd : (⟨(s2b.gprs 5).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 12 := by
    apply Fin.ext; rw [hg2b, hg2a 5 (by decide), hx5_1c]; decide
  have hs : (⟨(s2b.gprs 6).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 24 := by
    apply Fin.ext; rw [hg2b, hg2a 6 (by decide), hg1c 6 (by decide) (by decide), hx6]; decide
  rw [hd, hs]
  refine ⟨by rw [hpc2b], rfl, rfl, hcs2b, rfl, by rw [hdm2b, hdm2a], by rw [hcnt2b, hcnt2a]; try omega,
          by simp [setW, hwf2b 11 (by decide) (by decide) (by decide), hwf2a 11 (by decide), hw11_1c],
          by simp [setW, hw24_2b, hw23_2a], ?_,
          by simp [setX, hg2b, hx11_2a],
          fun r h5 h11 => by simp [setX, h5, hg2b, hg2a r h11, hg1c r h5 h11]⟩
  intro r hr
  have hne : r ≠ 12 ∧ r ≠ 23 ∧ r ≠ 24 ∧ r ≠ 25 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
  rw [setW_ne _ _ _ _ hne.1, hwf2b r hne.2.1 hne.2.2.1 hne.2.2.2, hwf2a r hne.2.1, hpres1c r hr]

/-- Fold `sha256Compress` over `count` DMEM blocks starting at `startIdx`. -/
def sha256DmemBlocks (dm : Dmem) (w0 w1 startIdx count : Nat) (st : ShaState) : ShaState :=
  (List.range count).foldl (fun cur i => sha256Compress cur (dmemBlockAt dm w0 w1 (startIdx + i))) st

theorem sha256DmemBlocks_zero (dm : Dmem) (w0 w1 startIdx : Nat) (st : ShaState) :
    sha256DmemBlocks dm w0 w1 startIdx 0 st = st := rfl

theorem sha256DmemBlocks_succ_left (dm : Dmem) (w0 w1 startIdx count : Nat) (st : ShaState) :
    sha256DmemBlocks dm w0 w1 startIdx (count + 1) st =
    sha256DmemBlocks dm w0 w1 (startIdx + 1) count
      (sha256Compress st (dmemBlockAt dm w0 w1 startIdx)) :=
  foldl_range_succ_left (fun cur idx => sha256Compress cur (dmemBlockAt dm w0 w1 idx)) startIdx count st

private theorem block_call_prep (o : Oracles) (s2 : State)
    (hpc2 : s2.pc = 373) (hh2 : s2.halted = false) (hf2 : s2.faulted = false)
    (hls2 : LoopEndOutside s2.loopStack 373 374) :
    let s3 := runN hkdfProg o 2 s2
    s3.pc = pc_sha256_process_block_masked ∧ s3.halted = false ∧ s3.faulted = false ∧
    s3.callStack = 375 :: s2.callStack ∧ s3.loopStack = s2.loopStack ∧
    s3.dmem = s2.dmem ∧ s3.gprs = s2.gprs ∧ s3.insnCnt = s2.insnCnt + 2 ∧
    (∀ r : RegIdx, r ≠ 24 → s3.wregs r = s2.wregs r) := by
  dsimp only
  rw [runN_succ, step_bnWsrr_urnd hh2 hf2 (by rw [hpc2]; exact hkdfProg_373)
        (loopEndNe_of_outside hls2 (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
  dsimp only [advanceMai]; rw [hpc2]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_jal_call (hp := hkdfProg_374)]
  · dsimp only [runN, advanceMai]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, fun r hr => by simp [setW, hr]⟩
  · rfl
  · rfl
  · dsimp only; decide
  · dsimp only; exact loopEndNe_of_outside hls2 (by decide) (by decide)

private theorem block_loop_end (o : Oracles) (s4 : State) (m : Nat) (rest : List LoopFrame)
    (hpc4 : s4.pc = 375) (hh4 : s4.halted = false) (hf4 : s4.faulted = false)
    (hls4 : s4.loopStack = { startPc := 363, endPc := 375, itersLeft := m + 1 } :: rest) :
    let sB := runN hkdfProg o 1 s4
    sB.pc = (if m > 0 then 363 else 376) ∧
    sB.loopStack = (if m > 0 then { startPc := 363, endPc := 375, itersLeft := m } :: rest else rest) ∧
    sB.halted = false ∧ sB.faulted = false ∧
    sB.callStack = s4.callStack ∧ sB.dmem = s4.dmem ∧ sB.gprs = s4.gprs ∧ sB.wregs = s4.wregs ∧
    sB.insnCnt = s4.insnCnt + 1 := by
  dsimp only
  cases m with
  | zero =>
    rw [runN_succ, step_nop_loopEnd_eq1 hh4 hf4 (by rw [hpc4]; exact hkdfProg_375) hls4 hpc4 rfl]
    dsimp only [runN, advanceMai]
    exact ⟨by simp [hpc4], by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ m' =>
    rw [runN_succ, step_nop_loopEnd_gt1 hh4 hf4 (by rw [hpc4]; exact hkdfProg_375) hls4 hpc4 (by dsimp; omega)]
    dsimp only [runN, advanceMai]
    exact ⟨by simp, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sha256_one_block_spec (o : Oracles) (s : State) (w0 w1 idx m : Nat) (st : ShaState) (rest : List LoopFrame)
    (hb0 : w0 + 16 * (idx + 1) < 516) (hb1 : w1 + 16 * (idx + 1) < 516)
    (hdata : DataIntact s.dmem)
    (hpc : s.pc = 363) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 363, endPc := 375, itersLeft := m + 1 } :: rest)
    (hw8 : s.wregs 8 = bswap32MaskVal) (hw20 : s.wregs 20 = lane0Mask)
    (hst : s.wregs 30 ^^^ s.wregs 29 = packShaState st) (hchk : s.wregs 9 = s.wregs 10)
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * (w0 + 16 * idx)))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * (w1 + 16 * idx)))
    (hx21 : s.gprs 21 = 0x2F#32) (hx23 : s.gprs 23 = 23#32) (hx6 : s.gprs 6 = 24#32) :
    let sB := runN hkdfProg o 18416 s
    sB.pc = (if m > 0 then 363 else 376) ∧
    sB.loopStack = (if m > 0 then { startPc := 363, endPc := 375, itersLeft := m } :: rest else rest) ∧
    sB.halted = false ∧ sB.faulted = false ∧
    sB.callStack = s.callStack ∧ sB.dmem = s.dmem ∧
    sB.insnCnt = s.insnCnt + 18416 ∧
    sB.wregs 8 = bswap32MaskVal ∧ sB.wregs 20 = lane0Mask ∧
    sB.wregs 9 = sB.wregs 10 ∧
    (sB.wregs 30 ^^^ sB.wregs 29) = packShaState (sha256Compress st (dmemBlockAt s.dmem w0 w1 idx)) ∧
    sB.gprs 10 = BitVec.ofNat 32 (4 * (w0 + 16 * (idx + 1))) ∧
    sB.gprs 11 = BitVec.ofNat 32 (4 * (w1 + 16 * (idx + 1))) ∧
    (∀ r : RegIdx, r ∈ [6, 14, 21, 23, 24, 25, 26, 27, 29, 30] → sB.gprs r = s.gprs r) := by
  have hsp : (18416 : Nat) = 30 + 30 + 2 + 18353 + 1 := by omega
  dsimp only
  rw [hsp, runN_add (a := 30 + 30 + 2 + 18353), runN_add (a := 30 + 30 + 2),
      runN_add (a := 30 + 30), runN_add (a := 30)]
  have hl_s0 := load_bswap_2wdr_s0 o s (w0 + 16 * idx) (by omega) hpc hh hf
    (by rw [hls]; simp [LoopEndOutside]) hw8 hx10 hx23 hx6
  dsimp only at hl_s0
  rcases hl_s0 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hcnt1, hw21_1, hw22_1, hpres1, hx10_1, hg1⟩
  have hl_s1 := load_bswap_2wdr_s1 o _ (w1 + 16 * idx) (by omega) hpc1 hh1 hf1
    (by rw [hls1, hls]; simp [LoopEndOutside])
    (by rw [hpres1 8 (by decide), hw8])
    (by rw [hg1 11 (by decide) (by decide), hx11])
    (by rw [hg1 23 (by decide) (by decide), hx23])
    (by rw [hg1 6 (by decide) (by decide), hx6])
  dsimp only at hl_s1
  rcases hl_s1 with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hcnt2, hw11_2, hw12_2, hpres2, hx11_2, hg2⟩
  have h3 := block_call_prep o _ hpc2 hh2 hf2 (by rw [hls2, hls1, hls]; simp [LoopEndOutside])
  dsimp only at h3
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hg3, hcnt3, hwf3⟩
  have hwin3 : WindowAt ((runN hkdfProg o 2 (runN hkdfProg o 30 (runN hkdfProg o 30 s))).wregs 21)
      ((runN hkdfProg o 2 (runN hkdfProg o 30 (runN hkdfProg o 30 s))).wregs 11)
      ((runN hkdfProg o 2 (runN hkdfProg o 30 (runN hkdfProg o 30 s))).wregs 22)
      ((runN hkdfProg o 2 (runN hkdfProg o 30 (runN hkdfProg o 30 s))).wregs 12)
      (buildSchedule (dmemBlockAt s.dmem w0 w1 idx)) 0 := by
    rw [hwf3 21 (by decide), hwf3 11 (by decide), hwf3 22 (by decide), hwf3 12 (by decide),
        hpres2 21 (by decide), hpres2 22 (by decide), hw21_1, hw22_1, hw11_2, hw12_2, hdm1]
    exact windowAt_init_dmem s.dmem w0 w1 idx
  have h4 := sha256_process_block_masked_spec o _ (dmemBlockAt s.dmem w0 w1 idx) st 375 s.callStack
    (by rw [hdm3, hdm2, hdm1]; exact hdata) hpc3 hh3 hf3 (by rw [hcs3, hcs2, hcs1]) (by decide)
    (by rw [hls3, hls2, hls1, hls]; simp [LoopEndOutside])
    (by rw [hwf3 20 (by decide), hpres2 20 (by decide), hpres1 20 (by decide), hw20])
    (by rw [hwf3 30 (by decide), hwf3 29 (by decide), hpres2 30 (by decide), hpres2 29 (by decide), hpres1 30 (by decide), hpres1 29 (by decide), hst])
    (by rw [hwf3 9 (by decide), hwf3 10 (by decide), hpres2 9 (by decide), hpres2 10 (by decide), hpres1 9 (by decide), hpres1 10 (by decide), hchk])
    hwin3
    (by rw [hg3, hg2 21 (by decide) (by decide), hg1 21 (by decide) (by decide), hx21])
  dsimp only at h4
  rcases (⟨runN hkdfProg o 18353 (runN hkdfProg o 2 (runN hkdfProg o 30 (runN hkdfProg o 30 s))), rfl⟩ :
          ∃ x, runN hkdfProg o 18353 (runN hkdfProg o 2 (runN hkdfProg o 30 (runN hkdfProg o 30 s))) = x) with ⟨s4, hs4_eq⟩
  rw [hs4_eq] at h4 ⊢
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, hcnt4, _hw31_4, hw20_4, hw8_4, hchk4, hst4, hg4⟩
  have h5 := block_loop_end o s4 m rest hpc4 hh4 hf4 (by rw [hls4, hls3, hls2, hls1, hls])
  dsimp only at h5
  rcases h5 with ⟨hpc5, hls5, hh5, hf5, hcs5, hdm5, hg5, hw5, hcnt5⟩
  refine ⟨hpc5, hls5, hh5, hf5,
          by rw [hcs5, hcs4],
          by rw [hdm5, hdm4, hdm3, hdm2, hdm1],
          by omega,
          by rw [hw5, hw8_4, hwf3 8 (by decide), hpres2 8 (by decide), hpres1 8 (by decide), hw8],
          by rw [hw5, hw20_4],
          by rw [hw5, hchk4],
          by rw [hw5, hst4],
          ?_, ?_, ?_⟩
  · rw [hg5, hg4 10 (by decide) (by decide) (by decide) (by decide) (by decide), hg3, hg2 10 (by decide) (by decide), hx10_1]; congr 1
  · rw [hg5, hg4 11 (by decide) (by decide) (by decide) (by decide) (by decide), hg3, hx11_2]; congr 1
  · intro r hr
    have hne : r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 18 ∧ r ≠ 20 ∧ r ≠ 22 ∧ r ≠ 28 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    rw [hg5, hg4 r hne.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2,
        hg3, hg2 r hne.1 hne.2.2.2.1, hg1 r hne.1 hne.2.2.1]

/-- Induction over `k` remaining blocks of `loop x30, 13` (pc 363..375, 18,416 insns/block). -/
theorem sha256_block_loop_spec (o : Oracles) (w0 w1 : Nat) (rest : List LoopFrame) :
    ∀ (k : Nat), 1 ≤ k →
    ∀ (s : State) (st : ShaState) (idx : Nat),
    w0 + 16 * (idx + k) < 516 → w1 + 16 * (idx + k) < 516 →
    DataIntact s.dmem →
    s.pc = 363 →
    s.halted = false → s.faulted = false →
    s.loopStack = { startPc := 363, endPc := 375, itersLeft := k } :: rest →
    s.wregs 8 = bswap32MaskVal →
    s.wregs 20 = lane0Mask →
    s.wregs 30 ^^^ s.wregs 29 = packShaState st →
    s.wregs 9 = s.wregs 10 →
    s.gprs 10 = BitVec.ofNat 32 (4 * (w0 + 16 * idx)) →
    s.gprs 11 = BitVec.ofNat 32 (4 * (w1 + 16 * idx)) →
    s.gprs 21 = 0x2F#32 → s.gprs 23 = 23#32 → s.gprs 6 = 24#32 →
    let s' := runN hkdfProg o (k * 18416) s
    s'.pc = 376 ∧ s'.loopStack = rest ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.dmem = s.dmem ∧
    s'.insnCnt = s.insnCnt + k * 18416 ∧
    s'.wregs 9 = s'.wregs 10 ∧
    (s'.wregs 30 ^^^ s'.wregs 29) = packShaState (sha256DmemBlocks s.dmem w0 w1 idx k st) ∧
    (∀ r : RegIdx, r ∈ [6, 14, 21, 23, 24, 25, 26, 27, 29, 30] → s'.gprs r = s.gprs r) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ s st idx hb0 hb1 hdata hpc hh hf hls hw8 hw20 hst hchk hx10 hx11 hx21 hx23 hx6
    have h1block := sha256_one_block_spec o s w0 w1 idx m st rest (by omega) (by omega) hdata
      hpc hh hf hls hw8 hw20 hst hchk hx10 hx11 hx21 hx23 hx6
    dsimp only at h1block
    cases m with
    | zero =>
      dsimp only
      rw [show (0 + 1) * 18416 = 18416 by omega]
      rcases h1block with ⟨hpcB, hlsB, hhB, hfB, hcsB, hdmB, hcntB, _hw8B, _hw20B, hchkB, hstB, _hx10B, _hx11B, hgB⟩
      refine ⟨by simpa using hpcB, by simpa using hlsB, hhB, hfB, hcsB, hdmB, hcntB, hchkB, ?_, hgB⟩
      rw [sha256DmemBlocks_succ_left, sha256DmemBlocks_zero]; exact hstB
    | succ m' =>
      have hmul : (m' + 2) * 18416 = 18416 + (m' + 1) * 18416 := by
        rw [show m' + 2 = (m' + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      dsimp only
      rw [hmul, runN_add]
      have hgt : m' + 1 > 0 := by omega
      simp only [hgt, ite_true] at h1block
      rcases h1block with ⟨hpcB, hlsB, hhB, hfB, hcsB, hdmB, hcntB, hw8B, hw20B, hchkB, hstB, hx10B, hx11B, hgB⟩
      have hrec := ih (by omega) (runN hkdfProg o 18416 s) (sha256Compress st (dmemBlockAt s.dmem w0 w1 idx)) (idx + 1)
        (by omega) (by omega) (by rw [hdmB]; exact hdata) hpcB hhB hfB hlsB hw8B hw20B hstB hchkB
        hx10B hx11B (by rw [hgB 21 (by decide), hx21]) (by rw [hgB 23 (by decide), hx23]) (by rw [hgB 6 (by decide), hx6])
      dsimp only at hrec
      rcases hrec with ⟨hpc2, hls2, hh2, hf2, hcs2, hdm2, hcnt2, hchk2, hst2, hg2⟩
      refine ⟨hpc2, hls2, hh2, hf2, by rw [hcs2, hcsB], by rw [hdm2, hdmB],
              by rw [hcnt2, hcntB]; omega, hchk2, ?_, fun r hr => by rw [hg2 r hr, hgB r hr]⟩
      rw [sha256DmemBlocks_succ_left]
      rw [hdmB] at hst2
      exact hst2

/-- Induction over `k` iterations of `loop x30, 1; add x29, x29, x3` (pc 383). -/
private theorem add_18417_loop_spec (o : Oracles) (rest : List LoopFrame) :
    ∀ (k : Nat), 1 ≤ k →
    ∀ (s : State),
    s.pc = 383 → s.halted = false → s.faulted = false →
    s.loopStack = { startPc := 383, endPc := 383, itersLeft := k } :: rest →
    s.gprs 3 = 18417#32 →
    let s' := runN hkdfProg o k s
    s'.pc = 384 ∧ s'.loopStack = rest ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.dmem = s.dmem ∧ s'.wregs = s.wregs ∧
    s'.insnCnt = s.insnCnt + k ∧
    s'.gprs 29 = s.gprs 29 + BitVec.ofNat 32 (k * 18417) ∧
    (∀ r : RegIdx, r ≠ 29 → s'.gprs r = s.gprs r) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ s hpc hh hf hls hx3
    cases m with
    | zero =>
      dsimp only
      rw [runN_succ, step_add_loopEnd_eq1 hh hf (by rw [hpc]; exact hkdfProg_383)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hls hpc rfl]
      dsimp only [runN, advanceMai]
      refine ⟨by rw [hpc], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              by simp [setX, hx3], fun r hr => by simp [setX, hr]⟩
    | succ m' =>
      dsimp only
      rw [show m' + 2 = 1 + (m' + 1) by omega, runN_add]
      have h1 :
          let s1 := runN hkdfProg o 1 s
          s1.pc = 383 ∧ s1.loopStack = { startPc := 383, endPc := 383, itersLeft := m' + 1 } :: rest ∧
          s1.halted = false ∧ s1.faulted = false ∧
          s1.callStack = s.callStack ∧ s1.dmem = s.dmem ∧ s1.wregs = s.wregs ∧
          s1.insnCnt = s.insnCnt + 1 ∧
          s1.gprs 29 = s.gprs 29 + 18417#32 ∧
          (∀ r : RegIdx, r ≠ 29 → s1.gprs r = s.gprs r) := by
        dsimp only
        rw [runN_succ, step_add_loopEnd_gt1 hh hf (by rw [hpc]; exact hkdfProg_383)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hls hpc (by dsimp; omega)]
        dsimp only [runN, advanceMai]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [setX, hx3], fun r hr => by simp [setX, hr]⟩
      rcases (⟨runN hkdfProg o 1 s, rfl⟩ : ∃ x, runN hkdfProg o 1 s = x) with ⟨s1, hs1_eq⟩
      rw [hs1_eq] at h1 ⊢
      rcases h1 with ⟨hpc1, hls1, hh1, hf1, hcs1, hdm1, hw1, hcnt1, hx29_1, hg1⟩
      have hrec := ih (by omega) s1 hpc1 hh1 hf1 hls1 (by rw [hg1 3 (by decide), hx3])
      dsimp only at hrec
      rcases hrec with ⟨hpc2, hls2, hh2, hf2, hcs2, hdm2, hw2, hcnt2, hx29_2, hg2⟩
      refine ⟨hpc2, hls2, hh2, hf2, by rw [hcs2, hcs1], by rw [hdm2, hdm1], by rw [hw2, hw1],
              by rw [hcnt2, hcnt1]; try omega, ?_, fun r hr => by rw [hg2 r hr, hg1 r hr]⟩
      rw [hx29_2, hx29_1, BitVec.add_assoc]
      congr 1
      rw [show (18417#32 : Word32) = BitVec.ofNat 32 18417 from rfl, bv32_add_const]
      congr 1; omega

/-- Full Hoare specification of `sha256_masked` (pc 340..398):
    Proves functional correctness + BOTH FI checks (`w9 == w10` and `INSN_CNT == 34 + numBlocks * 18417`)
    + exact DMEM frame (modifies ONLY `word_state_s0..word_state_s1+7` = words `432..447`). -/
theorem sha256_masked_spec (o : Oracles) (s : State)
    (w0 w1 numBlocks : Nat) (initSt : ShaState) (retPc : Nat) (cs : List Nat)
    (hnum_lo : 1 ≤ numBlocks) (hnum_hi : numBlocks ≤ 20)
    (hb0 : w0 + 16 * numBlocks < 516) (hb1 : w1 + 16 * numBlocks < 516)
    (hdata : DataIntact s.dmem)
    (hpc : s.pc = pc_sha256_masked)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 340 648)
    (hinit : dmemReadWdr s.dmem word_state_s0 ^^^ dmemReadWdr s.dmem word_state_s1 = packShaState initSt)
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * w0))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * w1))
    (hx30 : s.gprs 30 = BitVec.ofNat 32 numBlocks) :
    let s' := runN hkdfProg o (45 + numBlocks * 18417) s
    s'.pc = retPc ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.insnCnt = s.insnCnt + 45 + numBlocks * 18417 ∧
    DataIntact s'.dmem ∧
    dmemReadWdr s'.dmem word_state_s0 ^^^ dmemReadWdr s'.dmem word_state_s1 =
      packShaState (sha256DmemBlocks s.dmem w0 w1 0 numBlocks initSt) ∧
    (∀ i : Nat, (i < 432 ∨ 448 ≤ i) → s'.dmem i = s.dmem i) ∧
    (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  have hpc' : s.pc = 340 := hpc
  have hsplit : 45 + numBlocks * 18417 = 12 + 11 + numBlocks * 18416 + 7 + numBlocks + 15 := by omega
  dsimp only
  rw [hsplit,
      runN_add (a := 12 + 11 + numBlocks * 18416 + 7 + numBlocks),
      runN_add (a := 12 + 11 + numBlocks * 18416 + 7),
      runN_add (a := 12 + 11 + numBlocks * 18416),
      runN_add (a := 12 + 11),
      runN_add (a := 12)]

  -- Prologue A (340..351, 12 insns)
  have h1a :
      let s1a := runN hkdfProg o 12 s
      s1a.pc = 352 ∧ s1a.halted = false ∧ s1a.faulted = false ∧
      s1a.callStack = retPc :: cs ∧ s1a.loopStack = s.loopStack ∧
      s1a.dmem = s.dmem ∧ s1a.insnCnt = s.insnCnt + 12 ∧
      s1a.wregs 31 = 0#256 ∧ s1a.wregs 20 = lane0Mask ∧
      s1a.wregs 30 = dmemReadWdr s.dmem word_state_s0 ∧
      s1a.gprs 29 = BitVec.ofNat 32 s.insnCnt ∧
      s1a.gprs 21 = 0x2F#32 ∧ s1a.gprs 3 = 0x6E0#32 ∧ s1a.gprs 2 = 29#32 ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 21 → r ≠ 29 → s1a.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_csrrs_insnCnt hhalt hfault (by rw [hpc']; exact hkdfProg_340) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc']; decide) (by rw [hpc']; decide))]
    dsimp only [advanceMai]; rw [hpc']; simp only [Nat.reduceAdd]
    sstep step_bnXor hkdfProg_341 hls
    sstep step_bnNot hkdfProg_342 hls
    sstep step_bnRshi hkdfProg_343 hls
    rw [runN_succ, step_addi_reg (hp := hkdfProg_344)]
    rotate_left; rfl; rfl; decide; decide; decide; dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_345)]
    rotate_left; rfl; rfl; decide; decide; dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_346)]
    rotate_left; rfl; rfl; decide; decide; decide; dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_347)]
    rotate_left; rfl; rfl; decide; decide; decide; dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnLid_noinc (hp := hkdfProg_348)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_349)]
    rotate_left; rfl; rfl; decide; decide; dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_350)]
    rotate_left; rfl; rfl; decide; decide; decide; dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_351)]
    rotate_left; rfl; rfl; decide; decide; decide; dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
    dsimp only [runN, advanceMai]
    refine ⟨rfl, rfl, rfl, hcs, rfl, rfl, rfl, by simp [setW],
            by simp [setW]; exact lane0Mask_from_not_rshi,
            by simp [setW, setX, addrOffset, word_state_s0],
            by simp [setX], by simp [setX], by simp [setX], by simp [setX],
            fun r h2 h3 h21 h29 => by simp [setX, h2, h3, h21, h29]⟩
  rcases (⟨runN hkdfProg o 12 s, rfl⟩ : ∃ x, runN hkdfProg o 12 s = x) with ⟨s1a, hs1a_eq⟩
  rw [hs1a_eq] at h1a ⊢
  rcases h1a with ⟨hpc1a, hh1a, hf1a, hcs1a, hls1a, hdm1a, hcnt1a, hw31_1a, hw20_1a, hw30_1a, hx29_1a, hx21_1a, hx3_1a, hx2_1a, hg1a⟩

  -- Prologue B1 (352..360, 9 insns): load state_s1, bswap32_mask, init w9 == w10
  have hls1a' : LoopEndOutside s1a.loopStack 340 648 := by rw [hls1a]; exact hls
  have h1b :
      let s1b := runN hkdfProg o 9 s1a
      s1b.pc = 361 ∧ s1b.halted = false ∧ s1b.faulted = false ∧
      s1b.callStack = retPc :: cs ∧ s1b.loopStack = s.loopStack ∧
      s1b.dmem = s.dmem ∧ s1b.insnCnt = s.insnCnt + 21 ∧
      s1b.wregs 8 = bswap32MaskVal ∧ s1b.wregs 20 = lane0Mask ∧
      s1b.wregs 30 ^^^ s1b.wregs 29 = packShaState initSt ∧
      s1b.wregs 9 = s1b.wregs 10 ∧
      s1b.gprs 10 = BitVec.ofNat 32 (4 * (w0 + 16 * 0)) ∧
      s1b.gprs 11 = BitVec.ofNat 32 (4 * (w1 + 16 * 0)) ∧
      s1b.gprs 21 = 0x2F#32 ∧ s1b.gprs 23 = 23#32 ∧ s1b.gprs 6 = 24#32 ∧
      s1b.gprs 29 = BitVec.ofNat 32 s.insnCnt ∧ s1b.gprs 30 = BitVec.ofNat 32 numBlocks ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s1b.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_bnLid_noinc hh1a hf1a (by rw [hpc1a]; exact hkdfProg_352)
          (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls1a' (by rw [hpc1a]; decide) (by rw [hpc1a]; decide))]
    dsimp only [advanceMai]; rw [hpc1a]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_353)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1a' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_354)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1a' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_355)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1a' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnLid_noinc (hp := hkdfProg_356)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1a' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_357)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1a' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_358)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1a' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    sstep step_bnRshi hkdfProg_359 hls1a'
    sstep step_bnRshi hkdfProg_360 hls1a'
    dsimp only [runN]
    have hidx29 : (⟨(s1a.gprs 2).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 29 := by
      apply Fin.ext; rw [hx2_1a]; decide
    have haddr29 : addrOffset (s1a.gprs 3) 0 / 4 = word_state_s1 := by
      unfold addrOffset; rw [hx3_1a]; decide
    have hdata1a : DataIntact s1a.dmem := by rw [hdm1a]; exact hdata
    have hw8_eq : dmemReadWdr s1a.dmem (addrOffset 0x80#32 0 / 4) = bswap32MaskVal := by
      have : addrOffset 0x80#32 0 / 4 = word_bswap32_mask := by decide
      rw [this]; exact dataIntact_bswap32_mask hdata1a
    have hw8_eq2 : dmemReadWdr s1a.dmem (addrOffset 0x80#32 0 / 4) = bswap32MaskVal := hw8_eq
    refine ⟨rfl, rfl, rfl, hcs1a, hls1a, hdm1a, by rw [hcnt1a]; try omega,
            by simp [setW, setX]; exact hw8_eq2, by simp [setW, setX, hidx29, hw20_1a],
            by simp [setW, setX, hidx29, haddr29, hw30_1a, hdm1a, hinit],
            by simp [setW, setX, hidx29, hw31_1a, hw20_1a]; rw [hw8_eq2]; exact w9_eq_w10_init,
            by simp [setX, hg1a 10 (by decide) (by decide) (by decide) (by decide), hx10],
            by simp [setX, hg1a 11 (by decide) (by decide) (by decide) (by decide), hx11],
            by simp [setX, hx21_1a], by simp [setX], by simp [setX],
            by simp [setX, hx29_1a],
            by simp [setX, hg1a 30 (by decide) (by decide) (by decide) (by decide), hx30], ?_⟩
    intro r hr
    have hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 6 ∧ r ≠ 21 ∧ r ≠ 23 ∧ r ≠ 29 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    simp [setX, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.2.1, hg1a r hne.1 hne.2.1 hne.2.2.2.1 hne.2.2.2.2.2]

  -- Prologue B (352..362, 9 + 2 = 11 insns)
  have h1 :
      let s1 := runN hkdfProg o 11 s1a
      s1.pc = 363 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = retPc :: cs ∧
      s1.loopStack = { startPc := 363, endPc := 375, itersLeft := numBlocks } :: s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.insnCnt = s.insnCnt + 23 ∧
      s1.wregs 8 = bswap32MaskVal ∧ s1.wregs 20 = lane0Mask ∧
      s1.wregs 30 ^^^ s1.wregs 29 = packShaState initSt ∧
      s1.wregs 9 = s1.wregs 10 ∧
      s1.gprs 10 = BitVec.ofNat 32 (4 * (w0 + 16 * 0)) ∧
      s1.gprs 11 = BitVec.ofNat 32 (4 * (w1 + 16 * 0)) ∧
      s1.gprs 21 = 0x2F#32 ∧ s1.gprs 23 = 23#32 ∧ s1.gprs 6 = 24#32 ∧
      s1.gprs 29 = BitVec.ofNat 32 s.insnCnt ∧ s1.gprs 30 = BitVec.ofNat 32 numBlocks ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [show (11 : Nat) = 9 + 2 from rfl, runN_add]
    rcases (⟨runN hkdfProg o 9 s1a, rfl⟩ : ∃ x, runN hkdfProg o 9 s1a = x) with ⟨s1b, hs1b_eq⟩
    rw [hs1b_eq] at h1b ⊢
    rcases h1b with ⟨hpc1b, hh1b, hf1b, hcs1b, hls1b, hdm1b, hcnt1b, hw8_1b, hw20_1b, hst1b, hchk1b,
                     hx10_1b, hx11_1b, hx21_1b, hx23_1b, hx6_1b, hx29_1b, hx30_1b, hg1b_pres⟩
    have hls1b' : LoopEndOutside s1b.loopStack 340 648 := by rw [hls1b]; exact hls
    have hnb_ne0 : (BitVec.ofNat 32 numBlocks == 0#32) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, BitVec.toNat_eq, BitVec.toNat_ofNat]; omega
    rw [runN_succ, step_beq_zero hh1b hf1b (by rw [hpc1b]; exact hkdfProg_361) (by decide) (by decide)
          (loopEndNe_of_outside hls1b' (by rw [hpc1b]; decide) (by rw [hpc1b]; decide))]
    dsimp only [advanceMai]; rw [hpc1b, hx30_1b, hnb_ne0]; simp only [Bool.false_eq_true, ite_false, Nat.reduceAdd]
    rw [runN_succ, step_loop (hp := hkdfProg_362)]
    · dsimp only [runN, advanceMai]
      have htn : (s1b.gprs 30).toNat = numBlocks := by rw [hx30_1b, BitVec.toNat_ofNat]; omega
      exact ⟨rfl, rfl, rfl, hcs1b, by rw [htn, hls1b], hdm1b, by rw [hcnt1b]; try omega,
             hw8_1b, hw20_1b, hst1b, hchk1b, hx10_1b, hx11_1b, hx21_1b, hx23_1b, hx6_1b, hx29_1b, hx30_1b, hg1b_pres⟩
    · rfl
    · rfl
    · decide
    · decide
    · rw [hx30_1b, BitVec.toNat_ofNat]; omega
    · decide
  rcases (⟨runN hkdfProg o 11 s1a, rfl⟩ : ∃ x, runN hkdfProg o 11 s1a = x) with ⟨s1, hs1_eq⟩
  rw [hs1_eq] at h1 ⊢
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hcnt1, hw8_1, hw20_1, hst1, hchk1,
                  hx10_1, hx11_1, hx21_1, hx23_1, hx6_1, hx29_1, hx30_1, hg1_pres⟩

  -- Main block loop (`loop x30, 13`: numBlocks * 18,416 insns -> pc 376)
  have h2 := sha256_block_loop_spec o w0 w1 s.loopStack numBlocks hnum_lo s1 initSt 0
    (by omega) (by omega) (by rw [hdm1]; exact hdata) hpc1 hh1 hf1 hls1 hw8_1 hw20_1 hst1 hchk1
    hx10_1 hx11_1 hx21_1 hx23_1 hx6_1
  dsimp only at h2
  rcases (⟨runN hkdfProg o (numBlocks * 18416) s1, rfl⟩ : ∃ x, runN hkdfProg o (numBlocks * 18416) s1 = x) with ⟨s2, hs2_eq⟩
  rw [hs2_eq] at h2 ⊢
  rcases h2 with ⟨hpc2, hls2, hh2, hf2, hcs2, hdm2, hcnt2, hchk2, hst2, hg2⟩

  -- Epilogue A (376..382, 3 + 4 = 7 insns): FI check 1 (w9 == w10) + setup `loop x30, 1`
  have hls2' : LoopEndOutside s2.loopStack 340 648 := by rw [hls2]; exact hls
  have h3a :
      let s2a := runN hkdfProg o 3 s2
      s2a.pc = 379 ∧ s2a.halted = false ∧ s2a.faulted = false ∧
      s2a.callStack = retPc :: cs ∧ s2a.loopStack = s.loopStack ∧
      s2a.dmem = s.dmem ∧ s2a.wregs = s2.wregs ∧
      s2a.insnCnt = s.insnCnt + 26 + numBlocks * 18416 ∧
      (s2a.gprs 2 == 0#32) = false ∧
      (∀ r : RegIdx, r ≠ 2 → s2a.gprs r = s2.gprs r) := by
    dsimp only
    rw [runN_succ, step_bnCmp hh2 hf2 (by rw [hpc2]; exact hkdfProg_376)
          (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    dsimp only [setFlags, shiftWord256, advanceMai]; rw [hpc2]; simp only [Nat.reduceAdd, BitVec.shiftLeft_zero]
    rw [runN_succ, step_csrrs_fg0 (hp := hkdfProg_377)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_andi_reg (hp := hkdfProg_378)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [runN, advanceMai]
    refine ⟨rfl, rfl, rfl, by rw [hcs2, hcs1], hls2, by rw [hdm2, hdm1], rfl,
            by rw [hcnt2, hcnt1]; omega, ?_, fun r hr => by simp [setX, hr]⟩
    simp only [setX_ne_zero_self (r := 2) (h := by decide), hchk2]
    exact fg0_z_flag_and8 (s2.wregs 10)
  have h3 :
      let s3 := runN hkdfProg o 7 s2
      s3.pc = 383 ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = retPc :: cs ∧
      s3.loopStack = { startPc := 383, endPc := 383, itersLeft := numBlocks } :: s.loopStack ∧
      s3.dmem = s.dmem ∧ s3.wregs = s2.wregs ∧
      s3.insnCnt = s.insnCnt + 30 + numBlocks * 18416 ∧
      s3.gprs 3 = 18417#32 ∧ s3.gprs 29 = BitVec.ofNat 32 s.insnCnt ∧
      s3.gprs 21 = 0x2F#32 ∧ s3.gprs 23 = 23#32 ∧ s3.gprs 6 = 24#32 ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → s3.gprs r = s2.gprs r) := by
    dsimp only
    rw [show (7 : Nat) = 3 + 4 from rfl, runN_add]
    rcases (⟨runN hkdfProg o 3 s2, rfl⟩ : ∃ x, runN hkdfProg o 3 s2 = x) with ⟨s2a, hs2a_eq⟩
    rw [hs2a_eq] at h3a ⊢
    rcases h3a with ⟨hpc2a, hh2a, hf2a, hcs2a, hls2a, hdm2a, hw2a, hcnt2a, hbr2a, hg2a⟩
    have hls2a' : LoopEndOutside s2a.loopStack 340 648 := by rw [hls2a]; exact hls
    rw [runN_succ, step_beq_zero hh2a hf2a (by rw [hpc2a]; exact hkdfProg_379) (by decide) (by decide)
          (loopEndNe_of_outside hls2a' (by rw [hpc2a]; decide) (by rw [hpc2a]; decide))]
    dsimp only [advanceMai]; rw [hpc2a, hbr2a]; simp only [Bool.false_eq_true, ite_false, Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_380)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2a' (by decide) (by decide))
    dsimp only [advanceMai]; try simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_381)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2a' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    have hx30_2a : s2a.gprs 30 = BitVec.ofNat 32 numBlocks := by
      rw [hg2a 30 (by decide), hg2 30 (by decide), hx30_1]
    rw [runN_succ, step_loop (hp := hkdfProg_382)]
    · dsimp only [runN, advanceMai]
      have htn : (setX (setX s2a.gprs 3 0x00004000#32) 3 ((if (3 : RegIdx).val = 0 then 0#32 else setX s2a.gprs 3 0x00004000#32 3) + 0x000007f1#32) 30).toNat = numBlocks := by
        simp only [setX_ne _ _ _ _ (show (30 : RegIdx) ≠ 3 by decide), hx30_2a, BitVec.toNat_ofNat]; omega
      refine ⟨rfl, rfl, rfl, hcs2a, by rw [htn, hls2a], hdm2a, hw2a, by rw [hcnt2a]; omega,
              by simp [setX, fi_const_18417],
              by simp [setX, hg2a 29 (by decide), hg2 29 (by decide), hx29_1],
              by simp [setX, hg2a 21 (by decide), hg2 21 (by decide), hx21_1],
              by simp [setX, hg2a 23 (by decide), hg2 23 (by decide), hx23_1],
              by simp [setX, hg2a 6 (by decide), hg2 6 (by decide), hx6_1],
              fun r h2 h3 => by simp [setX, h3, hg2a r h2]⟩
    · rfl
    · rfl
    · decide
    · decide
    · simp only [setX_ne _ _ _ _ (show (30 : RegIdx) ≠ 3 by decide), hx30_2a, BitVec.toNat_ofNat]; omega
    · decide
  rcases (⟨runN hkdfProg o 7 s2, rfl⟩ : ∃ x, runN hkdfProg o 7 s2 = x) with ⟨s3, hs3_eq⟩
  rw [hs3_eq] at h3 ⊢
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hw3, hcnt3, hx3_3, hx29_3, hx21_3, hx23_3, hx6_3, hg3⟩

  -- `loop x30, 1` (numBlocks insns -> pc 384)
  have h4 := add_18417_loop_spec o s.loopStack numBlocks hnum_lo s3 hpc3 hh3 hf3 hls3 hx3_3
  dsimp only at h4
  rcases (⟨runN hkdfProg o numBlocks s3, rfl⟩ : ∃ x, runN hkdfProg o numBlocks s3 = x) with ⟨s4, hs4_eq⟩
  rw [hs4_eq] at h4 ⊢
  rcases h4 with ⟨hpc4, hls4, hh4, hf4, hcs4, hdm4, hw4, hcnt4, hx29_4, hg4⟩

  -- Epilogue B (384..398, 5 + 10 = 15 insns): FI check 2 (INSN_CNT) + store state + ret!
  rw [show (15 : Nat) = 5 + 10 from rfl, runN_add]
  have hls4' : LoopEndOutside s4.loopStack 340 648 := by rw [hls4]; exact hls
  have h4a :
      let s4a := runN hkdfProg o 5 s4
      s4a.pc = 389 ∧ s4a.halted = false ∧ s4a.faulted = false ∧
      s4a.callStack = retPc :: cs ∧ s4a.loopStack = s.loopStack ∧
      s4a.dmem = s.dmem ∧ s4a.wregs = s2.wregs ∧
      s4a.insnCnt = s.insnCnt + 35 + numBlocks * 18417 ∧
      s4a.gprs 2 = s4a.gprs 29 ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 29 → s4a.gprs r = s4.gprs r) := by
    dsimp only
    rw [runN_succ, step_add hh4 hf4 (by rw [hpc4]; exact hkdfProg_384)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls4' (by rw [hpc4]; decide) (by rw [hpc4]; decide))]
    dsimp only [advanceMai]; rw [hpc4]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_add (hp := hkdfProg_385)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_add (hp := hkdfProg_386)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_387)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_csrrs_insnCnt (hp := hkdfProg_388)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
    dsimp only [runN, advanceMai]
    refine ⟨rfl, rfl, rfl, by rw [hcs4, hcs3], hls4, by rw [hdm4, hdm3], by rw [hw4, hw3],
            by rw [hcnt4, hcnt3]; omega, ?_, fun r h2 h29 => by simp [setX, h2, h29]⟩
    have hcnt_388 : s4.insnCnt + 1 + 1 + 1 + 1 = s.insnCnt + 34 + numBlocks * 18417 := by
      rw [hcnt4, hcnt3]; omega
    simp [setX, hcnt_388, hx29_4, hx29_3, hg4 21 (by decide), hx21_3, hg4 23 (by decide), hx23_3, hg4 6 (by decide), hx6_3]
    exact (fi_insnCnt_eq s.insnCnt numBlocks).symm
  rcases (⟨runN hkdfProg o 5 s4, rfl⟩ : ∃ x, runN hkdfProg o 5 s4 = x) with ⟨s4a, hs4a_eq⟩
  rw [hs4a_eq] at h4a ⊢
  rcases h4a with ⟨hpc4a, hh4a, hf4a, hcs4a, hls4a, hdm4a, hw4a, hcnt4a, hfi2_eq, hg4a⟩

  -- 389..398 (10 insns): bne x2, x29 (not taken!) + store state_s0/s1 + ret
  have hls4a' : LoopEndOutside s4a.loopStack 340 648 := by rw [hls4a]; exact hls
  rw [runN_succ, step_bne_reg hh4a hf4a (by rw [hpc4a]; exact hkdfProg_389)
        (by decide) (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls4a' (by rw [hpc4a]; decide) (by rw [hpc4a]; decide))]
  dsimp only [advanceMai]; rw [hpc4a, hfi2_eq]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdfProg_390)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4a' (by decide) (by decide))
  dsimp only [advanceMai]; try simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_391)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4a' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_392)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4a' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnSid_noinc (hp := hkdfProg_393)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4a' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdfProg_394)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4a' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_395)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4a' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_396)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4a' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnSid_noinc (hp := hkdfProg_397)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4a' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_ret (hp := hkdfProg_398)]
  · dsimp only [runN, advanceMai]
    have ha0 : addrOffset 0x6C0#32 0 / 4 = word_state_s0 := by decide
    have ha1 : addrOffset 0x6E0#32 0 / 4 = word_state_s1 := by decide
    refine ⟨rfl, rfl, rfl, rfl, hls4a, by rw [hcnt4a]; omega, ?_, ?_, ?_, ?_⟩
    · simp [setX, ha0, ha1, hw4a, hdm4a]
      exact dataIntact_writeWdr (dataIntact_writeWdr hdata word_state_s0 _ (by decide)) word_state_s1 _ (by decide)
    · simp [setX, ha0, ha1, hw4a, hdm4a]
      rw [dmemReadWdr_writeWdr_disjoint _ _ _ _ (Or.inl (by decide)), dmemReadWdr_writeWdr]
      rw [hdm1] at hst2; exact hst2
    · intro i hi
      simp [setX, ha0, ha1, hw4a, hdm4a]
      rw [dmemWriteWdr_out_range _ word_state_s1 i _ (by unfold word_state_s1; omega),
          dmemWriteWdr_out_range _ word_state_s0 i _ (by unfold word_state_s0; omega)]
    · intro r hr
      have hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 18 ∧ r ≠ 29 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp [setX, hne.1, hne.2.1, hne.2.2.1]
      rw [hg4a r hne.1 hne.2.2.2, hg4 r hne.2.2.2, hg3 r hne.1 hne.2.1,
          hg2 r (mem_of_sub (by decide) hr), hg1_pres r hr]
  · rfl
  · rfl
  · exact hcs4a
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls4a' (by decide) (by decide)

end OtbnHkdf.Sha256BlockProof
