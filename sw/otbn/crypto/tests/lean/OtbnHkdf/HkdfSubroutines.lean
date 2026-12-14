-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  Byte-level DMEM <-> FIPS 180-4 / RFC 2104 / RFC 5869 bridge lemmas and
  machine-checked Hoare specs for the 8 HKDF-SHA256 OTBN utility subroutines:
    1. `remask_shared_wdr` (pc 279..294, 16 insns)
    2. `mask_unmasked_wdr_xor_w22` (pc 296..308, 13 insns)
    3. `mask_unmasked_wdr` (pc 295..308, 14 insns)
    4. `reverse_and_bswap_state` (pc 324..332 + bswap32_w23, 34 insns)
    5. `state_to_be_masked` (pc 309..323, 83 insns)
    6. `sha256_init_state_masked` (pc 333..339 + mask_unmasked_wdr, 21 insns)
    7. `prepare_salt_key_block` (pc 84..93, 36 insns)
    8. `prepare_prk_key_block` (pc 94..106, 43 insns)
-/
import OtbnHkdf.Spec
import OtbnHkdf.OtbnISA
import OtbnHkdf.Program
import OtbnHkdf.Lemmas
import OtbnHkdf.SymExec
import OtbnHkdf.SymExecExtra
import OtbnHkdf.Sha256Subroutines
import OtbnHkdf.Sha256BlockProof

namespace OtbnHkdf.HkdfSubroutines
open OtbnHkdf.ISA
open OtbnHkdf.Program
open OtbnHkdf.Spec hiding Word32
open OtbnHkdf.Lemmas
open OtbnHkdf.SymExec
open OtbnHkdf.SymExec.StepRules
open OtbnHkdf.Sha256Subroutines
open OtbnHkdf.Sha256BlockProof

-- ============================================================================
-- 0. Byte-level DMEM views & algebraic bridge lemmas
-- ============================================================================

/-- Unmasked byte at byte offset `i` from two shared DMEM buffers `(w0, w1)` (word bases). -/
theorem runN_zero (p : Program) (o : Oracles) (s : State) : runN p o 0 s = s := rfl

theorem dmemReadWdr_congr {dm1 dm2 : Dmem} (b : Nat) (h : ∀ j, j < 8 → dm1 (b + j) = dm2 (b + j)) :
    dmemReadWdr dm1 b = dmemReadWdr dm2 b := by
  unfold dmemReadWdr
  rw [show b = b + 0 from rfl, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

def dmemUnmaskedByte (dm : Dmem) (w0 w1 i : Nat) : Byte :=
  dmemGetByte dm (4 * w0 + i) ^^^ dmemGetByte dm (4 * w1 + i)

/-- Unmasked byte list of length `len` from two shared DMEM buffers `(w0, w1)`. -/


def dmemUnmaskedBytes (dm : Dmem) (w0 w1 len : Nat) : List Byte :=
  (List.range len).map (dmemUnmaskedByte dm w0 w1)

theorem dmemUnmaskedBytes_length (dm : Dmem) (w0 w1 len : Nat) :
    (dmemUnmaskedBytes dm w0 w1 len).length = len := by
  simp [dmemUnmaskedBytes]

theorem dmemReadBytes_length (dm : Dmem) (base len : Nat) :
    (dmemReadBytes dm base len).length = len := by
  simp [dmemReadBytes]

theorem list_eq_of_getD {α : Type} (d : α) (xs ys : List α)
    (hlen : xs.length = ys.length)
    (hget : ∀ i, i < xs.length → xs.getD i d = ys.getD i d) :
    xs = ys := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have h := hget i h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
             List.getElem?_eq_getElem h2, Option.getD_some] at h
  exact h

theorem dmemReadBytes_getD (dm : Dmem) (base len i : Nat) (hi : i < len) :
    (dmemReadBytes dm base len).getD i 0#8 = dmemGetByte dm (base + i) := by
  simp [dmemReadBytes, List.getD_eq_getElem?_getD, hi]

theorem dmemUnmaskedBytes_getD (dm : Dmem) (w0 w1 len i : Nat) (hi : i < len) :
    (dmemUnmaskedBytes dm w0 w1 len).getD i 0#8 = dmemUnmaskedByte dm w0 w1 i := by
  simp [dmemUnmaskedBytes, List.getD_eq_getElem?_getD, hi]

theorem truncate8_shr_xor (a b : Word32) (j : Nat) (hj : j < 4) :
    ((a >>> (j * 8)).truncate 8) ^^^ ((b >>> (j * 8)).truncate 8) =
    (((a ^^^ b) >>> (j * 8)).truncate 8) := by
  match j with
  | 0 => bv_decide
  | 1 => bv_decide
  | 2 => bv_decide
  | 3 => bv_decide
  | n + 4 => omega

theorem dmemGetByte_word (dm : Dmem) (w i : Nat) :
    dmemGetByte dm (4 * w + i) = ((dm (w + i / 4)) >>> ((i % 4) * 8)).truncate 8 := by
  unfold dmemGetByte
  have h1 : (4 * w + i) / 4 = w + i / 4 := by omega
  have h2 : (4 * w + i) % 4 = i % 4 := by omega
  rw [h1, h2]

theorem dmemUnmaskedByte_word (dm : Dmem) (w0 w1 i : Nat) :
    dmemUnmaskedByte dm w0 w1 i =
      (((dm (w0 + i / 4) ^^^ dm (w1 + i / 4)) >>> ((i % 4) * 8)).truncate 8) := by
  unfold dmemUnmaskedByte
  rw [dmemGetByte_word, dmemGetByte_word, truncate8_shr_xor _ _ (i % 4) (by omega)]

theorem dmemUnmaskedByte_of_wdr (dm : Dmem) (w0 w1 i : Nat) (hi : i < 32) :
    dmemUnmaskedByte dm w0 w1 i =
      ((getLane32 (dmemReadWdr dm w0 ^^^ dmemReadWdr dm w1) (i / 4)) >>> ((i % 4) * 8)).truncate 8 := by
  rw [dmemUnmaskedByte_word, getLane32_xor,
      getLane32_dmemReadWdr dm w0 (i / 4) (by omega),
      getLane32_dmemReadWdr dm w1 (i / 4) (by omega)]

theorem bytesToBeWord32_eq_bswap32 (w : Word32) :
    bytesToBeWord32
      (w.truncate 8) ((w >>> 8).truncate 8) ((w >>> 16).truncate 8) ((w >>> 24).truncate 8) =
    bswap32 w := by
  unfold bytesToBeWord32 bswap32
  bv_decide

/-- Golden bridge: point-wise unmasked byte equality in DMEM implies `dmemBlockAt = blockAt`. -/
theorem dmemBlockAt_eq_blockAt (dm : Dmem) (w0 w1 blockIdx : Nat) (padded : List Byte)
    (hbytes : ∀ i, i < 64 →
      dmemUnmaskedByte dm w0 w1 (blockIdx * 64 + i) = padded.getD (blockIdx * 64 + i) 0#8) :
    dmemBlockAt dm w0 w1 blockIdx = blockAt padded blockIdx := by
  funext k
  unfold dmemBlockAt blockAt
  dsimp only
  have h0 := hbytes (k.val * 4) (by omega)
  have h1 := hbytes (k.val * 4 + 1) (by omega)
  have h2 := hbytes (k.val * 4 + 2) (by omega)
  have h3 := hbytes (k.val * 4 + 3) (by omega)
  rw [show blockIdx * 64 + k.val * 4 + 1 = blockIdx * 64 + (k.val * 4 + 1) by omega,
      show blockIdx * 64 + k.val * 4 + 2 = blockIdx * 64 + (k.val * 4 + 2) by omega,
      show blockIdx * 64 + k.val * 4 + 3 = blockIdx * 64 + (k.val * 4 + 3) by omega]
  rw [← h0, ← h1, ← h2, ← h3]
  rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word, dmemUnmaskedByte_word, dmemUnmaskedByte_word]
  have hd0 : (blockIdx * 64 + k.val * 4) / 4 = 16 * blockIdx + k.val := by omega
  have hd1 : (blockIdx * 64 + (k.val * 4 + 1)) / 4 = 16 * blockIdx + k.val := by omega
  have hd2 : (blockIdx * 64 + (k.val * 4 + 2)) / 4 = 16 * blockIdx + k.val := by omega
  have hd3 : (blockIdx * 64 + (k.val * 4 + 3)) / 4 = 16 * blockIdx + k.val := by omega
  have hm0 : (blockIdx * 64 + k.val * 4) % 4 = 0 := by omega
  have hm1 : (blockIdx * 64 + (k.val * 4 + 1)) % 4 = 1 := by omega
  have hm2 : (blockIdx * 64 + (k.val * 4 + 2)) % 4 = 2 := by omega
  have hm3 : (blockIdx * 64 + (k.val * 4 + 3)) % 4 = 3 := by omega
  rw [hd0, hd1, hd2, hd3, hm0, hm1, hm2, hm3]
  simp only [Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero, Nat.add_assoc]
  exact (bytesToBeWord32_eq_bswap32 _).symm

/-- Golden bridge: point-wise unmasked byte equality in DMEM implies `sha256DmemBlocks = sha256Blocks`. -/
theorem foldl_range_congr {α : Type} (f g : α → Nat → α) (start count : Nat) (init : α)
    (h : ∀ cur idx, start ≤ idx → idx < start + count → f cur idx = g cur idx) :
    (List.range count).foldl (fun cur i => f cur (start + i)) init =
    (List.range count).foldl (fun cur i => g cur (start + i)) init := by
  induction count generalizing start init with
  | zero => rfl
  | succ m ih =>
    rw [foldl_range_succ_left f start m init, foldl_range_succ_left g start m init,
        h init start (Nat.le_refl _) (by omega)]
    exact ih (start + 1) (g init start) (fun cur idx hlo hhi => h cur idx (by omega) (by omega))

theorem sha256DmemBlocks_eq_sha256Blocks (dm : Dmem) (w0 w1 numBlocks : Nat) (st : ShaState)
    (padded : List Byte)
    (hbytes : ∀ i, i < numBlocks * 64 → dmemUnmaskedByte dm w0 w1 i = padded.getD i 0#8) :
    sha256DmemBlocks dm w0 w1 0 numBlocks st = sha256Blocks st padded numBlocks := by
  unfold sha256DmemBlocks sha256Blocks
  have h := foldl_range_congr
    (fun cur idx => sha256Compress cur (dmemBlockAt dm w0 w1 idx))
    (fun cur idx => sha256Compress cur (blockAt padded idx))
    0 numBlocks st
    (fun cur idx _ hhi => by rw [dmemBlockAt_eq_blockAt dm w0 w1 idx padded (fun i hi => hbytes (idx * 64 + i) (by omega))])
  simpa only [Nat.zero_add] using h

/-- Reverse the 8 32-bit lanes of a 256-bit WDR. -/
def reverseLanes (w : Word256) : Word256 :=
  packLanes32 (getLane32 w 7) (getLane32 w 6) (getLane32 w 5) (getLane32 w 4)
              (getLane32 w 3) (getLane32 w 2) (getLane32 w 1) (getLane32 w 0)

theorem reverseLanes_xor (a b : Word256) :
    reverseLanes (a ^^^ b) = reverseLanes a ^^^ reverseLanes b := by
  unfold reverseLanes packLanes32 getLane32
  bv_decide

theorem reverseLanes_packShaState (st : ShaState) :
    reverseLanes (packShaState st) =
      packLanes32 st.a st.b st.c st.d st.e st.f st.g st.h := by
  rcases st with ⟨a, b, c, d, e, f, g, h⟩
  unfold reverseLanes packShaState packLanes32 getLane32
  bv_decide

/-- One iteration of `reverse_and_bswap_state`'s `loopi 8, 2` body (pc 329..330). -/
def reverseStep (p : Word256 × Word256) : Word256 × Word256 :=
  let w23' := bnRshiOp p.1 p.1 224
  (w23', bnRshiOp w23' p.2 32)

theorem reverse_lanes_loop8_alg (w r : Word256) :
    (reverseStep (reverseStep (reverseStep (reverseStep
      (reverseStep (reverseStep (reverseStep (reverseStep (w, r))))))))).2 = reverseLanes w := by
  unfold reverseStep reverseLanes bnRshiOp packLanes32 getLane32
  bv_decide

/-- Connect `state_to_be_masked` WDR XOR to `Spec.shaStateToBeBytes`. -/
theorem dmemUnmaskedBytes_of_bswap_state (dm : Dmem) (w0 w1 : Nat) (st : ShaState)
    (h : dmemReadWdr dm w0 ^^^ dmemReadWdr dm w1 =
         bswap32Lanes (reverseLanes (packShaState st))) :
    dmemUnmaskedBytes dm w0 w1 32 = shaStateToBeBytes st := by
  rw [reverseLanes_packShaState] at h
  rw [← reverse_and_bswap_state_alg st]
  unfold dmemUnmaskedBytes
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [dmemUnmaskedByte_of_wdr dm w0 w1 i hi, h]

theorem byte_xor_ipad_const (w : Word32) (j : Nat) (hj : j < 4) :
    (((w ^^^ 0x36363636#32) >>> (j * 8)).truncate 8) = ((w >>> (j * 8)).truncate 8) ^^^ 0x36#8 := by
  match j with
  | 0 => bv_decide
  | 1 => bv_decide
  | 2 => bv_decide
  | 3 => bv_decide
  | n + 4 => omega

theorem byte_xor_opad_const (w : Word32) (j : Nat) (hj : j < 4) :
    (((w ^^^ 0x5c5c5c5c#32) >>> (j * 8)).truncate 8) = ((w >>> (j * 8)).truncate 8) ^^^ 0x5c#8 := by
  match j with
  | 0 => bv_decide
  | 1 => bv_decide
  | 2 => bv_decide
  | 3 => bv_decide
  | n + 4 => omega

theorem byte_of_ipad_const (j : Nat) (hj : j < 4) :
    ((0x36363636#32 >>> (j * 8)).truncate 8) = 0x36#8 := by
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | n + 4 => omega

theorem byte_of_opad_const (j : Nat) (hj : j < 4) :
    ((0x5c5c5c5c#32 >>> (j * 8)).truncate 8) = 0x5c#8 := by
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | n + 4 => omega

theorem addrOffset_word_zero (w : Nat) (hw : w < 1024) :
    addrOffset (BitVec.ofNat 32 (4 * w)) 0 / 4 = w := by
  unfold addrOffset
  rw [show BitVec.ofInt 32 0 = 0#32 from rfl, BitVec.add_zero, BitVec.toNat_ofNat]
  omega

theorem addrOffset_word_off (w off : Nat) (hw : 4 * w + off < 4096) (hd : off % 4 = 0) :
    addrOffset (BitVec.ofNat 32 (4 * w)) (off : Int) / 4 = w + off / 4 := by
  unfold addrOffset
  have hoff : BitVec.ofInt 32 (off : Int) = BitVec.ofNat 32 off := rfl
  rw [hoff, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  omega

theorem bv32_add_32 (w : Nat) :
    BitVec.ofNat 32 (4 * w) + 32#32 = BitVec.ofNat 32 (4 * (w + 8)) := by
  rw [show (32#32 : Word32) = BitVec.ofNat 32 32 from rfl, ← BitVec.ofNat_add]
  congr 1

-- ============================================================================
-- 1. `remask_shared_wdr` (pc 279..294, 16 insns)
-- ============================================================================

private theorem remask_p1 (o : Oracles) (s : State) (src0 dst0 : Nat)
    (hsrc0 : src0 < 1024) (hdst0 : dst0 < 1024)
    (hpc : s.pc = 279) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 279 294)
    (hx8 : s.gprs 8 = BitVec.ofNat 32 (4 * src0))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * dst0)) :
    let s1 := runN hkdfProg o 8 s
    s1.pc = 287 ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧
    s1.wregs 22 = s.wregs 22 ∧
    s1.dmem = dmemWriteWdr s.dmem dst0 (dmemReadWdr s.dmem src0 ^^^ s.wregs 22 ^^^ s1.wregs 11) ∧
    s1.gprs 3 = 21#32 ∧ s1.gprs 4 = 11#32 ∧
    s1.gprs 8 = BitVec.ofNat 32 (4 * (src0 + 8)) ∧
    s1.gprs 10 = BitVec.ofNat 32 (4 * (dst0 + 8)) ∧
    (∀ r : RegIdx, r ≠ 3 → r ≠ 4 → r ≠ 8 → r ≠ 10 → s1.gprs r = s.gprs r) := by
  dsimp only
  rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdfProg_279)
        (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_280)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep step_bnWsrr_urnd hkdfProg_281 hls
  rw [runN_succ, step_bnLid_incS (hp := hkdfProg_282)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep step_bnXor hkdfProg_283 hls
  sstep step_bnXor hkdfProg_284 hls
  rw [runN_succ, step_bnSid_incS1 (hp := hkdfProg_285)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep step_bnWsrr_urnd hkdfProg_286 hls
  rw [runN_zero]; dsimp only [advanceMai]
  have ha_s0 : addrOffset (BitVec.ofNat 32 (4 * src0)) 0 / 4 = src0 := addrOffset_word_zero src0 hsrc0
  have ha_d0 : addrOffset (BitVec.ofNat 32 (4 * dst0)) 0 / 4 = dst0 := addrOffset_word_zero dst0 hdst0
  refine ⟨rfl, rfl, rfl, rfl, rfl,
          by simp [setW],
          ?_,
          by simp [setX], by simp [setX],
          by simp [setX, hx8, bv32_add_32],
          by simp [setX, hx10, bv32_add_32],
          fun r h3 h4 h8 h10 => by simp [setX, h3, h4, h8, h10]⟩
  simp [setW, setX, hx8, hx10, ha_s0, ha_d0]

private theorem remask_p2 (o : Oracles) (s1 : State) (src1 dst1 : Nat) (retPc : Nat) (cs : List Nat)
    (hsrc1 : src1 < 1024) (hdst1 : dst1 < 1024)
    (hpc1 : s1.pc = 287) (hh1 : s1.halted = false) (hf1 : s1.faulted = false)
    (hcs1 : s1.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls1 : LoopEndOutside s1.loopStack 279 294)
    (hx3 : s1.gprs 3 = 21#32)
    (hx9 : s1.gprs 9 = BitVec.ofNat 32 (4 * src1))
    (hx11 : s1.gprs 11 = BitVec.ofNat 32 (4 * dst1)) :
    let s2 := runN hkdfProg o 8 s1
    s2.pc = retPc ∧ s2.halted = false ∧ s2.faulted = false ∧
    s2.callStack = cs ∧ s2.loopStack = s1.loopStack ∧
    s2.wregs 22 = s1.wregs 22 ∧
    s2.dmem = dmemWriteWdr s1.dmem dst1 (dmemReadWdr s1.dmem src1 ^^^ s1.wregs 11) ∧
    s2.gprs 9 = BitVec.ofNat 32 (4 * (src1 + 8)) ∧
    s2.gprs 11 = BitVec.ofNat 32 (4 * (dst1 + 8)) ∧
    (∀ r : RegIdx, r ≠ 9 → r ≠ 11 → s2.gprs r = s1.gprs r) := by
  dsimp only
  rw [runN_succ, step_bnXor hh1 hf1 (by rw [hpc1]; exact hkdfProg_287)
        (loopEndNe_of_outside hls1 (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
  dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd, BitVec.shiftLeft_zero]
  rw [runN_succ, step_bnLid_incS (hp := hkdfProg_288)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1 (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep step_bnXor hkdfProg_289 hls1
  rw [runN_succ, step_bnSid_incS1 (hp := hkdfProg_290)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1 (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep step_bnWsrr_urnd hkdfProg_291 hls1
  sstep step_bnWsrr_urnd hkdfProg_292 hls1
  sstep step_bnXor hkdfProg_293 hls1
  rw [runN_succ, step_ret (hp := hkdfProg_294)]
  · rw [runN_zero]; dsimp only [advanceMai]
    have ha_s1 : addrOffset (BitVec.ofNat 32 (4 * src1)) 0 / 4 = src1 := addrOffset_word_zero src1 hsrc1
    have ha_d1 : addrOffset (BitVec.ofNat 32 (4 * dst1)) 0 / 4 = dst1 := addrOffset_word_zero dst1 hdst1
    refine ⟨rfl, rfl, rfl, rfl, rfl,
            by simp [setW, hx3],
            ?_,
            by simp [setX, hx9, bv32_add_32],
            by simp [setX, hx11, bv32_add_32],
            fun r h9 h11 => by simp [setX, h9, h11]⟩
    simp [setW, setX, hx3, hx9, hx11, ha_s1, ha_d1]
  · rfl
  · rfl
  · exact hcs1
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls1 (by decide) (by decide)

theorem remask_shared_wdr_spec (o : Oracles) (s : State)
    (src0 src1 dst0 dst1 retPc : Nat) (cs : List Nat)
    (hsrc0 : src0 < 1024) (hsrc1 : src1 < 1024) (hdst0 : dst0 < 1024) (hdst1 : dst1 < 1024)
    (hdisj_s1 : dst0 + 8 ≤ src1 ∨ src1 + 8 ≤ dst0)
    (hdisj_d : dst0 + 8 ≤ dst1 ∨ dst1 + 8 ≤ dst0)
    (hpc : s.pc = pc_remask_shared_wdr)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 279 294)
    (hx8 : s.gprs 8 = BitVec.ofNat 32 (4 * src0))
    (hx9 : s.gprs 9 = BitVec.ofNat 32 (4 * src1))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * dst0))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * dst1)) :
    let s' := runN hkdfProg o 16 s
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.wregs 22 = s.wregs 22 ∧
    dmemReadWdr s'.dmem dst0 ^^^ dmemReadWdr s'.dmem dst1 =
      dmemReadWdr s.dmem src0 ^^^ dmemReadWdr s.dmem src1 ^^^ s.wregs 22 ∧
    (∀ i : Nat, (i < dst0 ∨ dst0 + 8 ≤ i) → (i < dst1 ∨ dst1 + 8 ≤ i) → s'.dmem i = s.dmem i) ∧
    s'.gprs 8 = BitVec.ofNat 32 (4 * (src0 + 8)) ∧
    s'.gprs 9 = BitVec.ofNat 32 (4 * (src1 + 8)) ∧
    s'.gprs 10 = BitVec.ofNat 32 (4 * (dst0 + 8)) ∧
    s'.gprs 11 = BitVec.ofNat 32 (4 * (dst1 + 8)) ∧
    (∀ r : RegIdx, r ≠ 3 → r ≠ 4 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → s'.gprs r = s.gprs r) := by
  dsimp only
  rw [show (16 : Nat) = 8 + 8 from rfl, runN_add]
  have h1 := remask_p1 o s src0 dst0 hsrc0 hdst0 hpc hhalt hfault hls hx8 hx10
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hw22_1, hdm1, hx3_1, _hx4_1, hx8_1, hx10_1, hg1⟩
  have h2 := remask_p2 o _ src1 dst1 retPc cs hsrc1 hdst1 hpc1 hh1 hf1
    (by rw [hcs1, hcs]) hret (by rw [hls1]; exact hls) hx3_1
    (by rw [hg1 9 (by decide) (by decide) (by decide) (by decide), hx9])
    (by rw [hg1 11 (by decide) (by decide) (by decide) (by decide), hx11])
  dsimp only at h2
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hw22_2, hdm2, hx9_2, hx11_2, hg2⟩
  refine ⟨hpc2, hh2, hf2, hcs2, by rw [hls2, hls1], by rw [hw22_2, hw22_1], ?_, ?_,
          by rw [hg2 8 (by decide) (by decide), hx8_1], hx9_2,
          by rw [hg2 10 (by decide) (by decide), hx10_1], hx11_2,
          fun r h3 h4 h8 h9 h10 h11 => by rw [hg2 r h9 h11, hg1 r h3 h4 h8 h10]⟩
  · rw [hdm2, dmemReadWdr_writeWdr_disjoint _ _ _ _ hdisj_d, dmemReadWdr_writeWdr,
        hdm1, dmemReadWdr_writeWdr, dmemReadWdr_writeWdr_disjoint _ _ _ _ hdisj_s1.symm]
    have hx : ∀ a b c r : Word256, (a ^^^ c ^^^ r) ^^^ (b ^^^ r) = a ^^^ b ^^^ c := by
      intro a b c r; bv_decide
    exact hx _ _ _ _
  · intro i hi0 hi1
    rw [hdm2, dmemWriteWdr_out_range _ dst1 i _ hi1, hdm1, dmemWriteWdr_out_range _ dst0 i _ hi0]

-- ============================================================================
-- 2. `mask_unmasked_wdr_xor_w22` (pc 296..308, 13 insns) & `mask_unmasked_wdr` (pc 295..308, 14 insns)
-- ============================================================================

private theorem mask_p1 (o : Oracles) (s : State) (src dst0 : Nat)
    (hsrc : src < 1024) (hdst0 : dst0 < 1024)
    (hpc : s.pc = 296) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 295 308)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * src))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * dst0)) :
    let s1 := runN hkdfProg o 7 s
    s1.pc = 303 ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧
    s1.wregs 22 = s.wregs 22 ∧
    s1.dmem = dmemWriteWdr s.dmem dst0 (dmemReadWdr s.dmem src ^^^ s.wregs 22 ^^^ s1.wregs 11) ∧
    s1.gprs 4 = 11#32 ∧
    s1.gprs 2 = BitVec.ofNat 32 (4 * (src + 8)) ∧
    s1.gprs 10 = BitVec.ofNat 32 (4 * (dst0 + 8)) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 10 → s1.gprs r = s.gprs r) := by
  dsimp only
  rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdfProg_296)
        (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_297)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnLid_incS (hp := hkdfProg_298)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep step_bnXor hkdfProg_299 hls
  sstep step_bnWsrr_urnd hkdfProg_300 hls
  sstep step_bnXor hkdfProg_301 hls
  rw [runN_succ, step_bnSid_incS1 (hp := hkdfProg_302)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  have ha_s : addrOffset (BitVec.ofNat 32 (4 * src)) 0 / 4 = src := addrOffset_word_zero src hsrc
  have ha_d0 : addrOffset (BitVec.ofNat 32 (4 * dst0)) 0 / 4 = dst0 := addrOffset_word_zero dst0 hdst0
  refine ⟨rfl, rfl, rfl, rfl, rfl,
          by simp [setW],
          ?_,
          by simp [setX],
          by simp [setX, hx2, bv32_add_32],
          by simp [setX, hx10, bv32_add_32],
          fun r h2 h3 h4 h10 => by simp [setX, h2, h3, h4, h10]⟩
  simp [setW, setX, hx2, hx10, ha_s, ha_d0]

private theorem mask_p2 (o : Oracles) (s1 : State) (dst1 retPc : Nat) (cs : List Nat)
    (hdst1 : dst1 < 1024)
    (hpc1 : s1.pc = 303) (hh1 : s1.halted = false) (hf1 : s1.faulted = false)
    (hcs1 : s1.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls1 : LoopEndOutside s1.loopStack 295 308)
    (hx4 : s1.gprs 4 = 11#32)
    (hx11 : s1.gprs 11 = BitVec.ofNat 32 (4 * dst1)) :
    let s2 := runN hkdfProg o 6 s1
    s2.pc = retPc ∧ s2.halted = false ∧ s2.faulted = false ∧
    s2.callStack = cs ∧ s2.loopStack = s1.loopStack ∧
    s2.wregs 22 = s1.wregs 22 ∧
    s2.dmem = dmemWriteWdr s1.dmem dst1 (s1.wregs 11) ∧
    s2.gprs 11 = BitVec.ofNat 32 (4 * (dst1 + 8)) ∧
    (∀ r : RegIdx, r ≠ 11 → s2.gprs r = s1.gprs r) := by
  dsimp only
  rw [runN_succ, step_bnWsrr_urnd hh1 hf1 (by rw [hpc1]; exact hkdfProg_303)
        (loopEndNe_of_outside hls1 (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
  dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
  sstep step_bnXor hkdfProg_304 hls1
  rw [runN_succ, step_bnSid_incS1 (hp := hkdfProg_305)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1 (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep step_bnWsrr_urnd hkdfProg_306 hls1
  sstep step_bnXor hkdfProg_307 hls1
  rw [runN_succ, step_ret (hp := hkdfProg_308)]
  · rw [runN_zero]; dsimp only [advanceMai]
    have ha_d1 : addrOffset (BitVec.ofNat 32 (4 * dst1)) 0 / 4 = dst1 := addrOffset_word_zero dst1 hdst1
    refine ⟨rfl, rfl, rfl, rfl, rfl,
            by simp [setW],
            ?_,
            by simp [setX, hx11, bv32_add_32],
            fun r h11 => by simp [setX, h11]⟩
    simp [setW, hx4, hx11, ha_d1]
  · rfl
  · rfl
  · exact hcs1
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls1 (by decide) (by decide)

theorem mask_unmasked_wdr_xor_w22_spec (o : Oracles) (s : State)
    (src dst0 dst1 retPc : Nat) (cs : List Nat)
    (hsrc : src < 1024) (hdst0 : dst0 < 1024) (hdst1 : dst1 < 1024)
    (hdisj : dst0 + 8 ≤ dst1 ∨ dst1 + 8 ≤ dst0)
    (hpc : s.pc = pc_mask_unmasked_wdr_xor_w22)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 295 308)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * src))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * dst0))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * dst1)) :
    let s' := runN hkdfProg o 13 s
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.wregs 22 = s.wregs 22 ∧
    dmemReadWdr s'.dmem dst0 ^^^ dmemReadWdr s'.dmem dst1 =
      dmemReadWdr s.dmem src ^^^ s.wregs 22 ∧
    (∀ i : Nat, (i < dst0 ∨ dst0 + 8 ≤ i) → (i < dst1 ∨ dst1 + 8 ≤ i) → s'.dmem i = s.dmem i) ∧
    s'.gprs 2 = BitVec.ofNat 32 (4 * (src + 8)) ∧
    s'.gprs 10 = BitVec.ofNat 32 (4 * (dst0 + 8)) ∧
    s'.gprs 11 = BitVec.ofNat 32 (4 * (dst1 + 8)) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 10 → r ≠ 11 → s'.gprs r = s.gprs r) := by
  dsimp only
  rw [show (13 : Nat) = 7 + 6 from rfl, runN_add]
  have h1 := mask_p1 o s src dst0 hsrc hdst0 hpc hhalt hfault hls hx2 hx10
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hw22_1, hdm1, hx4_1, hx2_1, hx10_1, hg1⟩
  have h2 := mask_p2 o _ dst1 retPc cs hdst1 hpc1 hh1 hf1
    (by rw [hcs1, hcs]) hret (by rw [hls1]; exact hls) hx4_1
    (by rw [hg1 11 (by decide) (by decide) (by decide) (by decide), hx11])
  dsimp only at h2
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hw22_2, hdm2, hx11_2, hg2⟩
  refine ⟨hpc2, hh2, hf2, hcs2, by rw [hls2, hls1], by rw [hw22_2, hw22_1], ?_, ?_,
          by rw [hg2 2 (by decide), hx2_1], by rw [hg2 10 (by decide), hx10_1], hx11_2,
          fun r h2 h3 h4 h10 h11 => by rw [hg2 r h11, hg1 r h2 h3 h4 h10]⟩
  · rw [hdm2, dmemReadWdr_writeWdr_disjoint _ _ _ _ hdisj, dmemReadWdr_writeWdr,
        hdm1, dmemReadWdr_writeWdr]
    have hx : ∀ a c r : Word256, (a ^^^ c ^^^ r) ^^^ r = a ^^^ c := by intro a c r; bv_decide
    exact hx _ _ _
  · intro i hi0 hi1
    rw [hdm2, dmemWriteWdr_out_range _ dst1 i _ hi1, hdm1, dmemWriteWdr_out_range _ dst0 i _ hi0]

theorem mask_unmasked_wdr_spec (o : Oracles) (s : State)
    (src dst0 dst1 retPc : Nat) (cs : List Nat)
    (hsrc : src < 1024) (hdst0 : dst0 < 1024) (hdst1 : dst1 < 1024)
    (hdisj : dst0 + 8 ≤ dst1 ∨ dst1 + 8 ≤ dst0)
    (hpc : s.pc = pc_mask_unmasked_wdr)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 295 308)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * src))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * dst0))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * dst1)) :
    let s' := runN hkdfProg o 14 s
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    dmemReadWdr s'.dmem dst0 ^^^ dmemReadWdr s'.dmem dst1 = dmemReadWdr s.dmem src ∧
    (∀ i : Nat, (i < dst0 ∨ dst0 + 8 ≤ i) → (i < dst1 ∨ dst1 + 8 ≤ i) → s'.dmem i = s.dmem i) ∧
    s'.gprs 2 = BitVec.ofNat 32 (4 * (src + 8)) ∧
    s'.gprs 10 = BitVec.ofNat 32 (4 * (dst0 + 8)) ∧
    s'.gprs 11 = BitVec.ofNat 32 (4 * (dst1 + 8)) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 10 → r ≠ 11 → s'.gprs r = s.gprs r) := by
  dsimp only
  rw [show (14 : Nat) = 1 + 13 from rfl, runN_add]
  have h0 :
      let s1 := runN hkdfProg o 1 s
      s1.pc = pc_mask_unmasked_wdr_xor_w22 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.gprs = s.gprs ∧ s1.wregs 22 = 0#256 := by
    dsimp only
    rw [runN_succ, step_bnXor hhalt hfault (by rw [hpc]; exact hkdfProg_295)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    rw [runN_zero]; dsimp only [setFlags, getFlags, shiftWord256, advanceMai]
    rw [hpc]
    exact ⟨rfl, rfl, rfl, hcs, rfl, rfl, rfl, by simp [setW]⟩
  dsimp only at h0
  rcases h0 with ⟨hpc0, hh0, hf0, hcs0, hls0, hdm0, hg0, hw22_0⟩
  have hrest := mask_unmasked_wdr_xor_w22_spec o (runN hkdfProg o 1 s) src dst0 dst1 retPc cs
    hsrc hdst0 hdst1 hdisj hpc0 hh0 hf0 hcs0 hret (by rw [hls0]; exact hls)
    (by rw [hg0, hx2]) (by rw [hg0, hx10]) (by rw [hg0, hx11])
  dsimp only at hrest
  rcases hrest with ⟨hpc', hh', hf', hcs', hls', _hw22', hxor', hdm', hx2', hx10', hx11', hg'⟩
  refine ⟨hpc', hh', hf', hcs', by rw [hls', hls0], ?_,
          fun i hi0 hi1 => by rw [hdm' i hi0 hi1, hdm0], hx2', hx10', hx11',
          fun r h2 h3 h4 h10 h11 => by rw [hg' r h2 h3 h4 h10 h11, hg0]⟩
  rw [hw22_0, BitVec.xor_zero, hdm0] at hxor'
  exact hxor'

-- ============================================================================
-- 3. `reverse_and_bswap_state` (pc 324..332 + bswap32_w23, 34 insns)
-- ============================================================================

private theorem rev_loop_step (o : Oracles) (s : State) (k : Nat) (rest : List LoopFrame)
    (hk : 1 ≤ k)
    (hpc : s.pc = 329) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 329, endPc := 330, itersLeft := k } :: rest) :
    let s1 := runN hkdfProg o 2 s
    s1.pc = (if k > 1 then 329 else 331) ∧
    s1.loopStack = (if k > 1 then { startPc := 329, endPc := 330, itersLeft := k - 1 } :: rest else rest) ∧
    s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.dmem = s.dmem ∧ s1.gprs = s.gprs ∧
    (s1.wregs 23, s1.wregs 24) = reverseStep (s.wregs 23, s.wregs 24) ∧
    s1.wregs 8 = s.wregs 8 := by
  dsimp only
  have hne : LoopEndNe s.loopStack s.pc := by rw [hls, hpc]; simp [LoopEndNe]
  rw [runN_succ, step_bnRshi hh hf (by rw [hpc]; exact hkdfProg_329) hne]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  by_cases hgt : k > 1
  · rw [runN_succ, step_bnRshi_loopEnd_gt1 (f := { startPc := 329, endPc := 330, itersLeft := k }) (rest := rest) (hp := hkdfProg_330)]
    rotate_left; rfl; rfl; exact hls; rfl; exact hgt
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [hgt], by simp [hgt], rfl, rfl, rfl, rfl, rfl, ?_, by simp [setW]⟩
    simp [setW, reverseStep]
  · have heq : k = 1 := by omega
    rw [runN_succ, step_bnRshi_loopEnd_eq1 (f := { startPc := 329, endPc := 330, itersLeft := k }) (rest := rest) (hp := hkdfProg_330)]
    rotate_left; rfl; rfl; exact hls; rfl; exact heq
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [hgt], by simp [hgt], rfl, rfl, rfl, rfl, rfl, ?_, by simp [setW]⟩
    simp [setW, reverseStep]

private theorem rev_loop8 (o : Oracles) (s : State) (rest : List LoopFrame)
    (hpc : s.pc = 329) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 329, endPc := 330, itersLeft := 8 } :: rest) :
    let s' := runN hkdfProg o 16 s
    s'.pc = 331 ∧ s'.loopStack = rest ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.dmem = s.dmem ∧ s'.gprs = s.gprs ∧
    s'.wregs 24 = reverseLanes (s.wregs 23) ∧
    s'.wregs 8 = s.wregs 8 := by
  dsimp only
  rw [show (16 : Nat) = 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 from rfl,
      runN_add (a := 2 + 2 + 2 + 2 + 2 + 2 + 2),
      runN_add (a := 2 + 2 + 2 + 2 + 2 + 2),
      runN_add (a := 2 + 2 + 2 + 2 + 2),
      runN_add (a := 2 + 2 + 2 + 2),
      runN_add (a := 2 + 2 + 2),
      runN_add (a := 2 + 2),
      runN_add (a := 2)]
  have h1 := rev_loop_step o s 8 rest (by omega) hpc hh hf hls
  dsimp only at h1; rcases h1 with ⟨hpc1, hls1, hh1, hf1, hcs1, hdm1, hg1, hr1, hw8_1⟩
  have h2 := rev_loop_step o _ 7 rest (by omega) (by simpa using hpc1) hh1 hf1 (by simpa using hls1)
  dsimp only at h2; rcases h2 with ⟨hpc2, hls2, hh2, hf2, hcs2, hdm2, hg2, hr2, hw8_2⟩
  have h3 := rev_loop_step o _ 6 rest (by omega) (by simpa using hpc2) hh2 hf2 (by simpa using hls2)
  dsimp only at h3; rcases h3 with ⟨hpc3, hls3, hh3, hf3, hcs3, hdm3, hg3, hr3, hw8_3⟩
  have h4 := rev_loop_step o _ 5 rest (by omega) (by simpa using hpc3) hh3 hf3 (by simpa using hls3)
  dsimp only at h4; rcases h4 with ⟨hpc4, hls4, hh4, hf4, hcs4, hdm4, hg4, hr4, hw8_4⟩
  have h5 := rev_loop_step o _ 4 rest (by omega) (by simpa using hpc4) hh4 hf4 (by simpa using hls4)
  dsimp only at h5; rcases h5 with ⟨hpc5, hls5, hh5, hf5, hcs5, hdm5, hg5, hr5, hw8_5⟩
  have h6 := rev_loop_step o _ 3 rest (by omega) (by simpa using hpc5) hh5 hf5 (by simpa using hls5)
  dsimp only at h6; rcases h6 with ⟨hpc6, hls6, hh6, hf6, hcs6, hdm6, hg6, hr6, hw8_6⟩
  have h7 := rev_loop_step o _ 2 rest (by omega) (by simpa using hpc6) hh6 hf6 (by simpa using hls6)
  dsimp only at h7; rcases h7 with ⟨hpc7, hls7, hh7, hf7, hcs7, hdm7, hg7, hr7, hw8_7⟩
  have h8 := rev_loop_step o _ 1 rest (by omega) (by simpa using hpc7) hh7 hf7 (by simpa using hls7)
  dsimp only at h8; rcases h8 with ⟨hpc8, hls8, hh8, hf8, hcs8, hdm8, hg8, hr8, hw8_8⟩
  refine ⟨by simpa using hpc8, by simpa using hls8, hh8, hf8,
          by rw [hcs8, hcs7, hcs6, hcs5, hcs4, hcs3, hcs2, hcs1],
          by rw [hdm8, hdm7, hdm6, hdm5, hdm4, hdm3, hdm2, hdm1],
          by rw [hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1],
          ?_,
          by rw [hw8_8, hw8_7, hw8_6, hw8_5, hw8_4, hw8_3, hw8_2, hw8_1]⟩
  have hpair := hr8.trans (congrArg reverseStep (hr7.trans (congrArg reverseStep (hr6.trans (congrArg reverseStep
    (hr5.trans (congrArg reverseStep (hr4.trans (congrArg reverseStep (hr3.trans (congrArg reverseStep
    (hr2.trans (congrArg reverseStep hr1)))))))))))))
  have h24 := congrArg Prod.snd hpair
  dsimp only at h24
  rw [h24, reverse_lanes_loop8_alg]

theorem reverse_and_bswap_state_spec (o : Oracles) (s : State)
    (src retPc : Nat) (cs : List Nat)
    (hsrc : src < 1024)
    (hpc : s.pc = pc_reverse_and_bswap_state)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 324 410)
    (hw8 : s.wregs 8 = bswap32MaskVal)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * src)) :
    let s' := runN hkdfProg o 34 s
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.wregs 24 = bswap32Lanes (reverseLanes (dmemReadWdr s.dmem src)) ∧
    s'.wregs 8 = bswap32MaskVal ∧
    s'.gprs 6 = 24#32 ∧
    (∀ r : RegIdx, r ≠ 3 → r ≠ 6 → s'.gprs r = s.gprs r) := by
  change s.pc = 324 at hpc
  have hls_sub : ∀ a b, 324 ≤ a → b ≤ 410 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  dsimp only
  rw [show (34 : Nat) = 5 + 16 + 2 + 11 from rfl,
      runN_add (a := 5 + 16 + 2), runN_add (a := 5 + 16), runN_add (a := 5)]
  -- Prologue 324..328 (5 insns)
  have h1 :
      let s1 := runN hkdfProg o 5 s
      s1.pc = 329 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = retPc :: cs ∧
      s1.loopStack = { startPc := 329, endPc := 330, itersLeft := 8 } :: s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.wregs 23 = dmemReadWdr s.dmem src ∧
      s1.wregs 8 = bswap32MaskVal ∧ s1.gprs 6 = 24#32 ∧
      (∀ r : RegIdx, r ≠ 3 → r ≠ 6 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_addi_reg hhalt hfault (by rw [hpc]; exact hkdfProg_324)
          (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_325)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnLid_noinc (hp := hkdfProg_326)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    sstep step_bnWsrr_urnd hkdfProg_327 hls
    rw [runN_succ, step_loopi (hp := hkdfProg_328)]
    rotate_left; rfl; rfl; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)); decide
    rw [runN_zero]; dsimp only [advanceMai]
    have ha_s : addrOffset (BitVec.ofNat 32 (4 * src)) 0 / 4 = src := addrOffset_word_zero src hsrc
    refine ⟨rfl, rfl, rfl, hcs, rfl, rfl, ?_, by simp [setW, hw8], by simp [setX],
            fun r h3 h6 => by simp [setX, h3, h6]⟩
    simp [setW, setX, hx2, ha_s]
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hw23_1, hw8_1, hx6_1, hg1⟩
  -- 8-iter reverse loop (16 insns)
  have h2 := rev_loop8 o _ s.loopStack hpc1 hh1 hf1 hls1
  dsimp only at h2
  rcases h2 with ⟨hpc2, hls2, hh2, hf2, hcs2, hdm2, hg2, hw24_2, hw8_2⟩
  -- 331: bn.mov w23, w24; 332: jal x0, bswap32_w23 (2 insns)
  have h3 :
      let s3 := runN hkdfProg o 2 (runN hkdfProg o 16 (runN hkdfProg o 5 s))
      s3.pc = pc_bswap32_w23 ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = retPc :: cs ∧ s3.loopStack = s.loopStack ∧
      s3.dmem = s.dmem ∧ s3.gprs = (runN hkdfProg o 5 s).gprs ∧
      s3.wregs 23 = reverseLanes (dmemReadWdr s.dmem src) ∧
      s3.wregs 8 = bswap32MaskVal := by
    dsimp only
    have hls2' : LoopEndOutside (runN hkdfProg o 16 (runN hkdfProg o 5 s)).loopStack 324 410 := by
      rw [hls2]; exact hls
    rw [runN_succ, step_bnMov hh2 hf2 (by rw [hpc2]; exact hkdfProg_331)
          (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    dsimp only [advanceMai]; rw [hpc2]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_jump (hp := hkdfProg_332)]
    · rw [runN_zero]; dsimp only [advanceMai]
      exact ⟨rfl, rfl, rfl, by rw [hcs2, hcs1], hls2, by rw [hdm2, hdm1], hg2,
             by simp [setW, hw24_2, hw23_1], by simp [setW, hw8_2, hw8_1]⟩
    · rfl
    · rfl
    · dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide)
  dsimp only at h3
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hg3, hw23_3, hw8_3⟩
  -- Tail-call `bswap32_w23` (11 insns)
  have h4 := bswap32_w23_spec o _ retPc cs hpc3 hh3 hf3 hcs3 hret
    (by rw [hls3]; exact hls_sub 400 410 (by decide) (by decide)) hw8_3
  dsimp only at h4
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, hg4, _hcnt4, _hmai4, hw24_4, hwf4⟩
  refine ⟨hpc4, hh4, hf4, hcs4, by rw [hls4, hls3], by rw [hdm4, hdm3],
          by rw [hw24_4, hw23_3],
          by rw [hwf4 8 (by decide) (by decide) (by decide), hw8_3],
          by rw [hg4, hg3, hx6_1],
          fun r h3 h6 => by rw [hg4, hg3, hg1 r h3 h6]⟩

-- ============================================================================
-- 4. `state_to_be_masked` (pc 309..323, 83 insns)
-- ============================================================================

theorem state_to_be_masked_spec (o : Oracles) (s : State)
    (dst0 dst1 retPc : Nat) (st : ShaState) (cs : List Nat)
    (hdst0 : dst0 < 1024) (hdst1 : dst1 < 1024)
    (hdisj_d : dst0 + 8 ≤ dst1 ∨ dst1 + 8 ≤ dst0)
    (hdisj_s1 : dst0 + 8 ≤ word_state_s1 ∨ word_state_s1 + 8 ≤ dst0)
    (hdata : DataIntact s.dmem)
    (hpc : s.pc = pc_state_to_be_masked)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 309 410)
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * dst0))
    (hx13 : s.gprs 13 = BitVec.ofNat 32 (4 * dst1))
    (hst : dmemReadWdr s.dmem word_state_s0 ^^^ dmemReadWdr s.dmem word_state_s1 = packShaState st) :
    let s' := runN hkdfProg o 83 s
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    dmemReadWdr s'.dmem dst0 ^^^ dmemReadWdr s'.dmem dst1 =
      bswap32Lanes (reverseLanes (packShaState st)) ∧
    dmemUnmaskedBytes s'.dmem dst0 dst1 32 = shaStateToBeBytes st ∧
    (∀ i : Nat, (i < dst0 ∨ dst0 + 8 ≤ i) → (i < dst1 ∨ dst1 + 8 ≤ i) → s'.dmem i = s.dmem i) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 6 → s'.gprs r = s.gprs r) := by
  change s.pc = 309 at hpc
  have hls_sub : ∀ a b, 309 ≤ a → b ≤ 410 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  dsimp only
  rw [show (83 : Nat) = 7 + 34 + 5 + 34 + 3 from rfl,
      runN_add (a := 7 + 34 + 5 + 34), runN_add (a := 7 + 34 + 5),
      runN_add (a := 7 + 34), runN_add (a := 7)]
  -- Chunk 1: 309..315 (7 insns)
  have h1 :
      let s1 := runN hkdfProg o 7 s
      s1.pc = pc_reverse_and_bswap_state ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 316 :: retPc :: cs ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.wregs 8 = bswap32MaskVal ∧
      s1.gprs 2 = BitVec.ofNat 32 (4 * word_state_s0) ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdfProg_309)
          (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_310)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_311)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnLid_noinc (hp := hkdfProg_312)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_313)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_314)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_315)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have ha_m : addrOffset 0x80#32 0 / 4 = word_bswap32_mask := by decide
      refine ⟨rfl, rfl, rfl, by rw [hcs], rfl, rfl, ?_, by simp [setX]; decide,
              fun r h2 h3 => by simp [setX, h2, h3]⟩
      simp [setW, setX, ha_m, dataIntact_bswap32_mask hdata]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hw8_1, hx2_1, hg1⟩
  -- Call 1: `reverse_and_bswap_state` on `state_s0` (34 insns)
  have h2 := reverse_and_bswap_state_spec o _ word_state_s0 316 (retPc :: cs) (by decide)
    hpc1 hh1 hf1 hcs1 (by decide) (by rw [hls1]; exact hls_sub 324 410 (by decide) (by decide)) hw8_1 hx2_1
  dsimp only at h2
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hw24_2, hw8_2, hx6_2, hg2⟩
  -- Chunk 2: 316..320 (5 insns)
  have h3 :
      let s3 := runN hkdfProg o 5 (runN hkdfProg o 34 (runN hkdfProg o 7 s))
      s3.pc = pc_reverse_and_bswap_state ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = 321 :: retPc :: cs ∧ s3.loopStack = s.loopStack ∧
      s3.dmem = dmemWriteWdr s.dmem dst0 (bswap32Lanes (reverseLanes (dmemReadWdr s.dmem word_state_s0))) ∧
      s3.wregs 8 = bswap32MaskVal ∧
      s3.gprs 2 = BitVec.ofNat 32 (4 * word_state_s1) ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 6 → s3.gprs r = s.gprs r) := by
    dsimp only
    have hls2' : LoopEndOutside (runN hkdfProg o 34 (runN hkdfProg o 7 s)).loopStack 309 410 := by
      rw [hls2, hls1]; exact hls
    have hx12_2 : (runN hkdfProg o 34 (runN hkdfProg o 7 s)).gprs 12 = BitVec.ofNat 32 (4 * dst0) := by
      rw [hg2 12 (by decide) (by decide), hg1 12 (by decide) (by decide), hx12]
    rw [runN_succ, step_bnSid_noinc hh2 hf2 (by rw [hpc2]; exact hkdfProg_316)
          (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    dsimp only [advanceMai]; rw [hpc2]; simp only [Nat.reduceAdd]
    sstep step_bnWsrr_urnd hkdfProg_317 hls2'
    rw [runN_succ, step_lui (hp := hkdfProg_318)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_319)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_320)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have ha_d0 : addrOffset (BitVec.ofNat 32 (4 * dst0)) 0 / 4 = dst0 := addrOffset_word_zero dst0 hdst0
      refine ⟨rfl, rfl, rfl, by rw [hcs2], by rw [hls2, hls1], ?_,
              by simp [setW, hw8_2], by simp [setX]; decide,
              fun r h2 h3 h6 => by simp [setX, h2]; rw [hg2 r h3 h6, hg1 r h2 h3]⟩
      simp [hx6_2, hx12_2, ha_d0, hw24_2, hdm2, hdm1]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide)
  dsimp only at h3
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hw8_3, hx2_3, hg3⟩
  -- Call 2: `reverse_and_bswap_state` on `state_s1` (34 insns)
  have h4 := reverse_and_bswap_state_spec o _ word_state_s1 321 (retPc :: cs) (by decide)
    hpc3 hh3 hf3 hcs3 (by decide) (by rw [hls3]; exact hls_sub 324 410 (by decide) (by decide)) hw8_3 hx2_3
  dsimp only at h4
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, hw24_4, _hw8_4, hx6_4, hg4⟩
  -- Chunk 3: 321..323 (3 insns)
  rcases (⟨runN hkdfProg o 34 (runN hkdfProg o 5 (runN hkdfProg o 34 (runN hkdfProg o 7 s))), rfl⟩ :
          ∃ x, runN hkdfProg o 34 (runN hkdfProg o 5 (runN hkdfProg o 34 (runN hkdfProg o 7 s))) = x) with ⟨s4, hs4_eq⟩
  rw [hs4_eq] at hpc4 hh4 hf4 hcs4 hls4 hdm4 hw24_4 hx6_4 hg4 ⊢
  have hls4' : LoopEndOutside s4.loopStack 309 410 := by rw [hls4, hls3]; exact hls
  have hx13_4 : s4.gprs 13 = BitVec.ofNat 32 (4 * dst1) := by
    rw [hg4 13 (by decide) (by decide), hg3 13 (by decide) (by decide) (by decide), hx13]
  rw [runN_succ, step_bnSid_noinc hh4 hf4 (by rw [hpc4]; exact hkdfProg_321)
        (by decide) (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls4' (by rw [hpc4]; decide) (by rw [hpc4]; decide))]
  dsimp only [advanceMai]; rw [hpc4]; simp only [Nat.reduceAdd]
  sstep step_bnWsrr_urnd hkdfProg_322 hls4'
  rw [runN_succ, step_ret (hp := hkdfProg_323)]
  · rw [runN_zero]; dsimp only [advanceMai]
    have ha_d1 : addrOffset (BitVec.ofNat 32 (4 * dst1)) 0 / 4 = dst1 := addrOffset_word_zero dst1 hdst1
    have hxor_fin :
        dmemReadWdr (dmemWriteWdr (dmemWriteWdr s.dmem dst0 (bswap32Lanes (reverseLanes (dmemReadWdr s.dmem word_state_s0))))
          dst1 (bswap32Lanes (reverseLanes (dmemReadWdr s.dmem word_state_s1)))) dst0 ^^^
        dmemReadWdr (dmemWriteWdr (dmemWriteWdr s.dmem dst0 (bswap32Lanes (reverseLanes (dmemReadWdr s.dmem word_state_s0))))
          dst1 (bswap32Lanes (reverseLanes (dmemReadWdr s.dmem word_state_s1)))) dst1 =
        bswap32Lanes (reverseLanes (packShaState st)) := by
      rw [dmemReadWdr_writeWdr_disjoint _ _ _ _ hdisj_d, dmemReadWdr_writeWdr, dmemReadWdr_writeWdr,
          ← bswap32Lanes_xor, ← reverseLanes_xor, hst]
    have hdm_fin :
        dmemWriteWdr s4.dmem (addrOffset (s4.gprs 13) 0 / 4)
          (s4.wregs ⟨(s4.gprs 6).toNat % 32, Nat.mod_lt _ (by decide)⟩) =
        dmemWriteWdr (dmemWriteWdr s.dmem dst0 (bswap32Lanes (reverseLanes (dmemReadWdr s.dmem word_state_s0))))
          dst1 (bswap32Lanes (reverseLanes (dmemReadWdr s.dmem word_state_s1))) := by
      simp [hx6_4, hx13_4, ha_d1, hw24_4, hdm4, hdm3,
            dmemReadWdr_writeWdr_disjoint _ _ _ _ hdisj_s1.symm]
    refine ⟨rfl, rfl, rfl, rfl, by rw [hls4, hls3],
            by rw [hdm_fin]; exact hxor_fin,
            by rw [hdm_fin]; exact dmemUnmaskedBytes_of_bswap_state _ dst0 dst1 st hxor_fin,
            ?_,
            fun r h2 h3 h6 => by rw [hg4 r h3 h6, hg3 r h2 h3 h6]⟩
    intro i hi0 hi1
    rw [hdm_fin, dmemWriteWdr_out_range _ dst1 i _ hi1, dmemWriteWdr_out_range _ dst0 i _ hi0]
  · rfl
  · rfl
  · exact hcs4
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide)

-- ============================================================================
-- 5. `sha256_init_state_masked` (pc 333..339 + mask_unmasked_wdr, 21 insns)
-- ============================================================================

theorem sha256_init_state_masked_spec (o : Oracles) (s : State) (retPc : Nat) (cs : List Nat)
    (hdata : DataIntact s.dmem)
    (hpc : s.pc = pc_sha256_init_state_masked)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 295 339) :
    let s' := runN hkdfProg o 21 s
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    DataIntact s'.dmem ∧
    dmemReadWdr s'.dmem word_state_s0 ^^^ dmemReadWdr s'.dmem word_state_s1 =
      packShaState initShaState ∧
    (∀ i : Nat, (i < 432 ∨ 448 ≤ i) → s'.dmem i = s.dmem i) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 10 → r ≠ 11 → s'.gprs r = s.gprs r) := by
  change s.pc = 333 at hpc
  have hls_sub : ∀ a b, 295 ≤ a → b ≤ 339 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  dsimp only
  rw [show (21 : Nat) = 7 + 14 from rfl, runN_add]
  have h1 :
      let s1 := runN hkdfProg o 7 s
      s1.pc = pc_mask_unmasked_wdr ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.gprs 2 = BitVec.ofNat 32 (4 * word_sha256_iv) ∧
      s1.gprs 10 = BitVec.ofNat 32 (4 * word_state_s0) ∧
      s1.gprs 11 = BitVec.ofNat 32 (4 * word_state_s1) ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 10 → r ≠ 11 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdfProg_333)
          (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_334)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_335)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_336)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_337)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_338)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_jump (hp := hkdfProg_339)]
    · rw [runN_zero]; dsimp only [advanceMai]
      exact ⟨rfl, rfl, rfl, hcs, rfl, rfl,
             by simp [setX]; decide, by simp [setX]; decide, by simp [setX]; decide,
             fun r h2 h10 h11 => by simp [setX, h2, h10, h11]⟩
    · rfl
    · rfl
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hx2_1, hx10_1, hx11_1, hg1⟩
  have h2 := mask_unmasked_wdr_spec o _ word_sha256_iv word_state_s0 word_state_s1 retPc cs
    (by decide) (by decide) (by decide) (Or.inl (by decide))
    hpc1 hh1 hf1 hcs1 hret (by rw [hls1]; exact hls_sub 295 308 (by decide) (by decide)) hx2_1 hx10_1 hx11_1
  dsimp only at h2
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hxor2, hdm2, _hx2_2, _hx10_2, _hx11_2, hg2⟩
  refine ⟨hpc2, hh2, hf2, hcs2, by rw [hls2, hls1], ?_, ?_, ?_,
          fun r h2 h3 h4 h10 h11 => by rw [hg2 r h2 h3 h4 h10 h11, hg1 r h2 h10 h11]⟩
  · intro i hi
    rw [hdm2 i (Or.inl (by unfold word_state_s0; omega)) (Or.inl (by unfold word_state_s1; omega)), hdm1]
    exact hdata i hi
  · rw [hxor2, hdm1, dataIntact_sha256_iv hdata]
  · intro i hi
    rw [hdm2 i (by unfold word_state_s0; omega) (by unfold word_state_s1; omega), hdm1]

-- ============================================================================
-- 6. `prepare_salt_key_block` (pc 84..93, 36 insns)
-- ============================================================================

theorem prepare_salt_key_block_spec (o : Oracles) (s : State)
    (padWord retPc : Nat) (cs : List Nat)
    (hpad : padWord < 104)
    (hpc : s.pc = pc_prepare_salt_key_block)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 84 308)
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * padWord)) :
    let s' := runN hkdfProg o 36 s
    let padVal := dmemReadWdr s.dmem padWord
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    dmemReadWdr s'.dmem word_msg_s0 ^^^ dmemReadWdr s'.dmem word_msg_s1 =
      dmemReadWdr s.dmem word_salt ^^^ padVal ∧
    dmemReadWdr s'.dmem (word_msg_s0 + 8) ^^^ dmemReadWdr s'.dmem (word_msg_s1 + 8) =
      dmemReadWdr s.dmem (word_salt + 8) ^^^ padVal ∧
    (∀ i : Nat, (i < 336 ∨ 352 ≤ i) → (i < 384 ∨ 400 ≤ i) → s'.dmem i = s.dmem i) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 10 → r ≠ 11 → s'.gprs r = s.gprs r) := by
  change s.pc = 84 at hpc
  have hls_sub : ∀ a b, 84 ≤ a → b ≤ 308 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  dsimp only
  rw [show (36 : Nat) = 9 + 13 + 1 + 13 from rfl,
      runN_add (a := 9 + 13 + 1), runN_add (a := 9 + 13), runN_add (a := 9)]
  have h1 :
      let s1 := runN hkdfProg o 9 s
      s1.pc = pc_mask_unmasked_wdr_xor_w22 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 93 :: retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.wregs 22 = dmemReadWdr s.dmem padWord ∧
      s1.gprs 2 = BitVec.ofNat 32 (4 * word_salt) ∧
      s1.gprs 10 = BitVec.ofNat 32 (4 * word_msg_s0) ∧
      s1.gprs 11 = BitVec.ofNat 32 (4 * word_msg_s1) ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 5 → r ≠ 10 → r ≠ 11 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdfProg_84)
          (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_85)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_86)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_87)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_88)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_89)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_90)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnLid_noinc (hp := hkdfProg_91)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_92)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have ha_p : addrOffset (BitVec.ofNat 32 (4 * padWord)) 0 / 4 = padWord :=
        addrOffset_word_zero padWord (by omega)
      refine ⟨rfl, rfl, rfl, by rw [hcs], rfl, rfl, ?_,
              by simp [setX]; decide, by simp [setX]; decide, by simp [setX]; decide,
              fun r h2 h5 h10 h11 => by simp [setX, h2, h5, h10, h11]⟩
      simp [setW, setX, hx12, ha_p]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hw22_1, hx2_1, hx10_1, hx11_1, hg1⟩
  have h2 := mask_unmasked_wdr_xor_w22_spec o _ word_salt word_msg_s0 word_msg_s1 93 (retPc :: cs)
    (by decide) (by decide) (by decide) (Or.inl (by decide))
    hpc1 hh1 hf1 hcs1 (by decide) (by rw [hls1]; exact hls_sub 295 308 (by decide) (by decide)) hx2_1 hx10_1 hx11_1
  dsimp only at h2
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hw22_2, hxor2, hdm2, hx2_2, hx10_2, hx11_2, hg2⟩
  -- Step 93: jal x0, mask_unmasked_wdr_xor_w22
  have h3 :
      let s3 := runN hkdfProg o 1 (runN hkdfProg o 13 (runN hkdfProg o 9 s))
      s3.pc = pc_mask_unmasked_wdr_xor_w22 ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = retPc :: cs ∧ s3.loopStack = s.loopStack ∧
      s3.dmem = (runN hkdfProg o 13 (runN hkdfProg o 9 s)).dmem ∧
      s3.wregs = (runN hkdfProg o 13 (runN hkdfProg o 9 s)).wregs ∧
      s3.gprs = (runN hkdfProg o 13 (runN hkdfProg o 9 s)).gprs := by
    dsimp only
    have hls2' : LoopEndOutside (runN hkdfProg o 13 (runN hkdfProg o 9 s)).loopStack 84 308 := by
      rw [hls2, hls1]; exact hls
    rw [runN_succ, step_jal_jump hh2 hf2 (by rw [hpc2]; exact hkdfProg_93)
          (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, hcs2, by rw [hls2, hls1], rfl, rfl, rfl⟩
  dsimp only at h3
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hw3, hg3⟩
  have h4 := mask_unmasked_wdr_xor_w22_spec o _ (word_salt + 8) (word_msg_s0 + 8) (word_msg_s1 + 8) retPc cs
    (by decide) (by decide) (by decide) (Or.inl (by decide))
    hpc3 hh3 hf3 hcs3 hret (by rw [hls3]; exact hls_sub 295 308 (by decide) (by decide))
    (by rw [hg3, hx2_2]) (by rw [hg3, hx10_2]) (by rw [hg3, hx11_2])
  dsimp only at h4
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, _hw22_4, hxor4, hdm4, _hx2_4, _hx10_4, _hx11_4, hg4⟩
  refine ⟨hpc4, hh4, hf4, hcs4, by rw [hls4, hls3], ?_, ?_, ?_,
          fun r h2 h3 h4 h5 h10 h11 => by rw [hg4 r h2 h3 h4 h10 h11, hg3, hg2 r h2 h3 h4 h10 h11, hg1 r h2 h5 h10 h11]⟩
  · have hm0 : dmemReadWdr (runN hkdfProg o 13 (runN hkdfProg o 1 (runN hkdfProg o 13 (runN hkdfProg o 9 s)))).dmem word_msg_s0 =
        dmemReadWdr (runN hkdfProg o 13 (runN hkdfProg o 9 s)).dmem word_msg_s0 := by
      exact dmemReadWdr_congr _ (fun j hj => by rw [hdm4 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)), hdm3])
    have hm1 : dmemReadWdr (runN hkdfProg o 13 (runN hkdfProg o 1 (runN hkdfProg o 13 (runN hkdfProg o 9 s)))).dmem word_msg_s1 =
        dmemReadWdr (runN hkdfProg o 13 (runN hkdfProg o 9 s)).dmem word_msg_s1 := by
      exact dmemReadWdr_congr _ (fun j hj => by rw [hdm4 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm3])
    rw [hm0, hm1, hxor2, hdm1, hw22_1]
  · rw [hxor4, hdm3, hw3, hw22_2, hw22_1]
    have hs8 : dmemReadWdr (runN hkdfProg o 13 (runN hkdfProg o 9 s)).dmem (word_salt + 8) =
        dmemReadWdr s.dmem (word_salt + 8) := by
      exact dmemReadWdr_congr _ (fun j hj => by rw [hdm2 _ (Or.inl (by unfold word_salt word_msg_s0; omega)) (Or.inl (by unfold word_salt word_msg_s1; omega)), hdm1])
    rw [hs8]
  · intro i hi0 hi1
    rw [hdm4 i (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega), hdm3,
        hdm2 i (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega), hdm1]

-- ============================================================================
-- 7. `prepare_prk_key_block` (pc 94..106, 43 insns)
-- ============================================================================

theorem prepare_prk_key_block_spec (o : Oracles) (s : State)
    (padWord retPc : Nat) (cs : List Nat)
    (hpad : padWord < 104)
    (hpc : s.pc = pc_prepare_prk_key_block)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 94 308)
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * padWord)) :
    let s' := runN hkdfProg o 43 s
    let padVal := dmemReadWdr s.dmem padWord
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    dmemReadWdr s'.dmem word_msg_s0 ^^^ dmemReadWdr s'.dmem word_msg_s1 =
      dmemReadWdr s.dmem word_prk_s0 ^^^ dmemReadWdr s.dmem word_prk_s1 ^^^ padVal ∧
    dmemReadWdr s'.dmem (word_msg_s0 + 8) ^^^ dmemReadWdr s'.dmem (word_msg_s1 + 8) = padVal ∧
    (∀ i : Nat, (i < 336 ∨ 352 ≤ i) → (i < 384 ∨ 400 ≤ i) → s'.dmem i = s.dmem i) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → s'.gprs r = s.gprs r) := by
  change s.pc = 94 at hpc
  have hls_sub : ∀ a b, 94 ≤ a → b ≤ 308 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  dsimp only
  rw [show (43 : Nat) = 11 + 16 + 2 + 14 from rfl,
      runN_add (a := 11 + 16 + 2), runN_add (a := 11 + 16), runN_add (a := 11)]
  have h1 :
      let s1 := runN hkdfProg o 11 s
      s1.pc = pc_remask_shared_wdr ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 105 :: retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.wregs 22 = dmemReadWdr s.dmem padWord ∧
      s1.gprs 8 = BitVec.ofNat 32 (4 * word_prk_s0) ∧
      s1.gprs 9 = BitVec.ofNat 32 (4 * word_prk_s1) ∧
      s1.gprs 10 = BitVec.ofNat 32 (4 * word_msg_s0) ∧
      s1.gprs 11 = BitVec.ofNat 32 (4 * word_msg_s1) ∧
      (∀ r : RegIdx, r ≠ 5 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdfProg_94)
          (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_95)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_96)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_97)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_98)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_99)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_100)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_101)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_102)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnLid_noinc (hp := hkdfProg_103)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_104)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have ha_p : addrOffset (BitVec.ofNat 32 (4 * padWord)) 0 / 4 = padWord :=
        addrOffset_word_zero padWord (by omega)
      refine ⟨rfl, rfl, rfl, by rw [hcs], rfl, rfl, ?_,
              by simp [setX]; decide, by simp [setX]; decide,
              by simp [setX]; decide, by simp [setX]; decide,
              fun r h5 h8 h9 h10 h11 => by simp [setX, h5, h8, h9, h10, h11]⟩
      simp [setW, setX, hx12, ha_p]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hw22_1, hx8_1, hx9_1, hx10_1, hx11_1, hg1⟩
  have h2 := remask_shared_wdr_spec o _ word_prk_s0 word_prk_s1 word_msg_s0 word_msg_s1 105 (retPc :: cs)
    (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))
    hpc1 hh1 hf1 hcs1 (by decide) (by rw [hls1]; exact hls_sub 279 294 (by decide) (by decide))
    hx8_1 hx9_1 hx10_1 hx11_1
  dsimp only at h2
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, _hw22_2, hxor2, hdm2, _hx8_2, _hx9_2, hx10_2, hx11_2, hg2⟩
  -- 105: addi x2, x12, 0; 106: jal x0, mask_unmasked_wdr
  have h3 :
      let s3 := runN hkdfProg o 2 (runN hkdfProg o 16 (runN hkdfProg o 11 s))
      s3.pc = pc_mask_unmasked_wdr ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = retPc :: cs ∧ s3.loopStack = s.loopStack ∧
      s3.dmem = (runN hkdfProg o 16 (runN hkdfProg o 11 s)).dmem ∧
      s3.gprs 2 = BitVec.ofNat 32 (4 * padWord) ∧
      s3.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 8)) ∧
      s3.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 8)) ∧
      (∀ r : RegIdx, r ≠ 2 → s3.gprs r = (runN hkdfProg o 16 (runN hkdfProg o 11 s)).gprs r) := by
    dsimp only
    have hls2' : LoopEndOutside (runN hkdfProg o 16 (runN hkdfProg o 11 s)).loopStack 94 308 := by
      rw [hls2, hls1]; exact hls
    have hx12_2 : (runN hkdfProg o 16 (runN hkdfProg o 11 s)).gprs 12 = BitVec.ofNat 32 (4 * padWord) := by
      rw [hg2 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hg1 12 (by decide) (by decide) (by decide) (by decide) (by decide), hx12]
    rw [runN_succ, step_addi_reg hh2 hf2 (by rw [hpc2]; exact hkdfProg_105)
          (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    dsimp only [advanceMai]; rw [hpc2]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_jump (hp := hkdfProg_106)]
    · rw [runN_zero]; dsimp only [advanceMai]
      exact ⟨rfl, rfl, rfl, hcs2, by rw [hls2, hls1], rfl,
             by simp [setX, hx12_2], by simp [setX, hx10_2], by simp [setX, hx11_2],
             fun r h2 => by simp [setX, h2]⟩
    · rfl
    · rfl
    · dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide)
  dsimp only at h3
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hx2_3, hx10_3, hx11_3, hg3⟩
  have h4 := mask_unmasked_wdr_spec o _ padWord (word_msg_s0 + 8) (word_msg_s1 + 8) retPc cs
    (by omega) (by decide) (by decide) (Or.inl (by decide))
    hpc3 hh3 hf3 hcs3 hret (by rw [hls3]; exact hls_sub 295 308 (by decide) (by decide))
    hx2_3 hx10_3 hx11_3
  dsimp only at h4
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, hxor4, hdm4, _hx2_4, _hx10_4, _hx11_4, hg4⟩
  refine ⟨hpc4, hh4, hf4, hcs4, by rw [hls4, hls3], ?_, ?_, ?_,
          fun r h2 h3 h4 h5 h8 h9 h10 h11 => by
            rw [hg4 r h2 h3 h4 h10 h11, hg3 r h2, hg2 r h3 h4 h8 h9 h10 h11, hg1 r h5 h8 h9 h10 h11]⟩
  · have hm0 : dmemReadWdr (runN hkdfProg o 14 (runN hkdfProg o 2 (runN hkdfProg o 16 (runN hkdfProg o 11 s)))).dmem word_msg_s0 =
        dmemReadWdr (runN hkdfProg o 16 (runN hkdfProg o 11 s)).dmem word_msg_s0 := by
      exact dmemReadWdr_congr _ (fun j hj => by rw [hdm4 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)), hdm3])
    have hm1 : dmemReadWdr (runN hkdfProg o 14 (runN hkdfProg o 2 (runN hkdfProg o 16 (runN hkdfProg o 11 s)))).dmem word_msg_s1 =
        dmemReadWdr (runN hkdfProg o 16 (runN hkdfProg o 11 s)).dmem word_msg_s1 := by
      exact dmemReadWdr_congr _ (fun j hj => by rw [hdm4 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm3])
    rw [hm0, hm1, hxor2, hdm1, hw22_1]
  · rw [hxor4, hdm3]
    exact dmemReadWdr_congr _ (fun j hj => by rw [hdm2 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm1])
  · intro i hi0 hi1
    rw [hdm4 i (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega), hdm3,
        hdm2 i (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega), hdm1]

end OtbnHkdf.HkdfSubroutines
