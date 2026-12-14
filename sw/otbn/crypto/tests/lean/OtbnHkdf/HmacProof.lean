-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  Machine-checked Hoare specifications of:
    1. `write_info_and_counter` (pc 107..146) for ALL `0 ≤ infoLen ≤ 86` and `1 ≤ counter ≤ 8`
    2. `hmac_sha256_inner` (pc 147..255 + sha256_masked) for ALL `0 ≤ msgLen ≤ 119` (both 2-block and 3-block padding)
    3. `hmac_sha256_outer` (pc 256..278 + sha256_masked)
-/
import OtbnHkdf.Spec
import OtbnHkdf.OtbnISA
import OtbnHkdf.Program
import OtbnHkdf.Lemmas
import OtbnHkdf.SymExec
import OtbnHkdf.SymExecExtra
import OtbnHkdf.Sha256BlockProof
import OtbnHkdf.HkdfSubroutines

namespace OtbnHkdf.HmacProof
open OtbnHkdf.ISA
open OtbnHkdf.Program
open OtbnHkdf.Spec hiding Word32
open OtbnHkdf.Lemmas
open OtbnHkdf.SymExec
open OtbnHkdf.SymExec.StepRules
open OtbnHkdf.Sha256BlockProof
open OtbnHkdf.HkdfSubroutines

-- ============================================================================
-- 0. Top-level bitvector & padding lemmas (0 local context, instant bv_decide)
-- ============================================================================

theorem bv32_ofInt_sub4 (r : Int) :
    BitVec.ofInt 32 r + 0xfffffffc#32 = BitVec.ofInt 32 (r - 4) := by
  have h : (0xfffffffc#32 : Word32) = BitVec.ofInt 32 (-4) := by decide
  rw [h, ← BitVec.ofInt_add]
  congr 1

theorem bv32_ofNat_sub1_pos (k : Nat) (hk : 1 ≤ k) :
    BitVec.ofNat 32 k + 0xffffffff#32 = BitVec.ofNat 32 (k - 1) := by
  have h1 : BitVec.ofNat 32 k = BitVec.ofNat 32 (k - 1) + 1#32 := by
    rw [show (1#32 : Word32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  rw [h1, BitVec.add_assoc]
  have h0 : (1#32 : Word32) + 0xffffffff#32 = 0#32 := by decide
  rw [h0, BitVec.add_zero]

theorem bv32_add_4 (w : Nat) :
    BitVec.ofNat 32 (4 * w) + 4#32 = BitVec.ofNat 32 (4 * (w + 1)) := by
  rw [show (4#32 : Word32) = BitVec.ofNat 32 4 from rfl, ← BitVec.ofNat_add]
  congr 1

theorem bv32_sign_nonneg (r : Int) (hlo : 0 ≤ r) (hhi : r < 2 ^ 31) :
    (BitVec.ofInt 32 r >>> 31) = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, BitVec.toNat_zero]
  have hpow : ((2 ^ 32 : Nat) : Int) = 4294967296 := rfl
  rw [hpow]; omega

theorem bv32_sign_neg (r : Int) (hlo : -(2 ^ 31) ≤ r) (hhi : r < 0) :
    (BitVec.ofInt 32 r >>> 31) = 1#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt]
  have hpow : ((2 ^ 32 : Nat) : Int) = 4294967296 := rfl
  have h1 : (1#32 : Word32).toNat = 1 := rfl
  rw [hpow, h1]; omega

theorem bv32_ofInt_eq_ofNat (n : Nat) :
    BitVec.ofInt 32 (n : Int) = BitVec.ofNat 32 n := rfl

theorem partial_info_word_bytes_0 (ctr : Nat) (hc : ctr < 256) (j : Nat) (hj : j < 4) :
    ((BitVec.ofNat 32 ctr >>> (j * 8)).truncate 8) =
      if j = 0 then BitVec.ofNat 8 ctr else 0#8 := by
  have hle : BitVec.ofNat 32 ctr = (BitVec.ofNat 8 ctr).zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth]
    omega
  rw [hle]
  generalize BitVec.ofNat 8 ctr = b
  match j with
  | 0 => bv_decide
  | 1 => bv_decide
  | 2 => bv_decide
  | 3 => bv_decide
  | n + 4 => omega

theorem partial_info_word_bytes_1 (w : Word32) (ctr : Nat) (hc : ctr < 256) (j : Nat) (hj : j < 4) :
    ((((w &&& 0x000000ff#32) ||| (BitVec.ofNat 32 ctr <<< 8)) >>> (j * 8)).truncate 8) =
      if j < 1 then ((w >>> (j * 8)).truncate 8)
      else if j = 1 then BitVec.ofNat 8 ctr else 0#8 := by
  have hle : BitVec.ofNat 32 ctr = (BitVec.ofNat 8 ctr).zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  rw [hle]; generalize BitVec.ofNat 8 ctr = b
  match j with
  | 0 => bv_decide
  | 1 => bv_decide
  | 2 => bv_decide
  | 3 => bv_decide
  | n + 4 => omega

theorem partial_info_word_bytes_2 (w : Word32) (ctr : Nat) (hc : ctr < 256) (j : Nat) (hj : j < 4) :
    ((((w &&& 0x0000ffff#32) ||| (BitVec.ofNat 32 ctr <<< 16)) >>> (j * 8)).truncate 8) =
      if j < 2 then ((w >>> (j * 8)).truncate 8)
      else if j = 2 then BitVec.ofNat 8 ctr else 0#8 := by
  have hle : BitVec.ofNat 32 ctr = (BitVec.ofNat 8 ctr).zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  rw [hle]; generalize BitVec.ofNat 8 ctr = b
  match j with
  | 0 => bv_decide
  | 1 => bv_decide
  | 2 => bv_decide
  | 3 => bv_decide
  | n + 4 => omega

theorem partial_info_word_bytes_3 (w : Word32) (ctr : Nat) (hc : ctr < 256) (j : Nat) (hj : j < 4) :
    ((((w &&& 0x00ffffff#32) ||| (BitVec.ofNat 32 ctr <<< 24)) >>> (j * 8)).truncate 8) =
      if j < 3 then ((w >>> (j * 8)).truncate 8)
      else if j = 3 then BitVec.ofNat 8 ctr else 0#8 := by
  have hle : BitVec.ofNat 32 ctr = (BitVec.ofNat 8 ctr).zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  rw [hle]; generalize BitVec.ofNat 8 ctr = b
  match j with
  | 0 => bv_decide
  | 1 => bv_decide
  | 2 => bv_decide
  | 3 => bv_decide
  | n + 4 => omega

theorem hmac_pad_mask_cancel (s0 s1 old m p : Word32) :
    ((((s0 &&& m) ||| (old &&& (m ^^^ 0xffffffff#32))) ^^^ p) ^^^
      ((s1 &&& m) ||| (old &&& (m ^^^ 0xffffffff#32)))) =
    (((s0 ^^^ s1) &&& m) ^^^ p) := by
  bv_decide

theorem hmac_pad_word_bytes_0 (j : Nat) (hj : j < 4) :
    ((0x00000080#32 >>> (j * 8)).truncate 8) = if j = 0 then 0x80#8 else 0#8 := by
  match j with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | n + 4 => omega

theorem hmac_pad_word_bytes_1 (w : Word32) (j : Nat) (hj : j < 4) :
    ((((w &&& 0x000000ff#32) ^^^ 0x00008000#32) >>> (j * 8)).truncate 8) =
      if j < 1 then ((w >>> (j * 8)).truncate 8)
      else if j = 1 then 0x80#8 else 0#8 := by
  match j with
  | 0 => bv_decide
  | 1 => bv_decide
  | 2 => bv_decide
  | 3 => bv_decide
  | n + 4 => omega

theorem hmac_pad_word_bytes_2 (w : Word32) (j : Nat) (hj : j < 4) :
    ((((w &&& 0x0000ffff#32) ^^^ 0x00800000#32) >>> (j * 8)).truncate 8) =
      if j < 2 then ((w >>> (j * 8)).truncate 8)
      else if j = 2 then 0x80#8 else 0#8 := by
  match j with
  | 0 => bv_decide
  | 1 => bv_decide
  | 2 => bv_decide
  | 3 => bv_decide
  | n + 4 => omega

theorem hmac_pad_word_bytes_3 (w : Word32) (j : Nat) (hj : j < 4) :
    ((((w &&& 0x00ffffff#32) ^^^ 0x80000000#32) >>> (j * 8)).truncate 8) =
      if j < 3 then ((w >>> (j * 8)).truncate 8)
      else if j = 3 then 0x80#8 else 0#8 := by
  match j with
  | 0 => bv_decide
  | 1 => bv_decide
  | 2 => bv_decide
  | 3 => bv_decide
  | n + 4 => omega

theorem hmac_bitlen_word_bytes (msgLen : Nat) (hml : msgLen ≤ 119) (j : Nat) (hj : j < 4) :
    let x7 : Word32 := (BitVec.ofNat 32 msgLen + 0x40#32) <<< 3
    let x8 : Word32 := (x7 <<< 24) ||| (((x7 >>> 8) &&& 0xff#32) <<< 16)
    let bitLen : BitVec 64 := BitVec.ofNat 64 ((64 + msgLen) * 8)
    ((x8 >>> (j * 8)).truncate 8) =
      match j with
      | 0 => (bitLen >>> 24).truncate 8
      | 1 => (bitLen >>> 16).truncate 8
      | 2 => (bitLen >>> 8).truncate 8
      | _ => bitLen.truncate 8 := by
  have hx7 : (BitVec.ofNat 32 msgLen + 0x40#32) <<< 3 = BitVec.ofNat 32 ((64 + msgLen) * 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  dsimp only
  rw [hx7]
  have hsmall : (64 + msgLen) * 8 < 2 ^ 16 := by omega
  have heq32 : BitVec.ofNat 32 ((64 + msgLen) * 8) = (BitVec.ofNat 16 ((64 + msgLen) * 8)).zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  have heq64 : BitVec.ofNat 64 ((64 + msgLen) * 8) = (BitVec.ofNat 16 ((64 + msgLen) * 8)).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  rw [heq32, heq64]
  generalize BitVec.ofNat 16 ((64 + msgLen) * 8) = b16
  match j with
  | 0 => bv_decide
  | 1 => bv_decide
  | 2 => bv_decide
  | 3 => bv_decide
  | n + 4 => omega

theorem hmac_bitlen_hi_zero (msgLen : Nat) (hml : msgLen ≤ 119) (j : Nat) (hj : j < 4) :
    let bitLen : BitVec 64 := BitVec.ofNat 64 ((64 + msgLen) * 8)
    ((bitLen >>> ((7 - j) * 8)).truncate 8) = 0#8 := by
  have hsmall : (64 + msgLen) * 8 < 2 ^ 16 := by omega
  have heq64 : BitVec.ofNat 64 ((64 + msgLen) * 8) = (BitVec.ofNat 16 ((64 + msgLen) * 8)).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  dsimp only; rw [heq64]
  generalize BitVec.ofNat 16 ((64 + msgLen) * 8) = b16
  match j with
  | 0 => bv_decide
  | 1 => bv_decide
  | 2 => bv_decide
  | 3 => bv_decide
  | n + 4 => omega

/-- Exact byte-wise characterization of `sha256Pad (keyBlock ++ msg)` for `|keyBlock| = 64`, `|msg| ≤ 119`. -/
theorem sha256Pad_key64_len (keyBlock msg : List Byte)
    (hk : keyBlock.length = 64) (hm : msg.length ≤ 119) :
    (sha256Pad (keyBlock ++ msg)).length = (if msg.length < 56 then 2 else 3) * 64 := by
  unfold sha256Pad
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, hk]
  by_cases h : msg.length < 56 <;> simp [h] <;> split <;> omega

theorem sha256Pad_key64_getD (keyBlock msg : List Byte)
    (hk : keyBlock.length = 64) (hm : msg.length ≤ 119)
    (i : Nat) (hi : i < (if msg.length < 56 then 2 else 3) * 64) :
    let totalBytes := (if msg.length < 56 then 2 else 3) * 64
    let bitLen : BitVec 64 := BitVec.ofNat 64 ((64 + msg.length) * 8)
    (sha256Pad (keyBlock ++ msg)).getD i 0#8 =
      if i < 64 then keyBlock.getD i 0#8
      else if i < 64 + msg.length then msg.getD (i - 64) 0#8
      else if i = 64 + msg.length then 0x80#8
      else if i < totalBytes - 4 then 0#8
      else
        match i - (totalBytes - 4) with
        | 0 => (bitLen >>> 24).truncate 8
        | 1 => (bitLen >>> 16).truncate 8
        | 2 => (bitLen >>> 8).truncate 8
        | _ => bitLen.truncate 8 := by
  unfold sha256Pad
  dsimp only
  have hlen_km : (keyBlock ++ msg).length = 64 + msg.length := by simp [hk]
  rw [hlen_km]
  let rem := (64 + msg.length + 1) % 64
  let zc := if rem ≤ 56 then 56 - rem else 64 + 56 - rem
  have hzc_eq : 64 + msg.length + 1 + zc = (if msg.length < 56 then 2 else 3) * 64 - 8 := by
    dsimp only [zc, rem]; split <;> split <;> omega
  have hlt1 : (if i < 64 then keyBlock.getD i 0#8
               else if i < 64 + msg.length then msg.getD (i - 64) 0#8
               else if i = 64 + msg.length then 0x80#8
               else if i < (if msg.length < 56 then 2 else 3) * 64 - 4 then 0#8
               else match i - ((if msg.length < 56 then 2 else 3) * 64 - 4) with
                    | 0 => ((BitVec.ofNat 64 ((64 + msg.length) * 8)) >>> 24).truncate 8
                    | 1 => ((BitVec.ofNat 64 ((64 + msg.length) * 8)) >>> 16).truncate 8
                    | 2 => ((BitVec.ofNat 64 ((64 + msg.length) * 8)) >>> 8).truncate 8
                    | _ => (BitVec.ofNat 64 ((64 + msg.length) * 8)).truncate 8) = _ := rfl
  -- Direct case split on the 5 intervals of `i`
  have hget_app : ∀ (a b : List Byte) (idx : Nat),
      (a ++ b).getD idx 0#8 = if idx < a.length then a.getD idx 0#8 else b.getD (idx - a.length) 0#8 := by
    intro a b idx
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
    split <;> rfl
  rw [hget_app, hget_app, hget_app, hget_app]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, hk]
  have hzc_def : (if (64 + msg.length + 1) % 64 ≤ 56 then 56 - (64 + msg.length + 1) % 64 else 64 + 56 - (64 + msg.length + 1) % 64) = zc := rfl
  rw [hzc_def]
  by_cases h1 : i < 64
  · have h1a : i < 64 + msg.length := by omega
    have h1b : i < 64 + msg.length + 1 := by omega
    have h1c : i < 64 + msg.length + 1 + zc := by omega
    simp [h1, h1a, h1b, h1c]
  · by_cases h2 : i < 64 + msg.length
    · have h2b : i < 64 + msg.length + 1 := by omega
      have h2c : i < 64 + msg.length + 1 + zc := by omega
      simp [h1, h2, h2b, h2c]
    · by_cases h3 : i = 64 + msg.length
      · have h3b : i < 64 + msg.length + 1 := by omega
        have h3c : 64 + msg.length < 64 + msg.length + 1 + zc := by omega
        simp [h3, h3c]; omega
      · have h3b : ¬(i < 64 + msg.length + 1) := by omega
        by_cases h4 : i < 64 + msg.length + 1 + zc
        · have h4' : i < (if msg.length < 56 then 2 else 3) * 64 - 4 := by omega
          have hrep : (List.replicate zc (0#8 : Byte))[i - (64 + msg.length + 1)]?.getD 0#8 = 0#8 := by
            rw [List.getElem?_eq_getElem (by simp; omega)]; simp
          simp [h1, h2, h3, h3b, h4, h4', hrep]
        · have hidx8 : i - (64 + msg.length + 1 + zc) < 8 := by omega
          simp only [h1, h2, h3, h3b, h4, ite_false]
          have hsub : i - (64 + msg.length + 1 + zc) = i - ((if msg.length < 56 then 2 else 3) * 64 - 8) := by
            rw [hzc_eq]
          rw [hsub]
          by_cases h5 : i < (if msg.length < 56 then 2 else 3) * 64 - 4
          · simp only [h5, ite_true]
            let k := i - ((if msg.length < 56 then 2 else 3) * 64 - 8)
            have hk_eq : i - ((if msg.length < 56 then 2 else 3) * 64 - 8) = k := rfl
            rw [hk_eq]
            have hk4 : k < 4 := by omega
            have hhi := hmac_bitlen_hi_zero msg.length hm k hk4
            dsimp only at hhi
            match hkm : k with
            | 0 => simp [List.getD_eq_getElem?_getD]; simpa [hkm] using hhi
            | 1 => simp [List.getD_eq_getElem?_getD]; simpa [hkm] using hhi
            | 2 => simp [List.getD_eq_getElem?_getD]; simpa [hkm] using hhi
            | 3 => simp [List.getD_eq_getElem?_getD]; simpa [hkm] using hhi
            | n + 4 => omega
          · simp only [h5, ite_false]
            let k := i - ((if msg.length < 56 then 2 else 3) * 64 - 4)
            have hk_eq : i - ((if msg.length < 56 then 2 else 3) * 64 - 4) = k := rfl
            have hk4 : k < 4 := by omega
            have hk8 : i - ((if msg.length < 56 then 2 else 3) * 64 - 8) = 4 + k := by omega
            rw [hk8, hk_eq]
            match k with
            | 0 => simp [List.getD_eq_getElem?_getD]
            | 1 => simp [List.getD_eq_getElem?_getD]
            | 2 => simp [List.getD_eq_getElem?_getD]
            | 3 => simp [List.getD_eq_getElem?_getD]
            | n + 4 => omega

-- ============================================================================
-- 1. `write_info_and_counter` (pc 107..146)
-- ============================================================================

private theorem write_info_next (o : Oracles) (s : State)
    (dstW infoW remLoops : Nat) (remBytes : Int)
    (hrem : 1 ≤ remLoops) (hrem_hi : remLoops ≤ 22)
    (hpc : s.pc = 141) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 107 146)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * dstW))
    (hx18 : s.gprs 18 = BitVec.ofNat 32 (4 * infoW))
    (hx15 : s.gprs 15 = BitVec.ofInt 32 remBytes)
    (hx21 : s.gprs 21 = BitVec.ofNat 32 remLoops) :
    let s' := runN hkdfProg o 5 s
    s'.pc = (if remLoops > 1 then 114 else 146) ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧ s'.dmem = s.dmem ∧
    s'.gprs 2 = BitVec.ofNat 32 (4 * (dstW + 1)) ∧
    s'.gprs 18 = BitVec.ofNat 32 (4 * (infoW + 1)) ∧
    s'.gprs 15 = BitVec.ofInt 32 (remBytes - 4) ∧
    s'.gprs 21 = BitVec.ofNat 32 (remLoops - 1) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 15 → r ≠ 18 → r ≠ 21 → s'.gprs r = s.gprs r) := by
  dsimp only
  rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdfProg_141)
        (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_142)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_143)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_144)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bne_zero (hp := hkdfProg_145)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  have hx21' : BitVec.ofNat 32 remLoops + 0xffffffff#32 = BitVec.ofNat 32 (remLoops - 1) :=
    bv32_ofNat_sub1_pos remLoops hrem
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl,
          by simp [setX, hx2, bv32_add_4],
          by simp [setX, hx18, bv32_add_4],
          by simp [setX, hx15, bv32_ofInt_sub4],
          by simp [setX, hx21, hx21'],
          fun r h2 h15 h18 h21 => by simp [setX, h2, h15, h18, h21]⟩
  simp [setX, hx21, hx21']
  by_cases hgt : remLoops > 1
  · simp [hgt]; intro h; have hv := congrArg BitVec.toNat h; simp at hv; omega
  · have heq : remLoops - 1 = 0 := by omega
    simp [hgt, heq]

private theorem write_info_partial_step1 (o : Oracles) (s : State) (infoW rem ctr : Nat)
    (hinfoW : infoW < 1024) (hrem : rem = 1 ∨ rem = 2 ∨ rem = 3)
    (hpc : s.pc = 122) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 107 146)
    (hx15 : s.gprs 15 = BitVec.ofNat 32 rem)
    (hx18 : s.gprs 18 = BitVec.ofNat 32 (4 * infoW))
    (hx24 : s.gprs 24 = BitVec.ofNat 32 ctr) :
    let s1 := runN hkdfProg o 6 s
    s1.pc = (if rem = 1 then 138 else 130) ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
    s1.gprs 5 = s.dmem infoW ∧
    s1.gprs 7 = 0x000000ff#32 ∧
    s1.gprs 8 = BitVec.ofNat 32 ctr <<< 8 ∧
    s1.gprs 17 = BitVec.ofNat 32 (rem - 1) ∧
    (∀ r : RegIdx, r ≠ 5 → r ≠ 7 → r ≠ 8 → r ≠ 17 → s1.gprs r = s.gprs r) := by
  dsimp only
  have ha_i : addrOffset (BitVec.ofNat 32 (4 * infoW)) 0 / 4 = infoW := addrOffset_word_zero infoW hinfoW
  have hne0 : (BitVec.ofNat 32 rem != 0#32) = true := by rcases hrem with rfl | rfl | rfl <;> decide
  have hsub1 : BitVec.ofNat 32 rem + 0xffffffff#32 = BitVec.ofNat 32 (rem - 1) := by rcases hrem with rfl | rfl | rfl <;> decide
  rw [runN_succ, step_bne_zero hh hf (by rw [hpc]; exact hkdfProg_122)
        (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  rw [hx15, hne0]; dsimp only [advanceMai]; simp only [ite_true]
  rw [runN_succ, step_lw (hp := hkdfProg_125)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_126)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_127)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_slli (hp := hkdfProg_128)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_beq_zero (hp := hkdfProg_129)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl,
          by simp [setX, hx18, ha_i],
          by simp [setX],
          by simp [setX, hx24],
          by simp [setX, hx15, hsub1],
          fun r h5 h7 h8 h17 => by simp [setX, h5, h7, h8, h17]⟩
  simp [setX, hx15, hsub1]
  rcases hrem with rfl | rfl | rfl <;> decide

private theorem write_info_partial_step2 (o : Oracles) (s : State) (rem ctr : Nat)
    (hrem : rem = 2 ∨ rem = 3)
    (hpc : s.pc = 130) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 107 146)
    (hx15 : s.gprs 15 = BitVec.ofNat 32 rem)
    (hx24 : s.gprs 24 = BitVec.ofNat 32 ctr) :
    let s1 := runN hkdfProg o 5 s
    s1.pc = (if rem = 2 then 138 else 135) ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
    s1.gprs 7 = 0x0000ffff#32 ∧
    s1.gprs 8 = BitVec.ofNat 32 ctr <<< 16 ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 8 → r ≠ 17 → s1.gprs r = s.gprs r) := by
  dsimp only
  rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdfProg_130)
        (by decide) (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdfProg_131)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_132)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_slli (hp := hkdfProg_133)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_beq_zero (hp := hkdfProg_134)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl,
          by simp [setX],
          by simp [setX, hx24],
          fun r h7 h8 h17 => by simp [setX, h7, h8, h17]⟩
  have hsub2 : (2#32 : Word32) + 0xfffffffe#32 = 0#32 := by decide
  have hsub3 : (3#32 : Word32) + 0xfffffffe#32 = 1#32 := by decide
  rcases hrem with rfl | rfl <;> simp [setX, hx15, hsub2, hsub3]

private theorem write_info_partial_step3 (o : Oracles) (s : State) (ctr : Nat)
    (hpc : s.pc = 135) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 107 146)
    (hx24 : s.gprs 24 = BitVec.ofNat 32 ctr) :
    let s1 := runN hkdfProg o 3 s
    s1.pc = 138 ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
    s1.gprs 7 = 0x00ffffff#32 ∧
    s1.gprs 8 = BitVec.ofNat 32 ctr <<< 24 ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 8 → s1.gprs r = s.gprs r) := by
  dsimp only
  rw [runN_succ, step_lui hh hf (by rw [hpc]; exact hkdfProg_135)
        (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_136)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_slli (hp := hkdfProg_137)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [setX], by simp [setX, hx24], fun r h7 h8 => by simp [setX, h7, h8]⟩

private theorem write_info_partial_finish (o : Oracles) (s : State) (dstW : Nat) (v5 v7 v8 : Word32)
    (hdstW : dstW < 1024)
    (hpc : s.pc = 138) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 107 146)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * dstW))
    (hx5 : s.gprs 5 = v5) (hx7 : s.gprs 7 = v7) (hx8 : s.gprs 8 = v8) :
    let s1 := runN hkdfProg o 3 s
    s1.pc = 141 ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧
    s1.dmem = dmemWriteWord s.dmem dstW ((v5 &&& v7) ||| v8) ∧
    (∀ r : RegIdx, r ≠ 5 → s1.gprs r = s.gprs r) := by
  dsimp only
  have ha_d : addrOffset (BitVec.ofNat 32 (4 * dstW)) 0 / 4 = dstW := addrOffset_word_zero dstW hdstW
  rw [runN_succ, step_and hh hf (by rw [hpc]; exact hkdfProg_138)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_or (hp := hkdfProg_139)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_sw (hp := hkdfProg_140)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [setX, hx2, hx5, hx7, hx8, ha_d], fun r h5 => by simp [setX, h5]⟩

/-- One iteration of `.L_info_word_loop` (pc 114 -> 141), handling all 6 cases of `rem = infoLen - 4*k`. -/
private theorem write_info_word_body (o : Oracles) (s : State)
    (dstW infoW infoLen k ctr : Nat)
    (hdstW : dstW < 1024) (hinfoW : infoW < 1024)
    (hilen : infoLen ≤ 86) (hk : k < 22) (hctr : ctr < 256)
    (hpc : s.pc = 114) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 107 146)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * dstW))
    (hx18 : s.gprs 18 = BitVec.ofNat 32 (4 * infoW))
    (hx15 : s.gprs 15 = BitVec.ofInt 32 ((infoLen : Int) - 4 * (k : Int)))
    (hx24 : s.gprs 24 = BitVec.ofNat 32 ctr)
    (hzero : s.dmem dstW = 0#32) :
    ∃ n : Nat,
      let s' := runN hkdfProg o n s
      s'.pc = 141 ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
      (∀ w, w ≠ dstW → s'.dmem w = s.dmem w) ∧
      (∀ j, j < 4 →
        ((s'.dmem dstW >>> (j * 8)).truncate 8) =
          if 4 * k + j < infoLen then ((s.dmem infoW >>> (j * 8)).truncate 8)
          else if 4 * k + j = infoLen then BitVec.ofNat 8 ctr
          else 0#8) ∧
      (∀ r : RegIdx, r ≠ 5 → r ≠ 7 → r ≠ 8 → r ≠ 17 → s'.gprs r = s.gprs r) := by
  have ha_d : addrOffset (BitVec.ofNat 32 (4 * dstW)) 0 / 4 = dstW := addrOffset_word_zero dstW hdstW
  have ha_i : addrOffset (BitVec.ofNat 32 (4 * infoW)) 0 / 4 = infoW := addrOffset_word_zero infoW hinfoW
  -- First 3 instructions: 114..116
  have hpref :
      let s1 := runN hkdfProg o 3 s
      s1.pc = (if 4 * k + 4 ≤ infoLen then 117 else 120) ∧
      s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      (∀ r : RegIdx, r ≠ 17 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdfProg_114)
          (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_srli (hp := hkdfProg_115)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bne_zero (hp := hkdfProg_116)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, fun r hr => by simp [setX, hr]⟩
    simp [setX, hx15, bv32_ofInt_sub4]
    by_cases hge : 4 * k + 4 ≤ infoLen
    · rw [bv32_sign_nonneg _ (by omega) (by omega)]; simp [hge]
    · rw [bv32_sign_neg _ (by omega) (by omega)]; simp [hge]
  dsimp only at hpref
  rcases hpref with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hg1⟩
  have hls1' : LoopEndOutside (runN hkdfProg o 3 s).loopStack 107 146 := by rw [hls1]; exact hls
  by_cases hge4 : 4 * k + 4 ≤ infoLen
  · -- Case 1: full word copy (117..119, 3 insns)
    simp only [hge4, ite_true] at hpc1
    refine ⟨3 + 3, ?_⟩
    dsimp only; rw [runN_add]
    rw [runN_succ, step_lw hh1 hf1 (by rw [hpc1]; exact hkdfProg_117)
          (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
    dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_sw (hp := hkdfProg_118)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_jump (hp := hkdfProg_119)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have hx2_1 : (runN hkdfProg o 3 s).gprs 2 = BitVec.ofNat 32 (4 * dstW) := by rw [hg1 2 (by decide), hx2]
      have hx18_1 : (runN hkdfProg o 3 s).gprs 18 = BitVec.ofNat 32 (4 * infoW) := by rw [hg1 18 (by decide), hx18]
      refine ⟨rfl, rfl, rfl, hcs1, hls1, ?_, ?_, fun r h5 _ _ h17 => by simp [setX, h5, hg1 r h17]⟩
      · intro w hw; simp [setX, hx2_1, ha_d, dmemWriteWord, hw, hdm1]
      · intro j hj
        have hlt : 4 * k + j < infoLen := by omega
        simp [setX, hx2_1, hx18_1, ha_d, ha_i, dmemWriteWord, hdm1, hlt]
    · rfl
    · rfl
    · dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide)
  · -- Partial or past-end: pc = 120; run 120..121 (2 insns)
    simp only [hge4, ite_false] at hpc1
    have h120 :
        let s2 := runN hkdfProg o 2 (runN hkdfProg o 3 s)
        s2.pc = (if infoLen < 4 * k then 141 else 122) ∧
        s2.halted = false ∧ s2.faulted = false ∧
        s2.callStack = s.callStack ∧ s2.loopStack = s.loopStack ∧ s2.dmem = s.dmem ∧
        (∀ r : RegIdx, r ≠ 17 → s2.gprs r = s.gprs r) := by
      dsimp only
      rw [runN_succ, step_srli hh1 hf1 (by rw [hpc1]; exact hkdfProg_120)
            (by decide) (by decide) (by decide) (by decide)
            (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
      dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_bne_zero (hp := hkdfProg_121)]
      rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      rw [runN_zero]; dsimp only [advanceMai]
      have hx15_1 : (runN hkdfProg o 3 s).gprs 15 = BitVec.ofInt 32 ((infoLen : Int) - 4 * (k : Int)) := by
        rw [hg1 15 (by decide), hx15]
      refine ⟨?_, rfl, rfl, hcs1, hls1, hdm1, fun r hr => by simp [setX, hr, hg1 r hr]⟩
      simp [setX, hx15_1]
      by_cases hneg : infoLen < 4 * k
      · rw [bv32_sign_neg _ (by omega) (by omega)]; simp [hneg]
      · rw [bv32_sign_nonneg _ (by omega) (by omega)]; simp [hneg]
    dsimp only at h120
    rcases h120 with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hg2⟩
    have hls2' : LoopEndOutside (runN hkdfProg o 2 (runN hkdfProg o 3 s)).loopStack 107 146 := by rw [hls2]; exact hls
    by_cases hneg : infoLen < 4 * k
    · -- Case 2: past end (`rem < 0`), already at pc 141!
      simp only [hneg, ite_true] at hpc2
      refine ⟨3 + 2, ?_⟩
      dsimp only; rw [runN_add]
      refine ⟨hpc2, hh2, hf2, hcs2, hls2, fun w _ => by rw [hdm2], ?_, fun r _ _ _ h17 => hg2 r h17⟩
      intro j hj
      have h1 : ¬(4 * k + j < infoLen) := by omega
      have h2 : ¬(4 * k + j = infoLen) := by omega
      rw [hdm2, hzero]; simp [h1, h2]
    · -- `0 ≤ infoLen - 4*k < 4`, so `infoLen - 4*k ∈ {0, 1, 2, 3}`
      simp only [hneg, ite_false] at hpc2
      have hrem_cases : infoLen = 4 * k ∨ infoLen = 4 * k + 1 ∨ infoLen = 4 * k + 2 ∨ infoLen = 4 * k + 3 := by omega
      rcases hrem_cases with hr0 | hr1 | hr2 | hr3
      · -- Case 3: `rem == 0` -> 122 (not taken), 123 (sw x24), 124 (jal 141) = 3 insns
        refine ⟨3 + 2 + 3, ?_⟩
        dsimp only; rw [runN_add (a := 3 + 2), runN_add (a := 3)]
        rw [runN_succ, step_bne_zero hh2 hf2 (by rw [hpc2]; exact hkdfProg_122)
              (by decide) (by decide) (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
        have hx15_0 : (runN hkdfProg o 2 (runN hkdfProg o 3 s)).gprs 15 = 0#32 := by
          rw [hg2 15 (by decide), hx15, hr0]; simp
        rw [hx15_0, hpc2]; dsimp only [advanceMai]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, Nat.reduceAdd]
        rw [runN_succ, step_sw (hp := hkdfProg_123)]
        rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_jal_jump (hp := hkdfProg_124)]
        · rw [runN_zero]; dsimp only [advanceMai]
          have hx2_2 : (runN hkdfProg o 2 (runN hkdfProg o 3 s)).gprs 2 = BitVec.ofNat 32 (4 * dstW) := by rw [hg2 2 (by decide), hx2]
          have hx24_2 : (runN hkdfProg o 2 (runN hkdfProg o 3 s)).gprs 24 = BitVec.ofNat 32 ctr := by rw [hg2 24 (by decide), hx24]
          refine ⟨rfl, rfl, rfl, hcs2, hls2, ?_, ?_, fun r _ _ _ h17 => hg2 r h17⟩
          · intro w hw; simp [hx2_2, ha_d, dmemWriteWord, hw, hdm2]
          · intro j hj
            simp only [hx2_2, hx24_2, ha_d, dmemWriteWord, ite_true, partial_info_word_bytes_0 ctr hctr j hj]
            have hlt : ¬(4 * k + j < infoLen) := by omega
            have heq : (4 * k + j = infoLen) ↔ (j = 0) := by omega
            simp [hlt, heq]
        · rfl
        · rfl
        · dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide)
      · -- Case 4: `rem == 1` (6 + 3 = 9 insns)
        have hx15_1 : (runN hkdfProg o 2 (runN hkdfProg o 3 s)).gprs 15 = BitVec.ofNat 32 1 := by
          rw [hg2 15 (by decide), hx15, hr1]
          have : ((4 * k + 1 : Nat) : Int) - 4 * (k : Int) = 1 := by omega
          rw [this]; rfl
        have hp1 := write_info_partial_step1 o (runN hkdfProg o 2 (runN hkdfProg o 3 s)) infoW 1 ctr
          hinfoW (Or.inl rfl) hpc2 hh2 hf2 hls2' hx15_1 (by rw [hg2 18 (by decide), hx18]) (by rw [hg2 24 (by decide), hx24])
        dsimp only at hp1
        rcases hp1 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hx5_3, hx7_3, hx8_3, _hx17_3, hg3⟩
        have hpf := write_info_partial_finish o _ dstW _ _ _ hdstW (by simpa using hpc3) hh3 hf3
          (by rw [hls3]; exact hls2') (by rw [hg3 2 (by decide) (by decide) (by decide) (by decide), hg2 2 (by decide), hx2])
          hx5_3 hx7_3 hx8_3
        dsimp only at hpf
        rcases hpf with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, hg4⟩
        refine ⟨3 + 2 + 6 + 3, ?_⟩
        dsimp only; rw [runN_add (a := 3 + 2 + 6), runN_add (a := 3 + 2), runN_add (a := 3)]
        refine ⟨hpc4, hh4, hf4, by rw [hcs4, hcs3, hcs2], by rw [hls4, hls3, hls2], ?_, ?_,
                fun r h5 h7 h8 h17 => by rw [hg4 r h5, hg3 r h5 h7 h8 h17, hg2 r h17]⟩
        · intro w hw; rw [hdm4, dmemWriteWord_ne _ _ _ _ hw, hdm3, hdm2]
        · intro j hj
          rw [hdm4, dmemWriteWord]; simp only [ite_true]; rw [hdm2]
          rw [partial_info_word_bytes_1 _ ctr hctr j hj]
          have h1 : (4 * k + j < infoLen) ↔ (j < 1) := by omega
          have h2 : (4 * k + j = infoLen) ↔ (j = 1) := by omega
          simp [h1, h2]
      · -- Case 5: `rem == 2` (6 + 5 + 3 = 14 insns)
        have hx15_2 : (runN hkdfProg o 2 (runN hkdfProg o 3 s)).gprs 15 = BitVec.ofNat 32 2 := by
          rw [hg2 15 (by decide), hx15, hr2]
          have : ((4 * k + 2 : Nat) : Int) - 4 * (k : Int) = 2 := by omega
          rw [this]; rfl
        have hp1 := write_info_partial_step1 o (runN hkdfProg o 2 (runN hkdfProg o 3 s)) infoW 2 ctr
          hinfoW (Or.inr (Or.inl rfl)) hpc2 hh2 hf2 hls2' hx15_2 (by rw [hg2 18 (by decide), hx18]) (by rw [hg2 24 (by decide), hx24])
        dsimp only at hp1
        rcases hp1 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hx5_3, _hx7_3, _hx8_3, hx17_3, hg3⟩
        have hp2 := write_info_partial_step2 o _ 2 ctr (Or.inl rfl) (by simpa using hpc3) hh3 hf3
          (by rw [hls3]; exact hls2') (by rw [hg3 15 (by decide) (by decide) (by decide) (by decide), hx15_2])
          (by rw [hg3 24 (by decide) (by decide) (by decide) (by decide), hg2 24 (by decide), hx24])
        dsimp only at hp2
        rcases hp2 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, hx7_4, hx8_4, hg4⟩
        have hpf := write_info_partial_finish o _ dstW _ _ _ hdstW (by simpa using hpc4) hh4 hf4
          (by rw [hls4, hls3]; exact hls2')
          (by rw [hg4 2 (by decide) (by decide) (by decide), hg3 2 (by decide) (by decide) (by decide) (by decide), hg2 2 (by decide), hx2])
          (by rw [hg4 5 (by decide) (by decide) (by decide), hx5_3]) hx7_4 hx8_4
        dsimp only at hpf
        rcases hpf with ⟨hpc5, hh5, hf5, hcs5, hls5, hdm5, hg5⟩
        refine ⟨3 + 2 + 6 + 5 + 3, ?_⟩
        dsimp only; rw [runN_add (a := 3 + 2 + 6 + 5), runN_add (a := 3 + 2 + 6), runN_add (a := 3 + 2), runN_add (a := 3)]
        refine ⟨hpc5, hh5, hf5, by rw [hcs5, hcs4, hcs3, hcs2], by rw [hls5, hls4, hls3, hls2], ?_, ?_,
                fun r h5 h7 h8 h17 => by rw [hg5 r h5, hg4 r h7 h8 h17, hg3 r h5 h7 h8 h17, hg2 r h17]⟩
        · intro w hw; rw [hdm5, dmemWriteWord_ne _ _ _ _ hw, hdm4, hdm3, hdm2]
        · intro j hj
          rw [hdm5, dmemWriteWord]; simp only [ite_true]; rw [hdm2]
          rw [partial_info_word_bytes_2 _ ctr hctr j hj]
          have h1 : (4 * k + j < infoLen) ↔ (j < 2) := by omega
          have h2 : (4 * k + j = infoLen) ↔ (j = 2) := by omega
          simp [h1, h2]
      · -- Case 6: `rem == 3` (6 + 5 + 3 + 3 = 17 insns)
        have hx15_3 : (runN hkdfProg o 2 (runN hkdfProg o 3 s)).gprs 15 = BitVec.ofNat 32 3 := by
          rw [hg2 15 (by decide), hx15, hr3]
          have : ((4 * k + 3 : Nat) : Int) - 4 * (k : Int) = 3 := by omega
          rw [this]; rfl
        have hp1 := write_info_partial_step1 o (runN hkdfProg o 2 (runN hkdfProg o 3 s)) infoW 3 ctr
          hinfoW (Or.inr (Or.inr rfl)) hpc2 hh2 hf2 hls2' hx15_3 (by rw [hg2 18 (by decide), hx18]) (by rw [hg2 24 (by decide), hx24])
        dsimp only at hp1
        rcases hp1 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hx5_3, _hx7_3, _hx8_3, hx17_3, hg3⟩
        have hp2 := write_info_partial_step2 o _ 3 ctr (Or.inr rfl) (by simpa using hpc3) hh3 hf3
          (by rw [hls3]; exact hls2') (by rw [hg3 15 (by decide) (by decide) (by decide) (by decide), hx15_3])
          (by rw [hg3 24 (by decide) (by decide) (by decide) (by decide), hg2 24 (by decide), hx24])
        dsimp only at hp2
        rcases hp2 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, _hx7_4, _hx8_4, hg4⟩
        have hp3 := write_info_partial_step3 o _ ctr (by simpa using hpc4) hh4 hf4
          (by rw [hls4, hls3]; exact hls2')
          (by rw [hg4 24 (by decide) (by decide) (by decide), hg3 24 (by decide) (by decide) (by decide) (by decide), hg2 24 (by decide), hx24])
        dsimp only at hp3
        rcases hp3 with ⟨hpc5, hh5, hf5, hcs5, hls5, hdm5, hx7_5, hx8_5, hg5⟩
        have hpf := write_info_partial_finish o _ dstW _ _ _ hdstW hpc5 hh5 hf5
          (by rw [hls5, hls4, hls3]; exact hls2')
          (by rw [hg5 2 (by decide) (by decide), hg4 2 (by decide) (by decide) (by decide), hg3 2 (by decide) (by decide) (by decide) (by decide), hg2 2 (by decide), hx2])
          (by rw [hg5 5 (by decide) (by decide), hg4 5 (by decide) (by decide) (by decide), hx5_3]) hx7_5 hx8_5
        dsimp only at hpf
        rcases hpf with ⟨hpc6, hh6, hf6, hcs6, hls6, hdm6, hg6⟩
        refine ⟨3 + 2 + 6 + 5 + 3 + 3, ?_⟩
        dsimp only; rw [runN_add (a := 3 + 2 + 6 + 5 + 3), runN_add (a := 3 + 2 + 6 + 5), runN_add (a := 3 + 2 + 6), runN_add (a := 3 + 2), runN_add (a := 3)]
        refine ⟨hpc6, hh6, hf6, by rw [hcs6, hcs5, hcs4, hcs3, hcs2], by rw [hls6, hls5, hls4, hls3, hls2], ?_, ?_,
                fun r h5 h7 h8 h17 => by rw [hg6 r h5, hg5 r h7 h8, hg4 r h7 h8 h17, hg3 r h5 h7 h8 h17, hg2 r h17]⟩
        · intro w hw; rw [hdm6, dmemWriteWord_ne _ _ _ _ hw, hdm5, hdm4, hdm3, hdm2]
        · intro j hj
          rw [hdm6, dmemWriteWord]; simp only [ite_true]; rw [hdm2]
          rw [partial_info_word_bytes_3 _ ctr hctr j hj]
          have h1 : (4 * k + j < infoLen) ↔ (j < 3) := by omega
          have h2 : (4 * k + j = infoLen) ↔ (j = 3) := by omega
          simp [h1, h2]

private theorem write_info_loop (o : Oracles) (dstBase infoLen ctr : Nat)
    (hdst : dstBase + 22 < 1024) (hdisj : dstBase + 22 ≤ word_info ∨ word_info + 22 ≤ dstBase)
    (hilen : infoLen ≤ 86) (hctr : ctr < 256) :
    ∀ (rem : Nat), 1 ≤ rem → rem ≤ 22 →
    ∀ (s : State),
    let k := 22 - rem
    s.pc = 114 → s.halted = false → s.faulted = false →
    LoopEndOutside s.loopStack 107 146 →
    s.gprs 2 = BitVec.ofNat 32 (4 * (dstBase + k)) →
    s.gprs 18 = BitVec.ofNat 32 (4 * (word_info + k)) →
    s.gprs 15 = BitVec.ofInt 32 ((infoLen : Int) - 4 * (k : Int)) →
    s.gprs 21 = BitVec.ofNat 32 rem →
    s.gprs 24 = BitVec.ofNat 32 ctr →
    (∀ t, k ≤ t → t < 22 → s.dmem (dstBase + t) = 0#32) →
    ∃ n : Nat,
      let s' := runN hkdfProg o n s
      s'.pc = 146 ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
      (∀ w, (w < dstBase + k ∨ dstBase + 22 ≤ w) → s'.dmem w = s.dmem w) ∧
      (∀ t, k ≤ t → t < 22 → ∀ j, j < 4 →
        ((s'.dmem (dstBase + t) >>> (j * 8)).truncate 8) =
          if 4 * t + j < infoLen then ((s.dmem (word_info + t) >>> (j * 8)).truncate 8)
          else if 4 * t + j = infoLen then BitVec.ofNat 8 ctr
          else 0#8) ∧
      (∀ r : RegIdx, r ∈ [10, 11, 12, 14, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  intro rem
  induction rem with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hle s
    dsimp only
    intro hpc hh hf hls hx2 hx18 hx15 hx21 hx24 hzero
    let k := 22 - (m + 1)
    have hk22 : k < 22 := by omega
    have hbody := write_info_word_body o s (dstBase + k) (word_info + k) infoLen k ctr
      (by omega) (by unfold word_info; omega) hilen hk22 hctr hpc hh hf hls hx2 hx18 hx15 hx24
      (hzero k (Nat.le_refl k) hk22)
    rcases hbody with ⟨n1, hpc1, hh1, hf1, hcs1, hls1, hdm1_out, hdm1_in, hg1⟩
    have hnext := write_info_next o (runN hkdfProg o n1 s) (dstBase + k) (word_info + k) (m + 1)
      ((infoLen : Int) - 4 * (k : Int)) (by omega) hle hpc1 hh1 hf1 (by rw [hls1]; exact hls)
      (by rw [hg1 2 (by decide) (by decide) (by decide) (by decide), hx2])
      (by rw [hg1 18 (by decide) (by decide) (by decide) (by decide), hx18])
      (by rw [hg1 15 (by decide) (by decide) (by decide) (by decide), hx15])
      (by rw [hg1 21 (by decide) (by decide) (by decide) (by decide), hx21])
    dsimp only at hnext
    rcases hnext with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hx2_2, hx18_2, hx15_2, hx21_2, hg2⟩
    cases m with
    | zero =>
      have hk21 : k = 21 := by omega
      refine ⟨n1 + 5, ?_⟩
      rw [runN_add]
      refine ⟨by simpa using hpc2, hh2, hf2, by rw [hcs2, hcs1], by rw [hls2, hls1], ?_, ?_, ?_⟩
      · intro w hw; rw [hdm2, hdm1_out w (by omega)]
      · intro t hlo hhi j hj
        have htk : t = k := by omega
        subst htk; rw [hdm2]; exact hdm1_in j hj
      · intro r hr
        have hne : r ≠ 2 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 15 ∧ r ≠ 17 ∧ r ≠ 18 ∧ r ≠ 21 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
        rw [hg2 r hne.1 hne.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2,
            hg1 r hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.1]
    | succ m' =>
      have hgt : m' + 1 + 1 > 1 := by omega
      simp only [hgt, ite_true] at hpc2
      have hk_succ : 22 - (m' + 1) = k + 1 := by omega
      have hsub_eq : ((infoLen : Int) - 4 * (k : Int)) - 4 = (infoLen : Int) - 4 * ((k + 1 : Nat) : Int) := by omega
      have hrec := ih (by omega) (by omega) (runN hkdfProg o 5 (runN hkdfProg o n1 s))
        hpc2 hh2 hf2 (by rw [hls2, hls1]; exact hls)
        (by rw [hk_succ, hx2_2]; congr 1)
        (by rw [hk_succ, hx18_2]; congr 1)
        (by rw [hk_succ, hx15_2, hsub_eq])
        (by rw [hx21_2]; congr 1)
        (by rw [hg2 24 (by decide) (by decide) (by decide) (by decide),
                hg1 24 (by decide) (by decide) (by decide) (by decide), hx24])
        (fun t hlo hhi => by rw [hdm2, hdm1_out (dstBase + t) (by omega)]; exact hzero t (by omega) hhi)
      rcases hrec with ⟨n2, hpc3, hh3, hf3, hcs3, hls3, hdm3_out, hdm3_in, hg3⟩
      refine ⟨n1 + 5 + n2, ?_⟩
      rw [runN_add (a := n1 + 5), runN_add (a := n1)]
      refine ⟨hpc3, hh3, hf3, by rw [hcs3, hcs2, hcs1], by rw [hls3, hls2, hls1], ?_, ?_, ?_⟩
      · intro w hw
        rw [hdm3_out w (by omega), hdm2, hdm1_out w (by omega)]
      · intro t hlo hhi j hj
        by_cases htk : t = k
        · subst htk
          rw [hdm3_out (dstBase + k) (Or.inl (by omega)), hdm2]
          exact hdm1_in j hj
        · have hge : 22 - (m' + 1) ≤ t := by omega
          rw [hdm3_in t hge hhi j hj, hdm2, hdm1_out (word_info + t) (by omega)]
      · intro r hr
        have hne : r ≠ 2 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 15 ∧ r ≠ 17 ∧ r ≠ 18 ∧ r ≠ 21 := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
        rw [hg3 r hr, hg2 r hne.1 hne.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2,
            hg1 r hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.1]

theorem write_info_and_counter_spec (o : Oracles) (s : State)
    (dstBase infoLen ctr retPc : Nat) (cs : List Nat)
    (hdst : dstBase + 22 < 1024)
    (hdisj : dstBase + 22 ≤ word_info ∨ word_info + 22 ≤ dstBase)
    (hilen : infoLen ≤ 86) (hctr : ctr < 256)
    (hpc : s.pc = pc_write_info_and_counter)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 107 146)
    (hinfo_len : s.dmem word_info_len = BitVec.ofNat 32 infoLen)
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * dstBase))
    (hx24 : s.gprs 24 = BitVec.ofNat 32 ctr)
    (hzero : ∀ t, t < 22 → s.dmem (dstBase + t) = 0#32) :
    ∃ n : Nat,
      let s' := runN hkdfProg o n s
      s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
      (∀ w, (w < dstBase ∨ dstBase + 22 ≤ w) → s'.dmem w = s.dmem w) ∧
      (∀ i, i < 88 →
        dmemGetByte s'.dmem (4 * dstBase + i) =
          if i < infoLen then dmemGetByte s.dmem (4 * word_info + i)
          else if i = infoLen then BitVec.ofNat 8 ctr
          else 0#8) ∧
      (∀ r : RegIdx, r ∈ [10, 11, 12, 14, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  change s.pc = 107 at hpc
  -- Prologue 107..113 (7 insns)
  have h1 :
      let s1 := runN hkdfProg o 7 s
      s1.pc = 114 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.gprs 2 = BitVec.ofNat 32 (4 * (dstBase + 0)) ∧
      s1.gprs 18 = BitVec.ofNat 32 (4 * (word_info + 0)) ∧
      s1.gprs 15 = BitVec.ofInt 32 ((infoLen : Int) - 4 * (0 : Int)) ∧
      s1.gprs 21 = BitVec.ofNat 32 22 ∧
      (∀ r : RegIdx, r ∈ [10, 11, 12, 14, 24, 25, 26, 27] → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdfProg_107)
          (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_108)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdfProg_109)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_110)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_111)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_112)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_113)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    have ha_il : addrOffset 0x704#32 0 / 4 = word_info_len := by decide
    refine ⟨rfl, rfl, rfl, hcs, rfl, rfl,
            by simp [setX, hx12],
            by simp [setX]; decide,
            by simp [setX, ha_il, hinfo_len],
            by simp [setX],
            ?_⟩
    intro r hr
    have hne : r ≠ 2 ∧ r ≠ 15 ∧ r ≠ 18 ∧ r ≠ 21 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    simp [setX, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hx2_1, hx18_1, hx15_1, hx21_1, hg1⟩
  have hloop := write_info_loop o dstBase infoLen ctr hdst hdisj hilen hctr 22 (by omega) (by omega)
    (runN hkdfProg o 7 s) hpc1 hh1 hf1 (by rw [hls1]; exact hls) hx2_1 hx18_1 hx15_1 hx21_1
    (by rw [hg1 24 (by decide), hx24]) (fun t _ hhi => by rw [hdm1]; exact hzero t hhi)
  rcases hloop with ⟨nloop, hpc2, hh2, hf2, hcs2, hls2, hdm2_out, hdm2_in, hg2⟩
  refine ⟨7 + nloop + 1, ?_⟩
  dsimp only; rw [runN_add (a := 7 + nloop), runN_add (a := 7)]
  have hls2' : LoopEndOutside (runN hkdfProg o nloop (runN hkdfProg o 7 s)).loopStack 107 146 := by
    rw [hls2, hls1]; exact hls
  rw [runN_succ, step_ret hh2 hf2 (by rw [hpc2]; exact hkdfProg_146) (by rw [hcs2, hcs1]) hret
        (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
  rw [runN_zero]; dsimp only [advanceMai]
  refine ⟨rfl, rfl, rfl, rfl, by rw [hls2, hls1], ?_, ?_, fun r hr => by rw [hg2 r hr, hg1 r hr]⟩
  · intro w hw; rw [hdm2_out w (by omega), hdm1]
  · intro i hi
    rw [dmemGetByte_word, dmemGetByte_word]
    have h := hdm2_in (i / 4) (by omega) (by omega) (i % 4) (by omega)
    rw [hdm1] at h
    have heq : 4 * (i / 4) + i % 4 = i := by omega
    rw [heq] at h
    exact h

-- ============================================================================
-- 2. `hmac_sha256_inner` (pc 147..255 + tail-call `sha256_masked`)
-- ============================================================================

private theorem hmac_inner_zero_loop_step (o : Oracles) (s : State) (k idx : Nat) (rest : List LoopFrame)
    (hk : 1 ≤ k) (hidx : idx < 4)
    (hpc : s.pc = 155) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 155, endPc := 157, itersLeft := k } :: rest)
    (hx3 : s.gprs 3 = 11#32)
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 16 + 8 * idx)))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 16 + 8 * idx))) :
    let s1 := runN hkdfProg o 3 s
    s1.pc = (if k > 1 then 155 else 158) ∧
    s1.loopStack = (if k > 1 then { startPc := 155, endPc := 157, itersLeft := k - 1 } :: rest else rest) ∧
    s1.halted = false ∧ s1.faulted = false ∧ s1.callStack = s.callStack ∧
    (∀ t, t < 8 → s1.dmem (word_msg_s0 + 16 + 8 * idx + t) = s1.dmem (word_msg_s1 + 16 + 8 * idx + t)) ∧
    (∀ w, (w < word_msg_s0 + 16 + 8 * idx ∨ word_msg_s0 + 16 + 8 * idx + 8 ≤ w) →
          (w < word_msg_s1 + 16 + 8 * idx ∨ word_msg_s1 + 16 + 8 * idx + 8 ≤ w) →
          s1.dmem w = s.dmem w) ∧
    s1.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 16 + 8 * (idx + 1))) ∧
    s1.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 16 + 8 * (idx + 1))) ∧
    (∀ r : RegIdx, r ≠ 10 → r ≠ 11 → s1.gprs r = s.gprs r) := by
  dsimp only
  have hne155 : LoopEndNe s.loopStack s.pc := by rw [hls, hpc]; simp [LoopEndNe]
  have hne156 : LoopEndNe s.loopStack 156 := by rw [hls]; simp [LoopEndNe]
  rw [runN_succ, step_bnWsrr_urnd hh hf (by rw [hpc]; exact hkdfProg_155) hne155]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnSid_incS1 (hp := hkdfProg_156)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; exact hne156
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  have ha0 : addrOffset (BitVec.ofNat 32 (4 * (word_msg_s0 + 16 + 8 * idx))) 0 / 4 = word_msg_s0 + 16 + 8 * idx :=
    addrOffset_word_zero _ (by unfold word_msg_s0; omega)
  have ha1 : addrOffset (BitVec.ofNat 32 (4 * (word_msg_s1 + 16 + 8 * idx))) 0 / 4 = word_msg_s1 + 16 + 8 * idx :=
    addrOffset_word_zero _ (by unfold word_msg_s1; omega)
  by_cases hgt : k > 1
  · rw [runN_succ, step_bnSid_incS1_loopEnd_gt1 (f := { startPc := 155, endPc := 157, itersLeft := k }) (rest := rest) (hp := hkdfProg_157)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; exact hls; rfl; exact hgt
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [hgt], by simp [hgt], rfl, rfl, rfl, ?_, ?_, ?_, ?_, fun r h10 h11 => by simp [setX, h10, h11]⟩
    · intro t ht
      simp [setX, setW, hx3, hx10, hx11, ha0, ha1,
            dmemWriteWdr_out_range _ (word_msg_s1 + 16 + 8 * idx) (word_msg_s0 + 16 + 8 * idx + t) _
              (Or.inl (by unfold word_msg_s0 word_msg_s1; omega))]
      rw [dmemWriteWdr_in_range _ _ _ _ (by omega) (by omega),
          dmemWriteWdr_in_range _ _ _ _ (by omega) (by omega)]
      simp
    · intro w hw0 hw1
      simp [setX, setW, hx3, hx10, hx11, ha0, ha1,
            dmemWriteWdr_out_range _ (word_msg_s1 + 16 + 8 * idx) w _ hw1,
            dmemWriteWdr_out_range _ (word_msg_s0 + 16 + 8 * idx) w _ hw0]
    · simp [setX, hx10, bv32_add_32]; congr 1
    · simp [setX, hx11, bv32_add_32]; congr 1
  · have heq : k = 1 := by omega
    rw [runN_succ, step_bnSid_incS1_loopEnd_eq1 (f := { startPc := 155, endPc := 157, itersLeft := k }) (rest := rest) (hp := hkdfProg_157)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; exact hls; rfl; exact heq
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [hgt], by simp [hgt], rfl, rfl, rfl, ?_, ?_, ?_, ?_, fun r h10 h11 => by simp [setX, h10, h11]⟩
    · intro t ht
      simp [setX, setW, hx3, hx10, hx11, ha0, ha1,
            dmemWriteWdr_out_range _ (word_msg_s1 + 16 + 8 * idx) (word_msg_s0 + 16 + 8 * idx + t) _
              (Or.inl (by unfold word_msg_s0 word_msg_s1; omega))]
      rw [dmemWriteWdr_in_range _ _ _ _ (by omega) (by omega),
          dmemWriteWdr_in_range _ _ _ _ (by omega) (by omega)]
      simp
    · intro w hw0 hw1
      simp [setX, setW, hx3, hx10, hx11, ha0, ha1,
            dmemWriteWdr_out_range _ (word_msg_s1 + 16 + 8 * idx) w _ hw1,
            dmemWriteWdr_out_range _ (word_msg_s0 + 16 + 8 * idx) w _ hw0]
    · simp [setX, hx10, bv32_add_32]; congr 1
    · simp [setX, hx11, bv32_add_32]; congr 1

/-- Phase A of `hmac_sha256_inner` (pc 147..171, 34 insns): random zero-sharing of `msg[64..191]` + loop setup. -/
private theorem hmac_inner_phaseA (o : Oracles) (s : State) (msgLen : Nat)
    (hpc : s.pc = pc_hmac_sha256_inner)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 147 648)
    (hx14 : s.gprs 14 = BitVec.ofNat 32 msgLen) :
    let s1 := runN hkdfProg o 34 s
    s1.pc = 172 ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧
    (∀ w, (w < 352 ∨ 384 ≤ w) → (w < 400 ∨ 432 ≤ w) → s1.dmem w = s.dmem w) ∧
    (∀ t, t < 32 → s1.dmem (352 + t) = s1.dmem (400 + t)) ∧
    s1.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 16)) ∧
    s1.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 16)) ∧
    s1.gprs 12 = BitVec.ofNat 32 (4 * word_hmac_msg_s0) ∧
    s1.gprs 13 = BitVec.ofNat 32 (4 * word_hmac_msg_s1) ∧
    s1.gprs 15 = BitVec.ofInt 32 (msgLen : Int) ∧
    s1.gprs 21 = BitVec.ofNat 32 30 ∧
    (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s1.gprs r = s.gprs r) := by
  change s.pc = 147 at hpc
  dsimp only
  rw [show (34 : Nat) = 8 + 3 + 3 + 3 + 3 + 14 from rfl,
      runN_add (a := 8 + 3 + 3 + 3 + 3), runN_add (a := 8 + 3 + 3 + 3),
      runN_add (a := 8 + 3 + 3), runN_add (a := 8 + 3), runN_add (a := 8)]
  -- 147..154 (8 insns)
  have hp0 :
      let s0 := runN hkdfProg o 8 s
      s0.pc = 155 ∧ s0.halted = false ∧ s0.faulted = false ∧
      s0.callStack = s.callStack ∧
      s0.loopStack = { startPc := 155, endPc := 157, itersLeft := 4 } :: s.loopStack ∧
      s0.dmem = s.dmem ∧ s0.gprs 3 = 11#32 ∧
      s0.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 16 + 8 * 0)) ∧
      s0.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 16 + 8 * 0)) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s0.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdfProg_147)
          (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_148)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_149)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_150)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_151)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_152)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_153)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_loopi (hp := hkdfProg_154)]
    rotate_left; rfl; rfl; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)); decide
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [setX],
            by simp [setX]; decide, by simp [setX]; decide, ?_⟩
    intro r hr
    have hne : r ≠ 3 ∧ r ≠ 10 ∧ r ≠ 11 := by refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    simp [setX, hne.1, hne.2.1, hne.2.2]
  dsimp only at hp0
  rcases hp0 with ⟨hpc0, hh0, hf0, hcs0, hls0, hdm0, hx3_0, hx10_0, hx11_0, hg0⟩
  -- 4 iterations of `loopi 4, 3`
  have hl1 := hmac_inner_zero_loop_step o _ 4 0 s.loopStack (by omega) (by omega) hpc0 hh0 hf0 hls0 hx3_0 hx10_0 hx11_0
  dsimp only at hl1; rcases hl1 with ⟨hpc1, hls1, hh1, hf1, hcs1, hz1, hd1, hx10_1, hx11_1, hg1⟩
  have hl2 := hmac_inner_zero_loop_step o _ 3 1 s.loopStack (by omega) (by omega) (by simpa using hpc1) hh1 hf1 (by simpa using hls1)
    (by rw [hg1 3 (by decide) (by decide), hx3_0]) hx10_1 hx11_1
  dsimp only at hl2; rcases hl2 with ⟨hpc2, hls2, hh2, hf2, hcs2, hz2, hd2, hx10_2, hx11_2, hg2⟩
  have hl3 := hmac_inner_zero_loop_step o _ 2 2 s.loopStack (by omega) (by omega) (by simpa using hpc2) hh2 hf2 (by simpa using hls2)
    (by rw [hg2 3 (by decide) (by decide), hg1 3 (by decide) (by decide), hx3_0]) hx10_2 hx11_2
  dsimp only at hl3; rcases hl3 with ⟨hpc3, hls3, hh3, hf3, hcs3, hz3, hd3, hx10_3, hx11_3, hg3⟩
  have hl4 := hmac_inner_zero_loop_step o _ 1 3 s.loopStack (by omega) (by omega) (by simpa using hpc3) hh3 hf3 (by simpa using hls3)
    (by rw [hg3 3 (by decide) (by decide), hg2 3 (by decide) (by decide), hg1 3 (by decide) (by decide), hx3_0]) hx10_3 hx11_3
  dsimp only at hl4; rcases hl4 with ⟨hpc4, hls4, hh4, hf4, hcs4, hz4, hd4, _hx10_4, _hx11_4, hg4⟩
  simp only [show ¬((1 : Nat) > 1) by decide, ite_false] at hpc4 hls4
  -- 158..171 (14 insns)
  have hls4' : LoopEndOutside (runN hkdfProg o 3 (runN hkdfProg o 3 (runN hkdfProg o 3 (runN hkdfProg o 3 (runN hkdfProg o 8 s))))).loopStack 147 648 := by
    rw [hls4]; exact hls
  rw [runN_succ, step_bnWsrr_urnd hh4 hf4 (by rw [hpc4]; exact hkdfProg_158)
        (loopEndNe_of_outside hls4' (by rw [hpc4]; decide) (by rw [hpc4]; decide))]
  dsimp only [advanceMai]; rw [hpc4]; simp only [Nat.reduceAdd]
  sstep step_bnXor hkdfProg_159 hls4'
  rw [runN_succ, step_lui (hp := hkdfProg_160)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_161)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_162)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdfProg_163)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_164)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_165)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdfProg_166)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_167)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdfProg_168)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_169)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_170)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_171)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  have hx14_4 : (runN hkdfProg o 3 (runN hkdfProg o 3 (runN hkdfProg o 3 (runN hkdfProg o 3 (runN hkdfProg o 8 s))))).gprs 14 =
      BitVec.ofNat 32 msgLen := by
    rw [hg4 14 (by decide) (by decide), hg3 14 (by decide) (by decide),
        hg2 14 (by decide) (by decide), hg1 14 (by decide) (by decide), hg0 14 (by decide), hx14]
  refine ⟨rfl, rfl, rfl, by rw [hcs4, hcs3, hcs2, hcs1, hcs0], hls4, ?_, ?_,
          by simp [setX]; decide, by simp [setX]; decide,
          by simp [setX]; decide, by simp [setX]; decide,
          by simp [setX, hx14_4], by simp [setX], ?_⟩
  · intro w hw0 hw1
    rw [hd4 w (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega),
        hd3 w (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega),
        hd2 w (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega),
        hd1 w (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega), hdm0]
  · intro t ht
    by_cases h0 : t < 8
    · rw [hd4 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)),
          hd4 _ (Or.inr (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)),
          hd3 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)),
          hd3 _ (Or.inr (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)),
          hd2 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)),
          hd2 _ (Or.inr (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega))]
      simpa [word_msg_s0, word_msg_s1] using hz1 t h0
    · by_cases h1 : t < 16
      · rw [hd4 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)),
            hd4 _ (Or.inr (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)),
            hd3 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)),
            hd3 _ (Or.inr (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega))]
        have h := hz2 (t - 8) (by omega)
        have ha : word_msg_s0 + 16 + 8 * 1 + (t - 8) = 352 + t := by unfold word_msg_s0; omega
        have hb : word_msg_s1 + 16 + 8 * 1 + (t - 8) = 400 + t := by unfold word_msg_s1; omega
        rw [ha, hb] at h; exact h
      · by_cases h2 : t < 24
        · rw [hd4 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)),
              hd4 _ (Or.inr (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega))]
          have h := hz3 (t - 16) (by omega)
          have ha : word_msg_s0 + 16 + 8 * 2 + (t - 16) = 352 + t := by unfold word_msg_s0; omega
          have hb : word_msg_s1 + 16 + 8 * 2 + (t - 16) = 400 + t := by unfold word_msg_s1; omega
          rw [ha, hb] at h; exact h
        · have h := hz4 (t - 24) (by omega)
          have ha : word_msg_s0 + 16 + 8 * 3 + (t - 24) = 352 + t := by unfold word_msg_s0; omega
          have hb : word_msg_s1 + 16 + 8 * 3 + (t - 24) = 400 + t := by unfold word_msg_s1; omega
          rw [ha, hb] at h; exact h
  · intro r hr
    have hne : r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 15 ∧ r ≠ 21 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    simp [setX, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
    rw [hg4 r hne.1 hne.2.1, hg3 r hne.1 hne.2.1, hg2 r hne.1 hne.2.1, hg1 r hne.1 hne.2.1, hg0 r hr]

/-- Shared tail of `.L_hmac_inner_apply_pad` (pc 202..219, 18 insns) -> pc 220. -/
private theorem hmac_inner_apply_pad (o : Oracles) (s : State) (dst0 dst1 src0 src1 : Nat)
    (m p : Word32)
    (hd0 : dst0 < 1024) (hd1 : dst1 < 1024) (hs0 : src0 < 1024) (hs1 : src1 < 1024)
    (hdisj : dst0 ≠ dst1 ∧ dst0 ≠ src1)
    (hpc : s.pc = 202) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 147 648)
    (hx7 : s.gprs 7 = m) (hx8 : s.gprs 8 = p)
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * dst0))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * dst1))
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * src0))
    (hx13 : s.gprs 13 = BitVec.ofNat 32 (4 * src1))
    (hzero : s.dmem dst0 = s.dmem dst1) :
    let s' := runN hkdfProg o 18 s
    s'.pc = 220 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    (∀ w, w ≠ dst0 → w ≠ dst1 → s'.dmem w = s.dmem w) ∧
    s'.dmem dst0 ^^^ s'.dmem dst1 = (((s.dmem src0 ^^^ s.dmem src1) &&& m) ^^^ p) ∧
    (∀ r : RegIdx, r ∈ [10, 11, 12, 13, 14, 15, 21, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  dsimp only
  rw [show (18 : Nat) = 10 + 8 from rfl, runN_add]
  have ha_d0 : addrOffset (BitVec.ofNat 32 (4 * dst0)) 0 / 4 = dst0 := addrOffset_word_zero dst0 hd0
  have ha_d1 : addrOffset (BitVec.ofNat 32 (4 * dst1)) 0 / 4 = dst1 := addrOffset_word_zero dst1 hd1
  have ha_s0 : addrOffset (BitVec.ofNat 32 (4 * src0)) 0 / 4 = src0 := addrOffset_word_zero src0 hs0
  have ha_s1 : addrOffset (BitVec.ofNat 32 (4 * src1)) 0 / 4 = src1 := addrOffset_word_zero src1 hs1
  -- Share 0: 202..211 (10 insns)
  have h1 :
      let s1 := runN hkdfProg o 10 s
      s1.pc = 212 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = dmemWriteWord s.dmem dst0 (((s.dmem src0 &&& m) ||| (s.dmem dst0 &&& (m ^^^ 0xffffffff#32))) ^^^ p) ∧
      s1.gprs 7 = m ∧ s1.gprs 9 = m ^^^ 0xffffffff#32 ∧
      (∀ r : RegIdx, r ∈ [10, 11, 12, 13, 14, 15, 21, 24, 25, 26, 27] → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_xori hh hf (by rw [hpc]; exact hkdfProg_202)
          (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdfProg_203)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_and (hp := hkdfProg_204)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdfProg_205)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_and (hp := hkdfProg_206)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_or (hp := hkdfProg_207)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_xor (hp := hkdfProg_208)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_sw (hp := hkdfProg_209)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_210)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_211)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨rfl, rfl, rfl, rfl, rfl,
            by simp [setX, hx7, hx8, hx10, hx12, ha_d0, ha_s0],
            by simp [setX, hx7], by simp [setX, hx7], ?_⟩
    intro r hr
    have hne : r ≠ 5 ∧ r ≠ 9 ∧ r ≠ 18 := by refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    simp [setX, hne.1, hne.2.1, hne.2.2]
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hx7_1, hx9_1, hg1⟩
  have hls1' : LoopEndOutside (runN hkdfProg o 10 s).loopStack 147 648 := by rw [hls1]; exact hls
  -- Share 1: 212..219 (8 insns)
  rw [runN_succ, step_lw hh1 hf1 (by rw [hpc1]; exact hkdfProg_212)
        (by decide) (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
  dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_and (hp := hkdfProg_213)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lw (hp := hkdfProg_214)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_and (hp := hkdfProg_215)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_or (hp := hkdfProg_216)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_sw (hp := hkdfProg_217)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_218)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_219)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  have hx11_1 : (runN hkdfProg o 10 s).gprs 11 = BitVec.ofNat 32 (4 * dst1) := by rw [hg1 11 (by decide), hx11]
  have hx13_1 : (runN hkdfProg o 10 s).gprs 13 = BitVec.ofNat 32 (4 * src1) := by rw [hg1 13 (by decide), hx13]
  refine ⟨rfl, rfl, rfl, hcs1, hls1, ?_, ?_, ?_⟩
  · intro w hw0 hw1
    simp [setX, hx11_1, ha_d1, dmemWriteWord, hw1, hdm1, hw0]
  · simp [setX, hx7_1, hx9_1, hx11_1, hx13_1, ha_d1, ha_s1, dmemWriteWord,
          hdm1, hdisj.1, hdisj.2.symm, hdisj.1.symm, hzero]
    exact hmac_pad_mask_cancel (s.dmem src0) (s.dmem src1) (s.dmem dst1) m p
  · intro r hr
    have hne : r ≠ 6 ∧ r ≠ 19 := by refine ⟨?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    simp [setX, hne.1, hne.2, hg1 r hr]

private theorem hmac_inner_word_next (o : Oracles) (s : State)
    (d0 d1 s0 s1 remLoops : Nat) (remBytes : Int)
    (hrem : 1 ≤ remLoops) (hrem_hi : remLoops ≤ 30)
    (hpc : s.pc = 220) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 147 648)
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * d0))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * d1))
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * s0))
    (hx13 : s.gprs 13 = BitVec.ofNat 32 (4 * s1))
    (hx15 : s.gprs 15 = BitVec.ofInt 32 remBytes)
    (hx21 : s.gprs 21 = BitVec.ofNat 32 remLoops) :
    let s' := runN hkdfProg o 7 s
    s'.pc = (if remLoops > 1 then 172 else 227) ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧ s'.dmem = s.dmem ∧
    s'.gprs 10 = BitVec.ofNat 32 (4 * (d0 + 1)) ∧
    s'.gprs 11 = BitVec.ofNat 32 (4 * (d1 + 1)) ∧
    s'.gprs 12 = BitVec.ofNat 32 (4 * (s0 + 1)) ∧
    s'.gprs 13 = BitVec.ofNat 32 (4 * (s1 + 1)) ∧
    s'.gprs 15 = BitVec.ofInt 32 (remBytes - 4) ∧
    s'.gprs 21 = BitVec.ofNat 32 (remLoops - 1) ∧
    (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  dsimp only
  rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdfProg_220)
        (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_221)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_222)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_223)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_224)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_225)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bne_zero (hp := hkdfProg_226)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  have hx21' : BitVec.ofNat 32 remLoops + 0xffffffff#32 = BitVec.ofNat 32 (remLoops - 1) :=
    bv32_ofNat_sub1_pos remLoops hrem
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl,
          by simp [setX, hx10, bv32_add_4], by simp [setX, hx11, bv32_add_4],
          by simp [setX, hx12, bv32_add_4], by simp [setX, hx13, bv32_add_4],
          by simp [setX, hx15, bv32_ofInt_sub4], by simp [setX, hx21, hx21'], ?_⟩
  · simp [setX, hx21, hx21']
    by_cases hgt : remLoops > 1
    · simp [hgt]; intro h; have hv := congrArg BitVec.toNat h; simp at hv; omega
    · have heq : remLoops - 1 = 0 := by omega
      simp [hgt, heq]
  · intro r hr
    have hne : r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 15 ∧ r ≠ 21 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    simp [setX, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]

private theorem hmac_pad_setup_step1 (o : Oracles) (s : State) (rem : Nat)
    (hrem : rem = 1 ∨ rem = 2 ∨ rem = 3)
    (hpc : s.pc = 184) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 147 648)
    (hx15 : s.gprs 15 = BitVec.ofNat 32 rem) :
    let s1 := runN hkdfProg o 5 s
    s1.pc = (if rem = 1 then 202 else 194) ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
    s1.gprs 7 = 0x000000ff#32 ∧ s1.gprs 8 = 0x00008000#32 ∧
    s1.gprs 17 = BitVec.ofNat 32 (rem - 1) ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 8 → r ≠ 17 → s1.gprs r = s.gprs r) := by
  dsimp only
  have hne0 : (BitVec.ofNat 32 rem != 0#32) = true := by rcases hrem with rfl | rfl | rfl <;> decide
  have hsub1 : BitVec.ofNat 32 rem + 0xffffffff#32 = BitVec.ofNat 32 (rem - 1) := by rcases hrem with rfl | rfl | rfl <;> decide
  rw [runN_succ, step_bne_zero hh hf (by rw [hpc]; exact hkdfProg_184)
        (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  rw [hx15, hne0]; dsimp only [advanceMai]; simp only [ite_true]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_190)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_191)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdfProg_192)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_beq_zero (hp := hkdfProg_193)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl,
          by simp [setX], by simp [setX], by simp [setX, hx15, hsub1],
          fun r h7 h8 h17 => by simp [setX, h7, h8, h17]⟩
  rcases hrem with rfl | rfl | rfl <;> simp [setX, hx15, hsub1]

private theorem hmac_pad_setup_step2 (o : Oracles) (s : State) (rem : Nat)
    (hrem : rem = 2 ∨ rem = 3)
    (hpc : s.pc = 194) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 147 648)
    (hx15 : s.gprs 15 = BitVec.ofNat 32 rem) :
    let s1 := runN hkdfProg o 5 s
    s1.pc = (if rem = 2 then 202 else 199) ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
    s1.gprs 7 = 0x0000ffff#32 ∧ s1.gprs 8 = 0x00800000#32 ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 8 → r ≠ 17 → s1.gprs r = s.gprs r) := by
  dsimp only
  have hsub2 : (2#32 : Word32) + 0xfffffffe#32 = 0#32 := by decide
  have hsub3 : (3#32 : Word32) + 0xfffffffe#32 = 1#32 := by decide
  rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdfProg_194)
        (by decide) (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdfProg_195)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_196)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdfProg_197)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_beq_zero (hp := hkdfProg_198)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl,
          by simp [setX], by simp [setX],
          fun r h7 h8 h17 => by simp [setX, h7, h8, h17]⟩
  rcases hrem with rfl | rfl <;> simp [setX, hx15, hsub2, hsub3]

private theorem hmac_pad_setup_step3 (o : Oracles) (s : State)
    (hpc : s.pc = 199) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 147 648) :
    let s1 := runN hkdfProg o 3 s
    s1.pc = 202 ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
    s1.gprs 7 = 0x00ffffff#32 ∧ s1.gprs 8 = 0x80000000#32 ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 8 → s1.gprs r = s.gprs r) := by
  dsimp only
  rw [runN_succ, step_lui hh hf (by rw [hpc]; exact hkdfProg_199)
        (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_200)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdfProg_201)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [setX], by simp [setX], fun r h7 h8 => by simp [setX, h7, h8]⟩

private theorem hmac_inner_word_body (o : Oracles) (s : State) (msgLen k : Nat)
    (hml : msgLen ≤ 119) (hk : k < 30)
    (hpc : s.pc = 172) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 147 648)
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 16 + k)))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 16 + k)))
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + k)))
    (hx13 : s.gprs 13 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + k)))
    (hx15 : s.gprs 15 = BitVec.ofInt 32 ((msgLen : Int) - 4 * (k : Int)))
    (hzero : s.dmem (word_msg_s0 + 16 + k) = s.dmem (word_msg_s1 + 16 + k)) :
    ∃ n : Nat,
      let s' := runN hkdfProg o n s
      s'.pc = 220 ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
      (∀ w, w ≠ word_msg_s0 + 16 + k → w ≠ word_msg_s1 + 16 + k → s'.dmem w = s.dmem w) ∧
      (∀ j, j < 4 →
        (((s'.dmem (word_msg_s0 + 16 + k) ^^^ s'.dmem (word_msg_s1 + 16 + k)) >>> (j * 8)).truncate 8) =
          if 4 * k + j < msgLen then
            (((s.dmem (word_hmac_msg_s0 + k) ^^^ s.dmem (word_hmac_msg_s1 + k)) >>> (j * 8)).truncate 8)
          else if 4 * k + j = msgLen then 0x80#8
          else 0#8) ∧
      (∀ r : RegIdx, r ∈ [10, 11, 12, 13, 14, 15, 21, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  have hd0 : word_msg_s0 + 16 + k < 1024 := by unfold word_msg_s0; omega
  have hd1 : word_msg_s1 + 16 + k < 1024 := by unfold word_msg_s1; omega
  have hs0 : word_hmac_msg_s0 + k < 1024 := by unfold word_hmac_msg_s0; omega
  have hs1 : word_hmac_msg_s1 + k < 1024 := by unfold word_hmac_msg_s1; omega
  have ha_d0 : addrOffset (BitVec.ofNat 32 (4 * (word_msg_s0 + 16 + k))) 0 / 4 = word_msg_s0 + 16 + k := addrOffset_word_zero _ hd0
  have ha_d1 : addrOffset (BitVec.ofNat 32 (4 * (word_msg_s1 + 16 + k))) 0 / 4 = word_msg_s1 + 16 + k := addrOffset_word_zero _ hd1
  have ha_s0 : addrOffset (BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + k))) 0 / 4 = word_hmac_msg_s0 + k := addrOffset_word_zero _ hs0
  have ha_s1 : addrOffset (BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + k))) 0 / 4 = word_hmac_msg_s1 + k := addrOffset_word_zero _ hs1
  have hdisj : word_msg_s0 + 16 + k ≠ word_msg_s1 + 16 + k ∧ word_msg_s0 + 16 + k ≠ word_hmac_msg_s1 + k := by
    unfold word_msg_s0 word_msg_s1 word_hmac_msg_s1; omega
  -- 172..174 (3 insns)
  have hpref :
      let s1 := runN hkdfProg o 3 s
      s1.pc = (if 4 * k + 4 ≤ msgLen then 175 else 182) ∧
      s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      (∀ r : RegIdx, r ≠ 17 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdfProg_172)
          (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_srli (hp := hkdfProg_173)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bne_zero (hp := hkdfProg_174)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, fun r hr => by simp [setX, hr]⟩
    simp [setX, hx15, bv32_ofInt_sub4]
    by_cases hge : 4 * k + 4 ≤ msgLen
    · rw [bv32_sign_nonneg _ (by omega) (by omega)]; simp [hge]
    · rw [bv32_sign_neg _ (by omega) (by omega)]; simp [hge]
  dsimp only at hpref
  rcases hpref with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hg1⟩
  have hls1' : LoopEndOutside (runN hkdfProg o 3 s).loopStack 147 648 := by rw [hls1]; exact hls
  by_cases hge4 : 4 * k + 4 ≤ msgLen
  · -- Case 1: full masked word copy (175..181, 7 insns)
    simp only [hge4, ite_true] at hpc1
    refine ⟨3 + 7, ?_⟩
    dsimp only; rw [runN_add]
    rw [runN_succ, step_lw hh1 hf1 (by rw [hpc1]; exact hkdfProg_175)
          (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
    dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_sw (hp := hkdfProg_176)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_177)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdfProg_178)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_sw (hp := hkdfProg_179)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_180)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_jump (hp := hkdfProg_181)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have hx10_1 : (runN hkdfProg o 3 s).gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 16 + k)) := by rw [hg1 10 (by decide), hx10]
      have hx11_1 : (runN hkdfProg o 3 s).gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 16 + k)) := by rw [hg1 11 (by decide), hx11]
      have hx12_1 : (runN hkdfProg o 3 s).gprs 12 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + k)) := by rw [hg1 12 (by decide), hx12]
      have hx13_1 : (runN hkdfProg o 3 s).gprs 13 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + k)) := by rw [hg1 13 (by decide), hx13]
      refine ⟨rfl, rfl, rfl, hcs1, hls1, ?_, ?_, ?_⟩
      · intro w hw0 hw1; simp [setX, hx10_1, hx11_1, ha_d0, ha_d1, dmemWriteWord, hw0, hw1, hdm1]
      · intro j hj
        have hlt : 4 * k + j < msgLen := by omega
        simp [setX, hx10_1, hx11_1, hx12_1, hx13_1, ha_d0, ha_d1, ha_s0, ha_s1,
              dmemWriteWord,
              show word_msg_s0 ≠ word_msg_s1 by decide,
              show word_hmac_msg_s1 ≠ word_msg_s0 + 16 by decide, hdm1, hlt]
      · intro r hr
        have hne : r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 17 := by refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
        simp [setX, hne.1, hne.2.1, hg1 r hne.2.2]
    · rfl
    · rfl
    · dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide)
  · -- pc = 182; run 182..183 (2 insns)
    simp only [hge4, ite_false] at hpc1
    have h182 :
        let s2 := runN hkdfProg o 2 (runN hkdfProg o 3 s)
        s2.pc = (if msgLen < 4 * k then 220 else 184) ∧
        s2.halted = false ∧ s2.faulted = false ∧
        s2.callStack = s.callStack ∧ s2.loopStack = s.loopStack ∧ s2.dmem = s.dmem ∧
        (∀ r : RegIdx, r ≠ 17 → s2.gprs r = s.gprs r) := by
      dsimp only
      rw [runN_succ, step_srli hh1 hf1 (by rw [hpc1]; exact hkdfProg_182)
            (by decide) (by decide) (by decide) (by decide)
            (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
      dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_bne_zero (hp := hkdfProg_183)]
      rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      rw [runN_zero]; dsimp only [advanceMai]
      have hx15_1 : (runN hkdfProg o 3 s).gprs 15 = BitVec.ofInt 32 ((msgLen : Int) - 4 * (k : Int)) := by
        rw [hg1 15 (by decide), hx15]
      refine ⟨?_, rfl, rfl, hcs1, hls1, hdm1, fun r hr => by simp [setX, hr, hg1 r hr]⟩
      simp [setX, hx15_1]
      by_cases hneg : msgLen < 4 * k
      · rw [bv32_sign_neg _ (by omega) (by omega)]; simp [hneg]
      · rw [bv32_sign_nonneg _ (by omega) (by omega)]; simp [hneg]
    dsimp only at h182
    rcases h182 with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hg2⟩
    have hls2' : LoopEndOutside (runN hkdfProg o 2 (runN hkdfProg o 3 s)).loopStack 147 648 := by rw [hls2]; exact hls
    by_cases hneg : msgLen < 4 * k
    · -- Case 2: past end, untouched zero-share!
      simp only [hneg, ite_true] at hpc2
      refine ⟨3 + 2, ?_⟩
      dsimp only; rw [runN_add]
      refine ⟨hpc2, hh2, hf2, hcs2, hls2, fun w _ _ => by rw [hdm2], ?_,
              fun r hr => hg2 r (by intro h; subst h; simp at hr)⟩
      intro j hj
      have h1 : ¬(4 * k + j < msgLen) := by omega
      have h2 : ¬(4 * k + j = msgLen) := by omega
      rw [hdm2, hzero, BitVec.xor_self]; simp [h1, h2]
    · simp only [hneg, ite_false] at hpc2
      have hrem_cases : msgLen = 4 * k ∨ msgLen = 4 * k + 1 ∨ msgLen = 4 * k + 2 ∨ msgLen = 4 * k + 3 := by omega
      rcases hrem_cases with hr0 | hr1 | hr2 | hr3
      · -- Case 3: `rem == 0`: 184(not taken), 185..189 (6 insns) -> 220
        refine ⟨3 + 2 + 6, ?_⟩
        dsimp only; rw [runN_add (a := 3 + 2), runN_add (a := 3)]
        have hx15_0 : (runN hkdfProg o 2 (runN hkdfProg o 3 s)).gprs 15 = 0#32 := by
          rw [hg2 15 (by decide), hx15, hr0]; simp
        rw [runN_succ, step_bne_zero hh2 hf2 (by rw [hpc2]; exact hkdfProg_184)
              (by decide) (by decide) (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
        rw [hx15_0, hpc2]; dsimp only [advanceMai]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, Nat.reduceAdd]
        rw [runN_succ, step_lw (hp := hkdfProg_185)]
        rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_xori (hp := hkdfProg_186)]
        rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_sw (hp := hkdfProg_187)]
        rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_addi_reg (hp := hkdfProg_188)]
        rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_jal_jump (hp := hkdfProg_189)]
        · rw [runN_zero]; dsimp only [advanceMai]
          have hx10_2 : (runN hkdfProg o 2 (runN hkdfProg o 3 s)).gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 16 + k)) := by rw [hg2 10 (by decide), hx10]
          refine ⟨rfl, rfl, rfl, hcs2, hls2, ?_, ?_, ?_⟩
          · intro w hw0 _; simp [setX, hx10_2, ha_d0, dmemWriteWord, hw0, hdm2]
          · intro j hj
            simp [setX, hx10_2, ha_d0, dmemWriteWord,
                  show word_msg_s1 ≠ word_msg_s0 by decide, hdm2, hzero]
            have hx : ∀ a : Word32, (a ^^^ 128#32) ^^^ a = 128#32 := by intro a; bv_decide
            have hp := hmac_pad_word_bytes_0 j hj
            simp only [BitVec.truncate] at hp
            rw [hx, hp]
            have h1 : ¬(4 * k + j < msgLen) := by omega
            have h2 : (4 * k + j = msgLen) ↔ (j = 0) := by omega
            simp [h1, h2]
          · intro r hr
            have hne : r ≠ 17 ∧ r ≠ 18 := by refine ⟨?_, ?_⟩ <;> (intro h; subst h; simp at hr)
            simp [setX, hne.2, hg2 r hne.1]
        · rfl
        · rfl
        · dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide)
      · -- Case 4: `rem == 1` (5 + 18 insns)
        have hx15_1 : (runN hkdfProg o 2 (runN hkdfProg o 3 s)).gprs 15 = BitVec.ofNat 32 1 := by
          rw [hg2 15 (by decide), hx15, hr1]; have : ((4 * k + 1 : Nat) : Int) - 4 * (k : Int) = 1 := by omega
          rw [this]; rfl
        have hp1 := hmac_pad_setup_step1 o (runN hkdfProg o 2 (runN hkdfProg o 3 s)) 1 (Or.inl rfl) hpc2 hh2 hf2 hls2' hx15_1
        dsimp only at hp1
        rcases hp1 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hx7_3, hx8_3, _hx17_3, hg3⟩
        have happ := hmac_inner_apply_pad o _ (word_msg_s0 + 16 + k) (word_msg_s1 + 16 + k)
          (word_hmac_msg_s0 + k) (word_hmac_msg_s1 + k) 0x000000ff#32 0x00008000#32
          hd0 hd1 hs0 hs1 hdisj (by simpa using hpc3) hh3 hf3 (by rw [hls3]; exact hls2') hx7_3 hx8_3
          (by rw [hg3 10 (by decide) (by decide) (by decide), hg2 10 (by decide), hx10])
          (by rw [hg3 11 (by decide) (by decide) (by decide), hg2 11 (by decide), hx11])
          (by rw [hg3 12 (by decide) (by decide) (by decide), hg2 12 (by decide), hx12])
          (by rw [hg3 13 (by decide) (by decide) (by decide), hg2 13 (by decide), hx13])
          (by rw [hdm3, hdm2]; exact hzero)
        dsimp only at happ
        rcases happ with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4_out, hdm4_xor, hg4⟩
        refine ⟨3 + 2 + 5 + 18, ?_⟩
        dsimp only; rw [runN_add (a := 3 + 2 + 5), runN_add (a := 3 + 2), runN_add (a := 3)]
        refine ⟨hpc4, hh4, hf4, by rw [hcs4, hcs3, hcs2], by rw [hls4, hls3, hls2],
                fun w hw0 hw1 => by rw [hdm4_out w hw0 hw1, hdm3, hdm2], ?_, ?_⟩
        · intro j hj
          rw [hdm4_xor, hdm3, hdm2, hmac_pad_word_bytes_1 _ j hj]
          have h1 : (4 * k + j < msgLen) ↔ (j < 1) := by omega
          have h2 : (4 * k + j = msgLen) ↔ (j = 1) := by omega
          simp [h1, h2]
        · intro r hr
          have hne : r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 17 := by refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
          rw [hg4 r hr, hg3 r hne.1 hne.2.1 hne.2.2, hg2 r hne.2.2]
      · -- Case 5: `rem == 2` (5 + 5 + 18 insns)
        have hx15_2 : (runN hkdfProg o 2 (runN hkdfProg o 3 s)).gprs 15 = BitVec.ofNat 32 2 := by
          rw [hg2 15 (by decide), hx15, hr2]; have : ((4 * k + 2 : Nat) : Int) - 4 * (k : Int) = 2 := by omega
          rw [this]; rfl
        have hp1 := hmac_pad_setup_step1 o (runN hkdfProg o 2 (runN hkdfProg o 3 s)) 2 (Or.inr (Or.inl rfl)) hpc2 hh2 hf2 hls2' hx15_2
        dsimp only at hp1
        rcases hp1 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, _hx7_3, _hx8_3, hx17_3, hg3⟩
        have hp2 := hmac_pad_setup_step2 o _ 2 (Or.inl rfl) (by simpa using hpc3) hh3 hf3 (by rw [hls3]; exact hls2')
          (by rw [hg3 15 (by decide) (by decide) (by decide), hx15_2])
        dsimp only at hp2
        rcases hp2 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, hx7_4, hx8_4, hg4⟩
        have happ := hmac_inner_apply_pad o _ (word_msg_s0 + 16 + k) (word_msg_s1 + 16 + k)
          (word_hmac_msg_s0 + k) (word_hmac_msg_s1 + k) 0x0000ffff#32 0x00800000#32
          hd0 hd1 hs0 hs1 hdisj (by simpa using hpc4) hh4 hf4 (by rw [hls4, hls3]; exact hls2') hx7_4 hx8_4
          (by rw [hg4 10 (by decide) (by decide) (by decide), hg3 10 (by decide) (by decide) (by decide), hg2 10 (by decide), hx10])
          (by rw [hg4 11 (by decide) (by decide) (by decide), hg3 11 (by decide) (by decide) (by decide), hg2 11 (by decide), hx11])
          (by rw [hg4 12 (by decide) (by decide) (by decide), hg3 12 (by decide) (by decide) (by decide), hg2 12 (by decide), hx12])
          (by rw [hg4 13 (by decide) (by decide) (by decide), hg3 13 (by decide) (by decide) (by decide), hg2 13 (by decide), hx13])
          (by rw [hdm4, hdm3, hdm2]; exact hzero)
        dsimp only at happ
        rcases happ with ⟨hpc5, hh5, hf5, hcs5, hls5, hdm5_out, hdm5_xor, hg5⟩
        refine ⟨3 + 2 + 5 + 5 + 18, ?_⟩
        dsimp only; rw [runN_add (a := 3 + 2 + 5 + 5), runN_add (a := 3 + 2 + 5), runN_add (a := 3 + 2), runN_add (a := 3)]
        refine ⟨hpc5, hh5, hf5, by rw [hcs5, hcs4, hcs3, hcs2], by rw [hls5, hls4, hls3, hls2],
                fun w hw0 hw1 => by rw [hdm5_out w hw0 hw1, hdm4, hdm3, hdm2], ?_, ?_⟩
        · intro j hj
          rw [hdm5_xor, hdm4, hdm3, hdm2, hmac_pad_word_bytes_2 _ j hj]
          have h1 : (4 * k + j < msgLen) ↔ (j < 2) := by omega
          have h2 : (4 * k + j = msgLen) ↔ (j = 2) := by omega
          simp [h1, h2]
        · intro r hr
          have hne : r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 17 := by refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
          rw [hg5 r hr, hg4 r hne.1 hne.2.1 hne.2.2, hg3 r hne.1 hne.2.1 hne.2.2, hg2 r hne.2.2]
      · -- Case 6: `rem == 3` (5 + 5 + 3 + 18 insns)
        have hx15_3 : (runN hkdfProg o 2 (runN hkdfProg o 3 s)).gprs 15 = BitVec.ofNat 32 3 := by
          rw [hg2 15 (by decide), hx15, hr3]; have : ((4 * k + 3 : Nat) : Int) - 4 * (k : Int) = 3 := by omega
          rw [this]; rfl
        have hp1 := hmac_pad_setup_step1 o (runN hkdfProg o 2 (runN hkdfProg o 3 s)) 3 (Or.inr (Or.inr rfl)) hpc2 hh2 hf2 hls2' hx15_3
        dsimp only at hp1
        rcases hp1 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, _hx7_3, _hx8_3, hx17_3, hg3⟩
        have hp2 := hmac_pad_setup_step2 o _ 3 (Or.inr rfl) (by simpa using hpc3) hh3 hf3 (by rw [hls3]; exact hls2')
          (by rw [hg3 15 (by decide) (by decide) (by decide), hx15_3])
        dsimp only at hp2
        rcases hp2 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, _hx7_4, _hx8_4, hg4⟩
        have hp3 := hmac_pad_setup_step3 o _ (by simpa using hpc4) hh4 hf4 (by rw [hls4, hls3]; exact hls2')
        dsimp only at hp3
        rcases hp3 with ⟨hpc5, hh5, hf5, hcs5, hls5, hdm5, hx7_5, hx8_5, hg5⟩
        have happ := hmac_inner_apply_pad o _ (word_msg_s0 + 16 + k) (word_msg_s1 + 16 + k)
          (word_hmac_msg_s0 + k) (word_hmac_msg_s1 + k) 0x00ffffff#32 0x80000000#32
          hd0 hd1 hs0 hs1 hdisj hpc5 hh5 hf5 (by rw [hls5, hls4, hls3]; exact hls2') hx7_5 hx8_5
          (by rw [hg5 10 (by decide) (by decide), hg4 10 (by decide) (by decide) (by decide), hg3 10 (by decide) (by decide) (by decide), hg2 10 (by decide), hx10])
          (by rw [hg5 11 (by decide) (by decide), hg4 11 (by decide) (by decide) (by decide), hg3 11 (by decide) (by decide) (by decide), hg2 11 (by decide), hx11])
          (by rw [hg5 12 (by decide) (by decide), hg4 12 (by decide) (by decide) (by decide), hg3 12 (by decide) (by decide) (by decide), hg2 12 (by decide), hx12])
          (by rw [hg5 13 (by decide) (by decide), hg4 13 (by decide) (by decide) (by decide), hg3 13 (by decide) (by decide) (by decide), hg2 13 (by decide), hx13])
          (by rw [hdm5, hdm4, hdm3, hdm2]; exact hzero)
        dsimp only at happ
        rcases happ with ⟨hpc6, hh6, hf6, hcs6, hls6, hdm6_out, hdm6_xor, hg6⟩
        refine ⟨3 + 2 + 5 + 5 + 3 + 18, ?_⟩
        dsimp only; rw [runN_add (a := 3 + 2 + 5 + 5 + 3), runN_add (a := 3 + 2 + 5 + 5), runN_add (a := 3 + 2 + 5), runN_add (a := 3 + 2), runN_add (a := 3)]
        refine ⟨hpc6, hh6, hf6, by rw [hcs6, hcs5, hcs4, hcs3, hcs2], by rw [hls6, hls5, hls4, hls3, hls2],
                fun w hw0 hw1 => by rw [hdm6_out w hw0 hw1, hdm5, hdm4, hdm3, hdm2], ?_, ?_⟩
        · intro j hj
          rw [hdm6_xor, hdm5, hdm4, hdm3, hdm2, hmac_pad_word_bytes_3 _ j hj]
          have h1 : (4 * k + j < msgLen) ↔ (j < 3) := by omega
          have h2 : (4 * k + j = msgLen) ↔ (j = 3) := by omega
          simp [h1, h2]
        · intro r hr
          have hne : r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 17 := by refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
          rw [hg6 r hr, hg5 r hne.1 hne.2.1, hg4 r hne.1 hne.2.1 hne.2.2, hg3 r hne.1 hne.2.1 hne.2.2, hg2 r hne.2.2]

private theorem hmac_inner_word_loop (o : Oracles) (msgLen : Nat) (hml : msgLen ≤ 119) :
    ∀ (rem : Nat), 1 ≤ rem → rem ≤ 30 →
    ∀ (s : State),
    let k := 30 - rem
    s.pc = 172 → s.halted = false → s.faulted = false →
    LoopEndOutside s.loopStack 147 648 →
    s.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 16 + k)) →
    s.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 16 + k)) →
    s.gprs 12 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + k)) →
    s.gprs 13 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + k)) →
    s.gprs 15 = BitVec.ofInt 32 ((msgLen : Int) - 4 * (k : Int)) →
    s.gprs 21 = BitVec.ofNat 32 rem →
    (∀ t, k ≤ t → t < 30 → s.dmem (word_msg_s0 + 16 + t) = s.dmem (word_msg_s1 + 16 + t)) →
    ∃ n : Nat,
      let s' := runN hkdfProg o n s
      s'.pc = 227 ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
      (∀ w, (w < word_msg_s0 + 16 + k ∨ word_msg_s0 + 46 ≤ w) →
            (w < word_msg_s1 + 16 + k ∨ word_msg_s1 + 46 ≤ w) → s'.dmem w = s.dmem w) ∧
      (∀ t, k ≤ t → t < 30 → ∀ j, j < 4 →
        (((s'.dmem (word_msg_s0 + 16 + t) ^^^ s'.dmem (word_msg_s1 + 16 + t)) >>> (j * 8)).truncate 8) =
          if 4 * t + j < msgLen then
            (((s.dmem (word_hmac_msg_s0 + t) ^^^ s.dmem (word_hmac_msg_s1 + t)) >>> (j * 8)).truncate 8)
          else if 4 * t + j = msgLen then 0x80#8
          else 0#8) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  intro rem
  induction rem with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hle s
    dsimp only
    intro hpc hh hf hls hx10 hx11 hx12 hx13 hx15 hx21 hzero
    let k := 30 - (m + 1)
    have hk30 : k < 30 := by omega
    have hbody := hmac_inner_word_body o s msgLen k hml hk30 hpc hh hf hls hx10 hx11 hx12 hx13 hx15
      (hzero k (Nat.le_refl k) hk30)
    rcases hbody with ⟨n1, hpc1, hh1, hf1, hcs1, hls1, hdm1_out, hdm1_in, hg1⟩
    have hnext := hmac_inner_word_next o (runN hkdfProg o n1 s)
      (word_msg_s0 + 16 + k) (word_msg_s1 + 16 + k) (word_hmac_msg_s0 + k) (word_hmac_msg_s1 + k)
      (m + 1) ((msgLen : Int) - 4 * (k : Int)) (by omega) hle hpc1 hh1 hf1 (by rw [hls1]; exact hls)
      (by rw [hg1 10 (by decide), hx10]) (by rw [hg1 11 (by decide), hx11])
      (by rw [hg1 12 (by decide), hx12]) (by rw [hg1 13 (by decide), hx13])
      (by rw [hg1 15 (by decide), hx15]) (by rw [hg1 21 (by decide), hx21])
    dsimp only at hnext
    rcases hnext with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hx10_2, hx11_2, hx12_2, hx13_2, hx15_2, hx21_2, hg2⟩
    cases m with
    | zero =>
      refine ⟨n1 + 7, ?_⟩
      rw [runN_add]
      refine ⟨by simpa using hpc2, hh2, hf2, by rw [hcs2, hcs1], by rw [hls2, hls1], ?_, ?_,
              fun r hr => by rw [hg2 r hr, hg1 r (by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)]⟩
      · intro w hw0 hw1; rw [hdm2, hdm1_out w (by omega) (by omega)]
      · intro t hlo hhi j hj
        have htk : t = k := by omega
        subst htk; rw [hdm2]; exact hdm1_in j hj
    | succ m' =>
      have hgt : m' + 1 + 1 > 1 := by omega
      simp only [hgt, ite_true] at hpc2
      have hk_succ : 30 - (m' + 1) = k + 1 := by omega
      have hsub_eq : ((msgLen : Int) - 4 * (k : Int)) - 4 = (msgLen : Int) - 4 * ((k + 1 : Nat) : Int) := by omega
      have hrec := ih (by omega) (by omega) (runN hkdfProg o 7 (runN hkdfProg o n1 s))
        hpc2 hh2 hf2 (by rw [hls2, hls1]; exact hls)
        (by rw [hk_succ, hx10_2]; congr 1)
        (by rw [hk_succ, hx11_2]; congr 1)
        (by rw [hk_succ, hx12_2]; congr 1)
        (by rw [hk_succ, hx13_2]; congr 1)
        (by rw [hk_succ, hx15_2, hsub_eq])
        (by rw [hx21_2]; congr 1)
        (fun t hlo hhi => by
          rw [hdm2,
              hdm1_out (word_msg_s0 + 16 + t) (by omega) (by unfold word_msg_s0 word_msg_s1; omega),
              hdm1_out (word_msg_s1 + 16 + t) (by unfold word_msg_s0 word_msg_s1; omega) (by omega)]
          exact hzero t (by omega) hhi)
      rcases hrec with ⟨n2, hpc3, hh3, hf3, hcs3, hls3, hdm3_out, hdm3_in, hg3⟩
      refine ⟨n1 + 7 + n2, ?_⟩
      rw [runN_add (a := n1 + 7), runN_add (a := n1)]
      refine ⟨hpc3, hh3, hf3, by rw [hcs3, hcs2, hcs1], by rw [hls3, hls2, hls1], ?_, ?_,
              fun r hr => by rw [hg3 r hr, hg2 r hr, hg1 r (by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)]⟩
      · intro w hw0 hw1
        rw [hdm3_out w (by omega) (by omega), hdm2, hdm1_out w (by omega) (by omega)]
      · intro t hlo hhi j hj
        by_cases htk : t = k
        · subst htk
          rw [hdm3_out (word_msg_s0 + 16 + k) (Or.inl (by omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
              hdm3_out (word_msg_s1 + 16 + k) (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by omega)),
              hdm2]
          exact hdm1_in j hj
        · have hge : 30 - (m' + 1) ≤ t := by omega
          rw [hdm3_in t hge hhi j hj, hdm2,
              hdm1_out (word_hmac_msg_s0 + t) (by unfold word_msg_s0 word_hmac_msg_s0; omega) (by unfold word_msg_s1 word_hmac_msg_s0; omega),
              hdm1_out (word_hmac_msg_s1 + t) (by unfold word_msg_s0 word_hmac_msg_s1; omega) (by unfold word_msg_s1 word_hmac_msg_s1; omega)]

/-- Phase C of `hmac_sha256_inner` (pc 227..255): append big-endian bit length, init state, jump to `sha256_masked`. -/
private theorem hmac_inner_phaseC (o : Oracles) (s : State) (msgLen : Nat) (retPc : Nat) (cs : List Nat)
    (hml : msgLen ≤ 119)
    (hdata : DataIntact s.dmem)
    (hpc : s.pc = 227) (hh : s.halted = false) (hf : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (_hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 147 648)
    (hx14 : s.gprs 14 = BitVec.ofNat 32 msgLen) :
    ∃ n : Nat,
      let s' := runN hkdfProg o n s
      let numBlocks := if msgLen < 56 then 2 else 3
      let lenWord := if msgLen < 56 then word_msg_s0 + 31 else word_msg_s0 + 47
      let x7 : Word32 := (BitVec.ofNat 32 msgLen + 0x40#32) <<< 3
      let x8 : Word32 := (x7 <<< 24) ||| (((x7 >>> 8) &&& 0xff#32) <<< 16)
      s'.pc = pc_sha256_masked ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = retPc :: cs ∧ s'.loopStack = s.loopStack ∧
      DataIntact s'.dmem ∧
      dmemReadWdr s'.dmem word_state_s0 ^^^ dmemReadWdr s'.dmem word_state_s1 = packShaState initShaState ∧
      (∀ w, (w < 432 ∨ 448 ≤ w) → w ≠ lenWord → s'.dmem w = s.dmem w) ∧
      s'.dmem lenWord = s.dmem lenWord ^^^ x8 ∧
      s'.gprs 10 = BitVec.ofNat 32 (4 * word_msg_s0) ∧
      s'.gprs 11 = BitVec.ofNat 32 (4 * word_msg_s1) ∧
      s'.gprs 30 = BitVec.ofNat 32 numBlocks ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  have hls_sub : ∀ a b, 147 ≤ a → b ≤ 648 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  -- 227..236 (10 insns)
  have h1 :
      let s1 := runN hkdfProg o 10 s
      let x7 : Word32 := (BitVec.ofNat 32 msgLen + 0x40#32) <<< 3
      s1.pc = (if msgLen < 56 then 242 else 237) ∧
      s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.gprs 8 = ((x7 <<< 24) ||| (((x7 >>> 8) &&& 0xff#32) <<< 16)) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdfProg_227)
          (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_slli (hp := hkdfProg_228)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_slli (hp := hkdfProg_229)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_srli (hp := hkdfProg_230)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_andi_reg (hp := hkdfProg_231)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_slli (hp := hkdfProg_232)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_or (hp := hkdfProg_233)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_234)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_srli (hp := hkdfProg_235)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bne_zero (hp := hkdfProg_236)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    have hsub56 : BitVec.ofNat 32 msgLen + 0xffffffc8#32 = BitVec.ofInt 32 ((msgLen : Int) - 56) := by
      have hc : (0xffffffc8#32 : Word32) = BitVec.ofInt 32 (-56) := by decide
      rw [hc, ← bv32_ofInt_eq_ofNat, ← BitVec.ofInt_add]; congr 1
    refine ⟨?_, rfl, rfl, hcs, rfl, rfl, by simp [setX, hx14], ?_⟩
    · simp [setX, hx14, hsub56]
      by_cases hlt : msgLen < 56
      · rw [bv32_sign_neg _ (by omega) (by omega)]; simp [hlt]
      · rw [bv32_sign_nonneg _ (by omega) (by omega)]; simp [hlt]
    · intro r hr
      have hne : r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 17 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp [setX, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hx8_1, hg1⟩
  have hls1' : LoopEndOutside (runN hkdfProg o 10 s).loopStack 147 648 := by rw [hls1]; exact hls
  -- Branch 237..241 (5 insns) or 242..245 (4 insns) -> pc 246
  have h2 :
      ∃ n2 : Nat,
        let s2 := runN hkdfProg o n2 (runN hkdfProg o 10 s)
        s2.pc = 246 ∧ s2.halted = false ∧ s2.faulted = false ∧
        s2.callStack = retPc :: cs ∧ s2.loopStack = s.loopStack ∧ s2.dmem = s.dmem ∧
        s2.gprs 8 = (runN hkdfProg o 10 s).gprs 8 ∧
        s2.gprs 10 = BitVec.ofNat 32 (4 * (if msgLen < 56 then word_msg_s0 + 31 else word_msg_s0 + 47)) ∧
        s2.gprs 30 = BitVec.ofNat 32 (if msgLen < 56 then 2 else 3) ∧
        (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s2.gprs r = s.gprs r) := by
    by_cases hlt : msgLen < 56
    · simp only [hlt, ite_true] at hpc1 ⊢
      refine ⟨4, ?_⟩
      rw [runN_succ, step_addi_reg hh1 hf1 (by rw [hpc1]; exact hkdfProg_242)
            (by decide) (by decide) (by decide)
            (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
      dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_lui (hp := hkdfProg_243)]
      rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_addi_reg (hp := hkdfProg_244)]
      rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_addi_reg (hp := hkdfProg_245)]
      rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, hcs1, hls1, hdm1, by simp [setX],
              by simp [setX]; decide, by simp [setX], ?_⟩
      intro r hr
      have hne : r ≠ 10 ∧ r ≠ 30 := by refine ⟨?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp [setX, hne.1, hne.2, hg1 r hr]
    · simp only [hlt, ite_false] at hpc1 ⊢
      refine ⟨5, ?_⟩
      rw [runN_succ, step_addi_reg hh1 hf1 (by rw [hpc1]; exact hkdfProg_237)
            (by decide) (by decide) (by decide)
            (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
      dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_lui (hp := hkdfProg_238)]
      rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_addi_reg (hp := hkdfProg_239)]
      rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_addi_reg (hp := hkdfProg_240)]
      rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_jal_jump (hp := hkdfProg_241)]
      · rw [runN_zero]; dsimp only [advanceMai]
        refine ⟨rfl, rfl, rfl, hcs1, hls1, hdm1, by simp [setX],
                by simp [setX]; decide, by simp [setX], ?_⟩
        intro r hr
        have hne : r ≠ 10 ∧ r ≠ 30 := by refine ⟨?_, ?_⟩ <;> (intro h; subst h; simp at hr)
        simp [setX, hne.1, hne.2, hg1 r hr]
      · rfl
      · rfl
      · dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide)
  rcases h2 with ⟨n2, hpc2, hh2, hf2, hcs2, hls2, hdm2, hx8_2, hx10_2, hx30_2, hg2⟩
  have hls2' : LoopEndOutside (runN hkdfProg o n2 (runN hkdfProg o 10 s)).loopStack 147 648 := by rw [hls2]; exact hls
  -- 246..250 (5 insns): xor bitlen into lenWord, jal sha256_init_state_masked
  let lenWord := if msgLen < 56 then word_msg_s0 + 31 else word_msg_s0 + 47
  have hlw_lt : lenWord < 1024 := by dsimp only [lenWord]; unfold word_msg_s0; split <;> omega
  have hlw_ge : 104 ≤ lenWord := by dsimp only [lenWord]; unfold word_msg_s0; split <;> omega
  have hlw_lt432 : lenWord < 432 := by dsimp only [lenWord]; unfold word_msg_s0; split <;> omega
  have ha_lw : addrOffset (BitVec.ofNat 32 (4 * lenWord)) 0 / 4 = lenWord := addrOffset_word_zero lenWord hlw_lt
  have h3 :
      let s3 := runN hkdfProg o 5 (runN hkdfProg o n2 (runN hkdfProg o 10 s))
      s3.pc = pc_sha256_init_state_masked ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = 251 :: retPc :: cs ∧ s3.loopStack = s.loopStack ∧
      s3.dmem = dmemWriteWord s.dmem lenWord (s.dmem lenWord ^^^ (runN hkdfProg o 10 s).gprs 8) ∧
      s3.gprs 30 = BitVec.ofNat 32 (if msgLen < 56 then 2 else 3) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s3.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lw hh2 hf2 (by rw [hpc2]; exact hkdfProg_246)
          (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    dsimp only [advanceMai]; rw [hpc2]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_xor (hp := hkdfProg_247)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_sw (hp := hkdfProg_248)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_249)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_250)]
    · rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcs2], hls2,
              by dsimp only [lenWord] at ha_lw ⊢; simp [setX, hx8_2, hx10_2, ha_lw, hdm2],
              by simp [setX, hx30_2], ?_⟩
      intro r hr
      have hne : r ≠ 5 := by intro h; subst h; simp at hr
      simp [setX, hne, hg2 r hr]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide)
  dsimp only at h3
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hx30_3, hg3⟩
  -- Call `sha256_init_state_masked` (21 insns)
  have h4 := sha256_init_state_masked_spec o _ 251 (retPc :: cs)
    (by rw [hdm3]; exact dataIntact_writeWord hdata lenWord _ hlw_ge)
    hpc3 hh3 hf3 hcs3 (by decide) (by rw [hls3]; exact hls_sub 295 339 (by decide) (by decide))
  dsimp only at h4
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdata4, hinit4, hdm4, hg4⟩
  -- 251..255 (5 insns): set x10 = msg_s0, x11 = msg_s1, jal x0, sha256_masked
  have hls4' : LoopEndOutside (runN hkdfProg o 21 (runN hkdfProg o 5 (runN hkdfProg o n2 (runN hkdfProg o 10 s)))).loopStack 147 648 := by
    rw [hls4, hls3]; exact hls
  refine ⟨10 + n2 + 5 + 21 + 5, ?_⟩
  dsimp only
  rw [runN_add (a := 10 + n2 + 5 + 21), runN_add (a := 10 + n2 + 5),
      runN_add (a := 10 + n2), runN_add (a := 10)]
  rw [runN_succ, step_lui hh4 hf4 (by rw [hpc4]; exact hkdfProg_251)
        (by decide) (by decide) (loopEndNe_of_outside hls4' (by rw [hpc4]; decide) (by rw [hpc4]; decide))]
  dsimp only [advanceMai]; rw [hpc4]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_252)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdfProg_253)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdfProg_254)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_jal_jump (hp := hkdfProg_255)]
  · rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨rfl, rfl, rfl, hcs4, by rw [hls4, hls3], hdata4, hinit4, ?_, ?_,
            by simp [setX]; decide, by simp [setX]; decide,
            by simp [setX, hg4 30 (by decide) (by decide) (by decide) (by decide) (by decide), hx30_3], ?_⟩
    · intro w hw hne; rw [hdm4 w hw, hdm3, dmemWriteWord_ne _ _ _ _ hne]
    · rw [hdm4 lenWord (Or.inl hlw_lt432), hdm3, dmemWriteWord]; simp only [ite_true]; rw [hx8_1]
    · intro r hr
      have hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 10 ∧ r ≠ 11 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp [setX, hne.2.2.2.1, hne.2.2.2.2]
      rw [hg4 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2, hg3 r hr]
  · rfl
  · rfl
  · dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide)

theorem hmac_sha256_inner_spec (o : Oracles) (s : State)
    (keyBlock : List Byte) (msgLen retPc : Nat) (cs : List Nat)
    (hkb_len : keyBlock.length = 64)
    (hml : msgLen ≤ 119)
    (hdata : DataIntact s.dmem)
    (hpc : s.pc = pc_hmac_sha256_inner)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 147 648)
    (hx14 : s.gprs 14 = BitVec.ofNat 32 msgLen)
    (hkb : ∀ i, i < 64 → dmemUnmaskedByte s.dmem word_msg_s0 word_msg_s1 i = keyBlock.getD i 0#8) :
    ∃ n : Nat,
      let s' := runN hkdfProg o n s
      let msg := dmemUnmaskedBytes s.dmem word_hmac_msg_s0 word_hmac_msg_s1 msgLen
      let padded := sha256Pad (keyBlock ++ msg)
      let numBlocks := padded.length / 64
      s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
      DataIntact s'.dmem ∧
      dmemReadWdr s'.dmem word_state_s0 ^^^ dmemReadWdr s'.dmem word_state_s1 =
        packShaState (sha256Blocks initShaState padded numBlocks) ∧
      (∀ w, (w < 352 ∨ 448 ≤ w) → s'.dmem w = s.dmem w) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  change s.pc = 147 at hpc
  have hls_sub : ∀ a b, 147 ≤ a → b ≤ 648 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  -- Phase A (34 insns)
  have hA := hmac_inner_phaseA o s msgLen hpc hhalt hfault hls hx14
  dsimp only at hA
  rcases hA with ⟨hpcA, hhA, hfA, hcsA, hlsA, hdmA_out, hdmA_zero, hx10A, hx11A, hx12A, hx13A, hx15A, hx21A, hgA⟩
  -- Phase B (30-word loop)
  have hB := hmac_inner_word_loop o msgLen hml 30 (by omega) (by omega) (runN hkdfProg o 34 s)
    hpcA hhA hfA (by rw [hlsA]; exact hls) hx10A hx11A hx12A hx13A hx15A hx21A
    (fun t _ hhi => by simpa [word_msg_s0, word_msg_s1] using hdmA_zero t (by omega))
  rcases hB with ⟨nB, hpcB, hhB, hfB, hcsB, hlsB, hdmB_out, hdmB_in, hgB⟩
  -- Phase C (bitlen + init + jump to sha256_masked)
  have hdataB : DataIntact (runN hkdfProg o nB (runN hkdfProg o 34 s)).dmem := by
    intro i hi
    rw [hdmB_out i (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)),
        hdmA_out i (Or.inl (by omega)) (Or.inl (by omega))]
    exact hdata i hi
  have hC := hmac_inner_phaseC o (runN hkdfProg o nB (runN hkdfProg o 34 s)) msgLen retPc cs hml hdataB
    hpcB hhB hfB (by rw [hcsB, hcsA, hcs]) hret (by rw [hlsB, hlsA]; exact hls)
    (by rw [hgB 14 (by decide), hgA 14 (by decide), hx14])
  rcases hC with ⟨nC, hpcC, hhC, hfC, hcsC, hlsC, hdataC, hinitC, hdmC_out, hdmC_lw, hx10C, hx11C, hx30C, hgC⟩
  -- Tail-call `sha256_masked`
  let numBlocks := if msgLen < 56 then 2 else 3
  have hnum_lo : 1 ≤ numBlocks := by dsimp only [numBlocks]; split <;> omega
  have hnum_hi : numBlocks ≤ 20 := by dsimp only [numBlocks]; split <;> omega
  have hb0 : word_msg_s0 + 16 * numBlocks < 516 := by dsimp only [numBlocks]; unfold word_msg_s0; split <;> omega
  have hb1 : word_msg_s1 + 16 * numBlocks < 516 := by dsimp only [numBlocks]; unfold word_msg_s1; split <;> omega
  have hSha := sha256_masked_spec o (runN hkdfProg o nC (runN hkdfProg o nB (runN hkdfProg o 34 s)))
    word_msg_s0 word_msg_s1 numBlocks initShaState retPc cs hnum_lo hnum_hi hb0 hb1 hdataC
    hpcC hhC hfC hcsC hret (by rw [hlsC, hlsB, hlsA]; exact hls_sub 340 648 (by decide) (by decide))
    hinitC hx10C hx11C hx30C
  dsimp only at hSha
  rcases hSha with ⟨hpcS, hhS, hfS, hcsS, hlsS, _hcntS, hdataS, hstS, hdmS_out, hgS⟩
  -- Compose!
  refine ⟨34 + nB + nC + (45 + numBlocks * 18417), ?_⟩
  dsimp only
  rw [runN_add (a := 34 + nB + nC), runN_add (a := 34 + nB), runN_add (a := 34)]
  refine ⟨hpcS, hhS, hfS, hcsS, by rw [hlsS, hlsC, hlsB, hlsA], hdataS, ?_, ?_,
          fun r hr => by rw [hgS r hr, hgC r hr, hgB r hr, hgA r hr]⟩
  · -- Prove `sha256DmemBlocks = sha256Blocks` using `sha256DmemBlocks_eq_sha256Blocks`!
    let msg := dmemUnmaskedBytes s.dmem word_hmac_msg_s0 word_hmac_msg_s1 msgLen
    have hmsg_len : msg.length = msgLen := dmemUnmaskedBytes_length _ _ _ _
    have hpad_len : (sha256Pad (keyBlock ++ msg)).length = numBlocks * 64 := by
      simpa [hmsg_len, numBlocks] using sha256Pad_key64_len keyBlock msg hkb_len (by omega)
    have hdiv : (sha256Pad (keyBlock ++ msg)).length / 64 = numBlocks := by rw [hpad_len]; omega
    rw [hdiv, hstS]
    apply congrArg packShaState
    apply sha256DmemBlocks_eq_sha256Blocks
    intro i hi
    have hpad_i := sha256Pad_key64_getD keyBlock msg hkb_len (by omega) i (by simpa [hmsg_len, numBlocks] using hi)
    dsimp only at hpad_i
    rw [hmsg_len] at hpad_i
    rw [hpad_i]
    let sC := runN hkdfProg o nC (runN hkdfProg o nB (runN hkdfProg o 34 s))
    let sB := runN hkdfProg o nB (runN hkdfProg o 34 s)
    let sA := runN hkdfProg o 34 s
    let lenWord := if msgLen < 56 then word_msg_s0 + 31 else word_msg_s0 + 47
    have hnb_eq : (if msgLen < 56 then 2 else 3) = numBlocks := rfl
    rw [hnb_eq]
    by_cases h1 : i < 64
    · -- Key block bytes `0..63` (words 336..351 and 384..399), untouched!
      simp only [h1, ite_true]
      rw [← hkb i h1]
      rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word]
      have hw0_ne : word_msg_s0 + i / 4 ≠ lenWord := by dsimp only [lenWord]; unfold word_msg_s0; split <;> omega
      have hw1_ne : word_msg_s1 + i / 4 ≠ lenWord := by dsimp only [lenWord]; unfold word_msg_s0 word_msg_s1; split <;> omega
      rw [hdmC_out _ (Or.inl (by unfold word_msg_s0; omega)) hw0_ne,
          hdmC_out _ (Or.inl (by unfold word_msg_s1; omega)) hw1_ne,
          hdmB_out _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
          hdmB_out _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)),
          hdmA_out _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0; omega)),
          hdmA_out _ (Or.inr (by unfold word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega))]
    · -- Message + padding + length bytes `64 .. numBlocks*64 - 1`
      simp only [h1, ite_false]
      by_cases hlen_pos : i < numBlocks * 64 - 4
      · -- Not the last 4 bytes (not `lenWord`)
        have hw0_ne : word_msg_s0 + i / 4 ≠ lenWord := by
          by_cases h56 : msgLen < 56 <;> simp [h56, lenWord, numBlocks] at hlen_pos ⊢ <;> omega
        have hw1_ne : word_msg_s1 + i / 4 ≠ lenWord := by
          dsimp only [lenWord]; unfold word_msg_s0 word_msg_s1; split <;> omega
        rw [dmemUnmaskedByte_word,
            hdmC_out _ (Or.inl (by unfold word_msg_s0; dsimp only [numBlocks] at hi; split at hi <;> omega)) hw0_ne,
            hdmC_out _ (Or.inl (by unfold word_msg_s1; dsimp only [numBlocks] at hi; split at hi <;> omega)) hw1_ne]
        let t := i / 4 - 16
        have ht_eq0 : word_msg_s0 + i / 4 = word_msg_s0 + 16 + t := by omega
        have ht_eq1 : word_msg_s1 + i / 4 = word_msg_s1 + 16 + t := by omega
        rw [ht_eq0, ht_eq1]
        by_cases ht30 : t < 30
        · have hb_t := hdmB_in t (by omega) ht30 (i % 4) (by omega)
          rw [hb_t]
          have h4tj : 4 * t + i % 4 = i - 64 := by omega
          rw [h4tj]
          have hs_hm0 : sA.dmem (word_hmac_msg_s0 + t) = s.dmem (word_hmac_msg_s0 + t) :=
            hdmA_out _ (Or.inr (by unfold word_hmac_msg_s0; omega)) (Or.inr (by unfold word_hmac_msg_s0; omega))
          have hs_hm1 : sA.dmem (word_hmac_msg_s1 + t) = s.dmem (word_hmac_msg_s1 + t) :=
            hdmA_out _ (Or.inr (by unfold word_hmac_msg_s1; omega)) (Or.inr (by unfold word_hmac_msg_s1; omega))
          rw [hs_hm0, hs_hm1]
          by_cases h2 : i < 64 + msgLen
          · have h2' : i - 64 < msgLen := by omega
            simp only [h2, h2', ite_true]
            rw [dmemUnmaskedBytes_getD _ _ _ _ _ h2', dmemUnmaskedByte_word]
            have hd_t : (i - 64) / 4 = t := by omega
            have hm_t : (i - 64) % 4 = i % 4 := by omega
            rw [hd_t, hm_t]
          · by_cases h3 : i = 64 + msgLen
            · have h2' : ¬(i - 64 < msgLen) := by omega
              have h3' : i - 64 = msgLen := by omega
              simp [h3]
            · have h2' : ¬(i - 64 < msgLen) := by omega
              have h3' : ¬(i - 64 = msgLen) := by omega
              simp [h2, h2', h3, h3', hlen_pos]
        · -- `t = 30` (bytes 184..187 in 3-block case): untouched zero-share!
          have ht32 : t < 32 := by by_cases h56 : msgLen < 56 <;> simp [h56, numBlocks] at hi <;> omega
          have h2 : ¬(i < 64 + msgLen) := by omega
          have h3 : ¬(i = 64 + msgLen) := by omega
          rw [hdmB_out _ (Or.inr (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
              hdmB_out _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inr (by unfold word_msg_s1; omega))]
          have hz := hdmA_zero t ht32
          have ha_z : word_msg_s0 + 16 + t = 352 + t := by unfold word_msg_s0; omega
          have hb_z : word_msg_s1 + 16 + t = 400 + t := by unfold word_msg_s1; omega
          rw [ha_z, hb_z, hz, BitVec.xor_self]
          simp [h2, h3, hlen_pos]
      · -- Last 4 bytes (`i ∈ [numBlocks*64 - 4 .. numBlocks*64 - 1]`): `lenWord`!
        have h2 : ¬(i < 64 + msgLen) := by dsimp only [numBlocks] at hlen_pos; split at hlen_pos <;> omega
        have h3 : ¬(i = 64 + msgLen) := by dsimp only [numBlocks] at hlen_pos; split at hlen_pos <;> omega
        simp only [h2, h3, hlen_pos, ite_false]
        have hw0_eq : word_msg_s0 + i / 4 = lenWord := by
          by_cases h56 : msgLen < 56 <;> simp [h56, lenWord, numBlocks] at hlen_pos hi ⊢ <;> omega
        have hw1_ne : word_msg_s1 + i / 4 ≠ lenWord := by
          dsimp only [lenWord]; unfold word_msg_s0 word_msg_s1; split <;> omega
        rw [dmemUnmaskedByte_word, hw0_eq, hdmC_lw,
            hdmC_out _ (Or.inl (by unfold word_msg_s1; dsimp only [numBlocks] at hi; split at hi <;> omega)) hw1_ne]
        -- Show `sB.dmem lenWord = sB.dmem (word_msg_s1 + i / 4)` (both are zero-shares!)
        have hsame : sB.dmem lenWord = sB.dmem (word_msg_s1 + i / 4) := by
          by_cases h56 : msgLen < 56
          · -- 2-block: word 31 (`t = 15`), `4*15 = 60 > 55 ≥ msgLen`, untouched by Phase B!
            have hi_div : i / 4 = 31 := by dsimp only [numBlocks] at hlen_pos hi; simp [h56] at hlen_pos hi; omega
            have hlw : lenWord = word_msg_s0 + 16 + 15 := by dsimp only [lenWord]; simp [h56]
            have h15_bytes : ∀ j, j < 4 →
                (((sB.dmem (word_msg_s0 + 16 + 15) ^^^ sB.dmem (word_msg_s1 + 16 + 15)) >>> (j * 8)).truncate 8) = 0#8 := by
              intro j hj
              rw [hdmB_in 15 (by omega) (by omega) j hj]
              have ha : ¬(4 * 15 + j < msgLen) := by omega
              have hb : ¬(4 * 15 + j = msgLen) := by omega
              simp [ha, hb]
            have hxor0 : sB.dmem (word_msg_s0 + 16 + 15) ^^^ sB.dmem (word_msg_s1 + 16 + 15) = 0#32 := by
              have h0 := h15_bytes 0 (by decide); have h1 := h15_bytes 1 (by decide)
              have h2 := h15_bytes 2 (by decide); have h3 := h15_bytes 3 (by decide)
              have hall : ∀ x : Word32,
                  (x >>> 0).truncate 8 = 0#8 → (x >>> 8).truncate 8 = 0#8 →
                  (x >>> 16).truncate 8 = 0#8 → (x >>> 24).truncate 8 = 0#8 → x = 0#32 := by
                intro x hx0 hx1 hx2 hx3; bv_decide
              exact hall _ h0 h1 h2 h3
            have heq_w : ∀ a b : Word32, a ^^^ b = 0#32 → a = b := by intro a b h; bv_decide
            rw [hlw, hi_div]
            exact heq_w _ _ hxor0
          · -- 3-block: word 47 (`t = 31`), untouched by Phase B (`t ≥ 30`), directly from Phase A!
            have hi_div : i / 4 = 47 := by dsimp only [numBlocks] at hlen_pos hi; simp [h56] at hlen_pos hi; omega
            have hlw : lenWord = word_msg_s0 + 47 := by dsimp only [lenWord]; simp [h56]
            rw [hlw, hi_div,
                hdmB_out _ (Or.inr (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
                hdmB_out _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inr (by unfold word_msg_s1; omega))]
            simpa [word_msg_s0, word_msg_s1] using hdmA_zero 31 (by decide)
        rw [hsame]
        have hx : ∀ a b : Word32, (a ^^^ b) ^^^ a = b := by intro a b; bv_decide
        rw [hx]
        have hmod : i % 4 = i - (numBlocks * 64 - 4) := by
          by_cases h56 : msgLen < 56 <;> simp [h56, numBlocks] at hlen_pos hi ⊢ <;> omega
        have hcases : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
        rcases hcases with h | h | h | h
        · rw [← hmod, h]; exact hmac_bitlen_word_bytes msgLen hml 0 (by decide)
        · rw [← hmod, h]; exact hmac_bitlen_word_bytes msgLen hml 1 (by decide)
        · rw [← hmod, h]; exact hmac_bitlen_word_bytes msgLen hml 2 (by decide)
        · rw [← hmod, h]; exact hmac_bitlen_word_bytes msgLen hml 3 (by decide)
  · -- DMEM frame: only modifies `352..447` (`msg_s0[16..47]`, `msg_s1[16..47]`, `state_s0`, `state_s1`)!
    intro w hw
    have hlw_in : 352 ≤ (if msgLen < 56 then word_msg_s0 + 31 else word_msg_s0 + 47) ∧
                  (if msgLen < 56 then word_msg_s0 + 31 else word_msg_s0 + 47) < 448 := by
      unfold word_msg_s0; split <;> omega
    rw [hdmS_out w (by omega),
        hdmC_out w (by omega) (by omega),
        hdmB_out w (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega),
        hdmA_out w (by omega) (by omega)]

-- ============================================================================
-- 3. `hmac_sha256_outer` (pc 256..278 + tail-call `sha256_masked`)
-- ============================================================================

theorem hmac_outer_pad_bytes (j : Nat) (hj : j < 32) :
    let wdr := packLanes32 0x00000080#32 0x00000000#32 0x00000000#32 0x00000000#32
                           0x00000000#32 0x00000000#32 0x00000000#32 0x00030000#32
    let bitLen : BitVec 64 := BitVec.ofNat 64 ((64 + 32) * 8)
    ((getLane32 wdr (j / 4)) >>> ((j % 4) * 8)).truncate 8 =
      if j = 0 then 0x80#8
      else if j < 28 then 0#8
      else
        match j - 28 with
        | 0 => (bitLen >>> 24).truncate 8
        | 1 => (bitLen >>> 16).truncate 8
        | 2 => (bitLen >>> 8).truncate 8
        | _ => bitLen.truncate 8 := by
  have hall : ∀ k : Fin 32,
      let wdr := packLanes32 0x00000080#32 0x00000000#32 0x00000000#32 0x00000000#32
                             0x00000000#32 0x00000000#32 0x00000000#32 0x00030000#32
      let bitLen : BitVec 64 := BitVec.ofNat 64 ((64 + 32) * 8)
      ((getLane32 wdr (k.val / 4)) >>> ((k.val % 4) * 8)).truncate 8 =
        if k.val = 0 then 0x80#8
        else if k.val < 28 then 0#8
        else
          match k.val - 28 with
          | 0 => (bitLen >>> 24).truncate 8
          | 1 => (bitLen >>> 16).truncate 8
          | 2 => (bitLen >>> 8).truncate 8
          | _ => bitLen.truncate 8 := by decide
  exact hall ⟨j, hj⟩

theorem hmac_sha256_outer_spec (o : Oracles) (s : State)
    (keyBlock : List Byte) (innerSt : ShaState) (retPc : Nat) (cs : List Nat)
    (hkb_len : keyBlock.length = 64)
    (hdata : DataIntact s.dmem)
    (hpc : s.pc = pc_hmac_sha256_outer)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 256 648)
    (hkb : ∀ i, i < 64 → dmemUnmaskedByte s.dmem word_msg_s0 word_msg_s1 i = keyBlock.getD i 0#8)
    (hinner : dmemReadWdr s.dmem word_state_s0 ^^^ dmemReadWdr s.dmem word_state_s1 = packShaState innerSt) :
    ∃ n : Nat,
      let s' := runN hkdfProg o n s
      let padded := sha256Pad (keyBlock ++ shaStateToBeBytes innerSt)
      s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
      DataIntact s'.dmem ∧
      dmemReadWdr s'.dmem word_state_s0 ^^^ dmemReadWdr s'.dmem word_state_s1 =
        packShaState (sha256Blocks initShaState padded 2) ∧
      (∀ w, (w < 352 ∨ 448 ≤ w) → s'.dmem w = s.dmem w) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  change s.pc = 256 at hpc
  have hls_sub : ∀ a b, 256 ≤ a → b ≤ 648 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  -- Chunk 1: 256..262 (7 insns) -> call `state_to_be_masked`
  have h1 :
      let s1 := runN hkdfProg o 7 s
      s1.pc = pc_state_to_be_masked ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 263 :: retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.gprs 12 = BitVec.ofNat 32 (4 * (word_msg_s0 + 16)) ∧
      s1.gprs 13 = BitVec.ofNat 32 (4 * (word_msg_s1 + 16)) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdfProg_256)
          (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_257)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_258)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_259)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_260)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_261)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_262)]
    · rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcs], rfl, rfl,
              by simp [setX]; decide, by simp [setX]; decide, ?_⟩
      intro r hr
      have hne : r ≠ 12 ∧ r ≠ 13 := by refine ⟨?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp [setX, hne.1, hne.2]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hx12_1, hx13_1, hg1⟩
  rcases (⟨runN hkdfProg o 7 s, rfl⟩ : ∃ x, runN hkdfProg o 7 s = x) with ⟨s1, hs1⟩
  rw [hs1] at hpc1 hh1 hf1 hcs1 hls1 hdm1 hx12_1 hx13_1 hg1
  -- Call `state_to_be_masked` (83 insns)
  have h2 := state_to_be_masked_spec o s1 (word_msg_s0 + 16) (word_msg_s1 + 16) 263 innerSt (retPc :: cs)
    (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
    (by rw [hdm1]; exact hdata) hpc1 hh1 hf1 hcs1 (by decide)
    (by rw [hls1]; exact hls_sub 309 410 (by decide) (by decide)) hx12_1 hx13_1 (by rw [hdm1]; exact hinner)
  dsimp only at h2
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, _hxor2, hbytes2, hdm2_out, hg2⟩
  rcases (⟨runN hkdfProg o 83 s1, rfl⟩ : ∃ x, runN hkdfProg o 83 s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at hpc2 hh2 hf2 hcs2 hls2 hbytes2 hdm2_out hg2
  -- Chunk 2: 263..271 (9 insns) -> call `mask_unmasked_wdr` on `hmac_outer_pad`
  have h3 :
      let s3 := runN hkdfProg o 9 s2
      s3.pc = pc_mask_unmasked_wdr ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = 272 :: retPc :: cs ∧ s3.loopStack = s.loopStack ∧
      s3.dmem = s2.dmem ∧
      s3.gprs 2 = BitVec.ofNat 32 (4 * word_hmac_outer_pad) ∧
      s3.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 24)) ∧
      s3.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 24)) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s3.gprs r = s.gprs r) := by
    dsimp only
    have hls2' : LoopEndOutside s2.loopStack 256 648 := by rw [hls2, hls1]; exact hls
    rw [runN_succ, step_lui hh2 hf2 (by rw [hpc2]; exact hkdfProg_263)
          (by decide) (by decide) (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    dsimp only [advanceMai]; rw [hpc2]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_264)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_265)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_266)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_267)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_268)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_269)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_270)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_271)]
    · rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcs2], by rw [hls2, hls1], rfl,
              by simp [setX]; decide, by simp [setX]; decide, by simp [setX]; decide, ?_⟩
      intro r hr
      have hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 6 ∧ r ≠ 10 ∧ r ≠ 11 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp [setX, hne.1, hne.2.2.2.1, hne.2.2.2.2]
      rw [hg2 r hne.1 hne.2.1 hne.2.2.1, hg1 r hr]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide)
  dsimp only at h3
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hx2_3, hx10_3, hx11_3, hg3⟩
  rcases (⟨runN hkdfProg o 9 s2, rfl⟩ : ∃ x, runN hkdfProg o 9 s2 = x) with ⟨s3, hs3⟩
  rw [hs3] at hpc3 hh3 hf3 hcs3 hls3 hdm3 hx2_3 hx10_3 hx11_3 hg3
  -- Call `mask_unmasked_wdr` (14 insns)
  have h4 := mask_unmasked_wdr_spec o s3 word_hmac_outer_pad (word_msg_s0 + 24) (word_msg_s1 + 24) 272 (retPc :: cs)
    (by decide) (by decide) (by decide) (Or.inl (by decide))
    hpc3 hh3 hf3 hcs3 (by decide) (by rw [hls3]; exact hls_sub 295 308 (by decide) (by decide)) hx2_3 hx10_3 hx11_3
  dsimp only at h4
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, hxor4, hdm4_out, _hx2_4, _hx10_4, _hx11_4, hg4⟩
  rcases (⟨runN hkdfProg o 14 s3, rfl⟩ : ∃ x, runN hkdfProg o 14 s3 = x) with ⟨s4, hs4⟩
  rw [hs4] at hpc4 hh4 hf4 hcs4 hls4 hxor4 hdm4_out hg4
  -- Step 272: jal sha256_init_state_masked (1 insn) + `sha256_init_state_masked` (21 insns)
  have h5 :
      let s5 := runN hkdfProg o 1 s4
      s5.pc = pc_sha256_init_state_masked ∧ s5.halted = false ∧ s5.faulted = false ∧
      s5.callStack = 273 :: retPc :: cs ∧ s5.loopStack = s.loopStack ∧
      s5.dmem = s4.dmem ∧
      s5.gprs = s4.gprs := by
    dsimp only
    have hls4' : LoopEndOutside s4.loopStack 256 648 := by rw [hls4, hls3]; exact hls
    rw [runN_succ, step_jal_call hh4 hf4 (by rw [hpc4]; exact hkdfProg_272) (by rw [hpc4]; decide)
          (loopEndNe_of_outside hls4' (by rw [hpc4]; decide) (by rw [hpc4]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, by rw [hpc4, hcs4], by rw [hls4, hls3], rfl, rfl⟩
  dsimp only at h5
  rcases h5 with ⟨hpc5, hh5, hf5, hcs5, hls5, hdm5, hg5⟩
  rcases (⟨runN hkdfProg o 1 s4, rfl⟩ : ∃ x, runN hkdfProg o 1 s4 = x) with ⟨s5, hs5⟩
  rw [hs5] at hpc5 hh5 hf5 hcs5 hls5 hdm5 hg5
  have hdata5 : DataIntact s5.dmem := by
    intro i hi
    rw [hdm5, hdm4_out i (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)),
        hdm3, hdm2_out i (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm1]
    exact hdata i hi
  have h6 := sha256_init_state_masked_spec o s5 273 (retPc :: cs) hdata5
    hpc5 hh5 hf5 hcs5 (by decide) (by rw [hls5]; exact hls_sub 295 339 (by decide) (by decide))
  dsimp only at h6
  rcases h6 with ⟨hpc6, hh6, hf6, hcs6, hls6, hdata6, hinit6, hdm6_out, hg6⟩
  rcases (⟨runN hkdfProg o 21 s5, rfl⟩ : ∃ x, runN hkdfProg o 21 s5 = x) with ⟨s6, hs6⟩
  rw [hs6] at hpc6 hh6 hf6 hcs6 hls6 hdata6 hinit6 hdm6_out hg6
  -- Chunk 3: 273..278 (6 insns) -> jump to `sha256_masked` with `x30 = 2`
  have h7 :
      let s7 := runN hkdfProg o 6 s6
      s7.pc = pc_sha256_masked ∧ s7.halted = false ∧ s7.faulted = false ∧
      s7.callStack = retPc :: cs ∧ s7.loopStack = s.loopStack ∧
      s7.dmem = s6.dmem ∧
      s7.gprs 10 = BitVec.ofNat 32 (4 * word_msg_s0) ∧
      s7.gprs 11 = BitVec.ofNat 32 (4 * word_msg_s1) ∧
      s7.gprs 30 = BitVec.ofNat 32 2 ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s7.gprs r = s.gprs r) := by
    dsimp only
    have hls6' : LoopEndOutside s6.loopStack 256 648 := by rw [hls6, hls5]; exact hls
    rw [runN_succ, step_lui hh6 hf6 (by rw [hpc6]; exact hkdfProg_273)
          (by decide) (by decide) (loopEndNe_of_outside hls6' (by rw [hpc6]; decide) (by rw [hpc6]; decide))]
    dsimp only [advanceMai]; rw [hpc6]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_274)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls6' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_275)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls6' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_276)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls6' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_277)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls6' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_jump (hp := hkdfProg_278)]
    · rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, hcs6, by rw [hls6, hls5], rfl,
              by simp [setX]; decide, by simp [setX]; decide, by simp [setX], ?_⟩
      intro r hr
      have hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 30 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp [setX, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
      rw [hg6 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1, hg5,
          hg4 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1, hg3 r hr]
    · rfl
    · rfl
    · dsimp only; exact loopEndNe_of_outside hls6' (by decide) (by decide)
  dsimp only at h7
  rcases h7 with ⟨hpc7, hh7, hf7, hcs7, hls7, hdm7, hx10_7, hx11_7, hx30_7, hg7⟩
  rcases (⟨runN hkdfProg o 6 s6, rfl⟩ : ∃ x, runN hkdfProg o 6 s6 = x) with ⟨s7, hs7⟩
  rw [hs7] at hpc7 hh7 hf7 hcs7 hls7 hdm7 hx10_7 hx11_7 hx30_7 hg7
  -- Tail-call `sha256_masked` (`numBlocks = 2`)
  have hSha := sha256_masked_spec o s7 word_msg_s0 word_msg_s1 2 initShaState retPc cs
    (by decide) (by decide) (by decide) (by decide) (by rw [hdm7]; exact hdata6)
    hpc7 hh7 hf7 hcs7 hret (by rw [hls7]; exact hls_sub 340 648 (by decide) (by decide))
    (by rw [hdm7]; exact hinit6) hx10_7 hx11_7 hx30_7
  dsimp only at hSha
  rcases hSha with ⟨hpcS, hhS, hfS, hcsS, hlsS, _hcntS, hdataS, hstS, hdmS_out, hgS⟩
  refine ⟨7 + 83 + 9 + 14 + 1 + 21 + 6 + (45 + 2 * 18417), ?_⟩
  dsimp only
  rw [runN_add (a := 7 + 83 + 9 + 14 + 1 + 21 + 6), runN_add (a := 7 + 83 + 9 + 14 + 1 + 21),
      runN_add (a := 7 + 83 + 9 + 14 + 1), runN_add (a := 7 + 83 + 9 + 14),
      runN_add (a := 7 + 83 + 9), runN_add (a := 7 + 83), runN_add (a := 7),
      hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  refine ⟨hpcS, hhS, hfS, hcsS, by rw [hlsS, hls7], hdataS, ?_, ?_,
          fun r hr => by rw [hgS r hr, hg7 r hr]⟩
  · rw [hstS]
    apply congrArg packShaState
    apply sha256DmemBlocks_eq_sha256Blocks
    intro i hi
    have hdig_len : (shaStateToBeBytes innerSt).length = 32 := by
      simp [shaStateToBeBytes, word32ToBeBytes]
    have hpad_i := sha256Pad_key64_getD keyBlock (shaStateToBeBytes innerSt) hkb_len (by omega) i
      (by simpa [hdig_len] using hi)
    dsimp only at hpad_i
    rw [hdig_len] at hpad_i
    simp only [show (32 < 56) from by decide, ite_true] at hpad_i
    rw [hpad_i]
    by_cases h1 : i < 64
    · simp only [h1, ite_true]
      rw [← hkb i h1, dmemUnmaskedByte_word, dmemUnmaskedByte_word,
          hdm7, hdm6_out _ (Or.inl (by unfold word_msg_s0; omega)), hdm6_out _ (Or.inl (by unfold word_msg_s1; omega)),
          hdm5,
          hdm4_out _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
          hdm4_out _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)),
          hdm3,
          hdm2_out _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
          hdm2_out _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)),
          hdm1]
    · by_cases h2 : i < 96
      · simp only [h1, show i < 64 + 32 by omega, ite_false, ite_true]
        rw [← hbytes2, dmemUnmaskedBytes_getD _ _ _ _ _ (by omega),
            dmemUnmaskedByte_word, dmemUnmaskedByte_word,
            hdm7, hdm6_out _ (Or.inl (by unfold word_msg_s0; omega)), hdm6_out _ (Or.inl (by unfold word_msg_s1; omega)),
            hdm5,
            hdm4_out _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
            hdm4_out _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)),
            hdm3]
        have hd0 : word_msg_s0 + i / 4 = word_msg_s0 + 16 + (i - 64) / 4 := by omega
        have hd1 : word_msg_s1 + i / 4 = word_msg_s1 + 16 + (i - 64) / 4 := by omega
        have hm : i % 4 = (i - 64) % 4 := by omega
        rw [hd0, hd1, hm]
      · -- Bytes `96..127`: `hmac_outer_pad` WDR!
        have hlt2 : ¬(i < 64 + 32) := by omega
        simp only [h1, hlt2, ite_false]
        have hi96 : i - 96 < 32 := by omega
        have hpad_wdr :
            dmemReadWdr s7.dmem (word_msg_s0 + 24) ^^^ dmemReadWdr s7.dmem (word_msg_s1 + 24) =
            packLanes32 0x00000080#32 0x00000000#32 0x00000000#32 0x00000000#32
                        0x00000000#32 0x00000000#32 0x00000000#32 0x00030000#32 := by
          have hr0 : dmemReadWdr s7.dmem (word_msg_s0 + 24) = dmemReadWdr s4.dmem (word_msg_s0 + 24) :=
            dmemReadWdr_congr _ (fun j hj => by rw [hdm7, hdm6_out _ (Or.inl (by unfold word_msg_s0; omega)), hdm5])
          have hr1 : dmemReadWdr s7.dmem (word_msg_s1 + 24) = dmemReadWdr s4.dmem (word_msg_s1 + 24) :=
            dmemReadWdr_congr _ (fun j hj => by rw [hdm7, hdm6_out _ (Or.inl (by unfold word_msg_s1; omega)), hdm5])
          rw [hr0, hr1, hxor4, hdm3]
          have hdat2 : DataIntact s2.dmem := by
            intro idx hidx
            rw [hdm2_out idx (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm1]
            exact hdata idx hidx
          exact dataIntact_hmac_outer_pad hdat2
        have hbyte_eq : dmemUnmaskedByte s7.dmem word_msg_s0 word_msg_s1 i =
            dmemUnmaskedByte s7.dmem (word_msg_s0 + 24) (word_msg_s1 + 24) (i - 96) := by
          rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word]
          have ha : word_msg_s0 + i / 4 = word_msg_s0 + 24 + (i - 96) / 4 := by omega
          have hb : word_msg_s1 + i / 4 = word_msg_s1 + 24 + (i - 96) / 4 := by omega
          have hc : i % 4 = (i - 96) % 4 := by omega
          rw [ha, hb, hc]
        rw [hbyte_eq, dmemUnmaskedByte_of_wdr _ _ _ (i - 96) hi96, hpad_wdr, hmac_outer_pad_bytes (i - 96) hi96]
        have he1 : (i - 96 = 0) ↔ (i = 64 + 32) := by omega
        have he2 : (i - 96 < 28) ↔ (i < 2 * 64 - 4) := by omega
        have he3 : i - 96 - 28 = i - (2 * 64 - 4) := by omega
        simp only [he1, he2, he3]
  · intro w hw
    rw [hdmS_out w (by omega), hdm7, hdm6_out w (by omega), hdm5,
        hdm4_out w (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega), hdm3,
        hdm2_out w (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega), hdm1]

end OtbnHkdf.HmacProof
