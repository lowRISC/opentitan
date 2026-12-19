-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  Machine-checked Hoare specifications of:
    1. `write_info_and_counter_384` (pc 162..201) for ALL `0 ≤ infoLen ≤ 86` and `1 ≤ counter ≤ 6`
    2. `hmac_sha384_inner` (pc 202..310 + sha384_masked) for ALL `0 ≤ msgLen ≤ 149` (both 2-block and 3-block padding)
    3. `hmac_sha384_outer` (pc 311..340 + sha384_masked)
-/
import OtbnHkdf.Spec
import OtbnHkdf.OtbnISA
import OtbnHkdf.Lemmas
import OtbnHkdf.SymExec
import OtbnHkdf.SymExecExtra
import OtbnHkdf.HkdfSubroutines
import OtbnHkdf.HmacProof
import OtbnHkdf384.Spec
import OtbnHkdf384.Program
import OtbnHkdf384.Lemmas
import OtbnHkdf384.Sha384Subroutines
import OtbnHkdf384.Sha384BlockProof
import OtbnHkdf384.HkdfSubroutines

namespace OtbnHkdf384.HmacProof
open OtbnHkdf.ISA
open OtbnHkdf.Spec hiding Word32
open OtbnHkdf.Lemmas
open OtbnHkdf.SymExec
open OtbnHkdf.SymExec.StepRules
open OtbnHkdf.HkdfSubroutines hiding runN_zero
open OtbnHkdf.HmacProof
open OtbnHkdf384.Spec
open OtbnHkdf384.Program
open OtbnHkdf384.Lemmas
open OtbnHkdf384.Sha384Subroutines
open OtbnHkdf384.Sha384BlockProof
open OtbnHkdf384.HkdfSubroutines

-- Local stepping helper
local macro "sstep384" rule:ident hp:ident hls:ident : tactic =>
  `(tactic| (
    rw [runN_succ, $rule (hp := $hp)]
    rotate_left
    · rfl
    · rfl
    · dsimp only; exact loopEndNe_of_outside $hls (by decide) (by decide)
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]
    try simp only [Nat.reduceAdd, BitVec.shiftLeft_zero]
  ))

-- ============================================================================
-- 0. SHA-384 bitlen & `sha384Pad` characterization (keyBlock = 128B, msg ≤ 149B)
-- ============================================================================

private theorem xor_comm_assoc32 (a b c : Word32) : (a ^^^ c) ^^^ b = (a ^^^ b) ^^^ c := by bv_decide

theorem hmac384_bitlen_word_bytes (msgLen : Nat) (hml : msgLen ≤ 149) (j : Nat) (hj : j < 4) :
    let x7 : Word32 := (BitVec.ofNat 32 msgLen + 0x80#32) <<< 3
    let x8 : Word32 := (x7 <<< 24) ||| (((x7 >>> 8) &&& 0xff#32) <<< 16)
    let bitLen : BitVec 128 := BitVec.ofNat 128 ((128 + msgLen) * 8)
    ((x8 >>> (j * 8)).truncate 8) =
      match j with
      | 0 => (bitLen >>> 24).truncate 8
      | 1 => (bitLen >>> 16).truncate 8
      | 2 => (bitLen >>> 8).truncate 8
      | _ => bitLen.truncate 8 := by
  have hx7 : (BitVec.ofNat 32 msgLen + 0x80#32) <<< 3 = BitVec.ofNat 32 ((128 + msgLen) * 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  dsimp only
  rw [hx7]
  have hsmall : (128 + msgLen) * 8 < 2 ^ 16 := by omega
  have heq32 : BitVec.ofNat 32 ((128 + msgLen) * 8) = (BitVec.ofNat 16 ((128 + msgLen) * 8)).zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  have heq128 : BitVec.ofNat 128 ((128 + msgLen) * 8) = (BitVec.ofNat 16 ((128 + msgLen) * 8)).zeroExtend 128 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  rw [heq32, heq128]
  generalize BitVec.ofNat 16 ((128 + msgLen) * 8) = b16
  match j with
  | 0 => bv_decide
  | 1 => bv_decide
  | 2 => bv_decide
  | 3 => bv_decide
  | n + 4 => omega

theorem hmac384_bitlen_hi_zero (msgLen : Nat) (hml : msgLen ≤ 149) (j : Nat) (hj : j < 12) :
    let bitLen : BitVec 128 := BitVec.ofNat 128 ((128 + msgLen) * 8)
    ((bitLen >>> ((15 - j) * 8)).truncate 8) = 0#8 := by
  have hsmall : (128 + msgLen) * 8 < 2 ^ 16 := by omega
  have heq128 : BitVec.ofNat 128 ((128 + msgLen) * 8) = (BitVec.ofNat 16 ((128 + msgLen) * 8)).zeroExtend 128 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  dsimp only; rw [heq128]
  generalize BitVec.ofNat 16 ((128 + msgLen) * 8) = b16
  match j with
  | 0 => bv_decide | 1 => bv_decide | 2 => bv_decide | 3 => bv_decide
  | 4 => bv_decide | 5 => bv_decide | 6 => bv_decide | 7 => bv_decide
  | 8 => bv_decide | 9 => bv_decide | 10 => bv_decide | 11 => bv_decide
  | _ + 12 => omega

/-- Exact byte-wise characterization of `sha384Pad (keyBlock ++ msg)` for `|keyBlock| = 128`, `|msg| ≤ 149`. -/
theorem sha384Pad_key128_len (keyBlock msg : List Byte)
    (hk : keyBlock.length = 128) (hm : msg.length ≤ 149) :
    (sha384Pad (keyBlock ++ msg)).length = (if msg.length < 112 then 2 else 3) * 128 := by
  unfold sha384Pad
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
             List.length_map, List.length_range, hk]
  by_cases h : msg.length < 112 <;> simp [h] <;> split <;> omega

theorem sha384Pad_key128_getD (keyBlock msg : List Byte)
    (hk : keyBlock.length = 128) (hm : msg.length ≤ 149)
    (i : Nat) (hi : i < (if msg.length < 112 then 2 else 3) * 128) :
    let totalBytes := (if msg.length < 112 then 2 else 3) * 128
    let bitLen : BitVec 128 := BitVec.ofNat 128 ((128 + msg.length) * 8)
    (sha384Pad (keyBlock ++ msg)).getD i 0#8 =
      if i < 128 then keyBlock.getD i 0#8
      else if i < 128 + msg.length then msg.getD (i - 128) 0#8
      else if i = 128 + msg.length then 0x80#8
      else if i < totalBytes - 4 then 0#8
      else
        match i - (totalBytes - 4) with
        | 0 => (bitLen >>> 24).truncate 8
        | 1 => (bitLen >>> 16).truncate 8
        | 2 => (bitLen >>> 8).truncate 8
        | _ => bitLen.truncate 8 := by
  unfold sha384Pad
  dsimp only
  have hlen_km : (keyBlock ++ msg).length = 128 + msg.length := by simp [hk]
  rw [hlen_km]
  let rem := (128 + msg.length + 1) % 128
  let zc := if rem ≤ 112 then 112 - rem else 128 + 112 - rem
  have hzc_eq : 128 + msg.length + 1 + zc = (if msg.length < 112 then 2 else 3) * 128 - 16 := by
    dsimp only [zc, rem]; split <;> split <;> omega
  have hget_app : ∀ (a b : List Byte) (idx : Nat),
      (a ++ b).getD idx 0#8 = if idx < a.length then a.getD idx 0#8 else b.getD (idx - a.length) 0#8 := by
    intro a b idx
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
    split <;> rfl
  rw [hget_app, hget_app, hget_app, hget_app]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, hk]
  have hzc_def : (if (128 + msg.length + 1) % 128 ≤ 112 then 112 - (128 + msg.length + 1) % 128 else 128 + 112 - (128 + msg.length + 1) % 128) = zc := rfl
  rw [hzc_def]
  by_cases h1 : i < 128
  · have h1a : i < 128 + msg.length := by omega
    have h1b : i < 128 + msg.length + 1 := by omega
    have h1c : i < 128 + msg.length + 1 + zc := by omega
    simp [h1, h1a, h1b, h1c]
  · by_cases h2 : i < 128 + msg.length
    · have h2b : i < 128 + msg.length + 1 := by omega
      have h2c : i < 128 + msg.length + 1 + zc := by omega
      simp [h1, h2, h2b, h2c]
    · by_cases h3 : i = 128 + msg.length
      · have h3b : i < 128 + msg.length + 1 := by omega
        have h3c : 128 + msg.length < 128 + msg.length + 1 + zc := by omega
        simp [h3, h3c]; omega
      · have h3b : ¬(i < 128 + msg.length + 1) := by omega
        by_cases h4 : i < 128 + msg.length + 1 + zc
        · have h4' : i < (if msg.length < 112 then 2 else 3) * 128 - 4 := by omega
          have hrep : (List.replicate zc (0#8 : Byte))[i - (128 + msg.length + 1)]?.getD 0#8 = 0#8 := by
            rw [List.getElem?_eq_getElem (by simp; omega)]; simp
          simp [h1, h2, h3, h3b, h4, h4', hrep]
        · have hidx16 : i - (128 + msg.length + 1 + zc) < 16 := by omega
          simp only [h1, h2, h3, h3b, h4, ite_false]
          have hsub : i - (128 + msg.length + 1 + zc) = i - ((if msg.length < 112 then 2 else 3) * 128 - 16) := by
            rw [hzc_eq]
          rw [hsub]
          have hget_len : ∀ k, k < 16 →
              ((List.range 16).map fun j => ((BitVec.ofNat 128 ((128 + msg.length) * 8)) >>> ((15 - j) * 8)).truncate 8).getD k 0#8 =
              ((BitVec.ofNat 128 ((128 + msg.length) * 8)) >>> ((15 - k) * 8)).truncate 8 := by
            intro k hk16
            simp [List.getD_eq_getElem?_getD, hk16]
          by_cases h5 : i < (if msg.length < 112 then 2 else 3) * 128 - 4
          · simp only [h5, ite_true]
            let k := i - ((if msg.length < 112 then 2 else 3) * 128 - 16)
            have hk_eq : i - ((if msg.length < 112 then 2 else 3) * 128 - 16) = k := rfl
            rw [hk_eq, hget_len k (by omega)]
            exact hmac384_bitlen_hi_zero msg.length hm k (by omega)
          · simp only [h5, ite_false]
            let k := i - ((if msg.length < 112 then 2 else 3) * 128 - 4)
            have hk_eq : i - ((if msg.length < 112 then 2 else 3) * 128 - 4) = k := rfl
            have hk4 : k < 4 := by omega
            have hk16 : i - ((if msg.length < 112 then 2 else 3) * 128 - 16) = 12 + k := by omega
            rw [hk16, hk_eq, hget_len (12 + k) (by omega)]
            match k with
            | 0 => rfl
            | 1 => rfl
            | 2 => rfl
            | 3 => rfl
            | _ + 4 => omega

-- ============================================================================
-- 1. `write_info_and_counter` (pc 162..201)
-- ============================================================================

private theorem write_info384_next (o : Oracles) (s : State)
    (dstW infoW remLoops : Nat) (remBytes : Int)
    (hrem : 1 ≤ remLoops) (hrem_hi : remLoops ≤ 22)
    (hpc : s.pc = 196) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 162 201)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * dstW))
    (hx18 : s.gprs 18 = BitVec.ofNat 32 (4 * infoW))
    (hx15 : s.gprs 15 = BitVec.ofInt 32 remBytes)
    (hx21 : s.gprs 21 = BitVec.ofNat 32 remLoops) :
    let s' := runN hkdf384Prog o 5 s
    s'.pc = (if remLoops > 1 then 169 else 201) ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧ s'.dmem = s.dmem ∧
    s'.gprs 2 = BitVec.ofNat 32 (4 * (dstW + 1)) ∧
    s'.gprs 18 = BitVec.ofNat 32 (4 * (infoW + 1)) ∧
    s'.gprs 15 = BitVec.ofInt 32 (remBytes - 4) ∧
    s'.gprs 21 = BitVec.ofNat 32 (remLoops - 1) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 15 → r ≠ 18 → r ≠ 21 → s'.gprs r = s.gprs r) := by
  dsimp only
  rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdf384Prog_196)
        (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_197)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_198)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_199)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bne_zero (hp := hkdf384Prog_200)]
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

private theorem write_info384_partial_step1 (o : Oracles) (s : State) (infoW rem ctr : Nat)
    (hinfoW : infoW < 1024) (hrem : rem = 1 ∨ rem = 2 ∨ rem = 3)
    (hpc : s.pc = 177) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 162 201)
    (hx15 : s.gprs 15 = BitVec.ofNat 32 rem)
    (hx18 : s.gprs 18 = BitVec.ofNat 32 (4 * infoW))
    (hx24 : s.gprs 24 = BitVec.ofNat 32 ctr) :
    let s1 := runN hkdf384Prog o 6 s
    s1.pc = (if rem = 1 then 193 else 185) ∧ s1.halted = false ∧ s1.faulted = false ∧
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
  rw [runN_succ, step_bne_zero hh hf (by rw [hpc]; exact hkdf384Prog_177)
        (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  rw [hx15, hne0]; dsimp only [advanceMai]; simp only [ite_true]
  rw [runN_succ, step_lw (hp := hkdf384Prog_180)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_181)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_182)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_slli (hp := hkdf384Prog_183)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_beq_zero (hp := hkdf384Prog_184)]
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

private theorem write_info384_partial_step2 (o : Oracles) (s : State) (rem ctr : Nat)
    (hrem : rem = 2 ∨ rem = 3)
    (hpc : s.pc = 185) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 162 201)
    (hx15 : s.gprs 15 = BitVec.ofNat 32 rem)
    (hx24 : s.gprs 24 = BitVec.ofNat 32 ctr) :
    let s1 := runN hkdf384Prog o 5 s
    s1.pc = (if rem = 2 then 193 else 190) ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
    s1.gprs 7 = 0x0000ffff#32 ∧
    s1.gprs 8 = BitVec.ofNat 32 ctr <<< 16 ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 8 → r ≠ 17 → s1.gprs r = s.gprs r) := by
  dsimp only
  rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdf384Prog_185)
        (by decide) (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_186)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_187)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_slli (hp := hkdf384Prog_188)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_beq_zero (hp := hkdf384Prog_189)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl,
          by simp [setX],
          by simp [setX, hx24],
          fun r h7 h8 h17 => by simp [setX, h7, h8, h17]⟩
  have hsub2 : (2#32 : Word32) + 0xfffffffe#32 = 0#32 := by decide
  have hsub3 : (3#32 : Word32) + 0xfffffffe#32 = 1#32 := by decide
  rcases hrem with rfl | rfl <;> simp [setX, hx15, hsub2, hsub3]

private theorem write_info384_partial_step3 (o : Oracles) (s : State) (ctr : Nat)
    (hpc : s.pc = 190) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 162 201)
    (hx24 : s.gprs 24 = BitVec.ofNat 32 ctr) :
    let s1 := runN hkdf384Prog o 3 s
    s1.pc = 193 ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
    s1.gprs 7 = 0x00ffffff#32 ∧
    s1.gprs 8 = BitVec.ofNat 32 ctr <<< 24 ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 8 → s1.gprs r = s.gprs r) := by
  dsimp only
  rw [runN_succ, step_lui hh hf (by rw [hpc]; exact hkdf384Prog_190)
        (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_191)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_slli (hp := hkdf384Prog_192)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [setX], by simp [setX, hx24], fun r h7 h8 => by simp [setX, h7, h8]⟩

private theorem write_info384_partial_finish (o : Oracles) (s : State) (dstW : Nat) (v5 v7 v8 : Word32)
    (hdstW : dstW < 1024)
    (hpc : s.pc = 193) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 162 201)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * dstW))
    (hx5 : s.gprs 5 = v5) (hx7 : s.gprs 7 = v7) (hx8 : s.gprs 8 = v8) :
    let s1 := runN hkdf384Prog o 3 s
    s1.pc = 196 ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧
    s1.dmem = dmemWriteWord s.dmem dstW ((v5 &&& v7) ||| v8) ∧
    (∀ r : RegIdx, r ≠ 5 → s1.gprs r = s.gprs r) := by
  dsimp only
  have ha_d : addrOffset (BitVec.ofNat 32 (4 * dstW)) 0 / 4 = dstW := addrOffset_word_zero dstW hdstW
  rw [runN_succ, step_and hh hf (by rw [hpc]; exact hkdf384Prog_193)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_or (hp := hkdf384Prog_194)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_sw (hp := hkdf384Prog_195)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [setX, hx2, hx5, hx7, hx8, ha_d], fun r h5 => by simp [setX, h5]⟩

/-- One iteration of `.L_info_word_loop` (pc 169 -> 196), handling all 6 cases of `rem = infoLen - 4*k`. -/
private theorem write_info384_word_body (o : Oracles) (s : State)
    (dstW infoW infoLen k ctr : Nat)
    (hdstW : dstW < 1024) (hinfoW : infoW < 1024)
    (hilen : infoLen ≤ 86) (hk : k < 22) (hctr : ctr < 256)
    (hpc : s.pc = 169) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 162 201)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * dstW))
    (hx18 : s.gprs 18 = BitVec.ofNat 32 (4 * infoW))
    (hx15 : s.gprs 15 = BitVec.ofInt 32 ((infoLen : Int) - 4 * (k : Int)))
    (hx24 : s.gprs 24 = BitVec.ofNat 32 ctr)
    (hzero : s.dmem dstW = 0#32) :
    ∃ n : Nat,
      let s' := runN hkdf384Prog o n s
      s'.pc = 196 ∧ s'.halted = false ∧ s'.faulted = false ∧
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
  -- First 3 instructions: 169..171
  have hpref :
      let s1 := runN hkdf384Prog o 3 s
      s1.pc = (if 4 * k + 4 ≤ infoLen then 172 else 175) ∧
      s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      (∀ r : RegIdx, r ≠ 17 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdf384Prog_169)
          (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_srli (hp := hkdf384Prog_170)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bne_zero (hp := hkdf384Prog_171)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, fun r hr => by simp [setX, hr]⟩
    simp [setX, hx15, bv32_ofInt_sub4]
    by_cases hge : 4 * k + 4 ≤ infoLen
    · rw [bv32_sign_nonneg _ (by omega) (by omega)]; simp [hge]
    · rw [bv32_sign_neg _ (by omega) (by omega)]; simp [hge]
  dsimp only at hpref
  rcases hpref with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hg1⟩
  have hls1' : LoopEndOutside (runN hkdf384Prog o 3 s).loopStack 162 201 := by rw [hls1]; exact hls
  by_cases hge4 : 4 * k + 4 ≤ infoLen
  · -- Case 1: full word copy (172..174, 3 insns)
    simp only [hge4, ite_true] at hpc1
    refine ⟨3 + 3, ?_⟩
    dsimp only; rw [runN_add]
    rw [runN_succ, step_lw hh1 hf1 (by rw [hpc1]; exact hkdf384Prog_172)
          (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
    dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_sw (hp := hkdf384Prog_173)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_jump (hp := hkdf384Prog_174)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have hx2_1 : (runN hkdf384Prog o 3 s).gprs 2 = BitVec.ofNat 32 (4 * dstW) := by rw [hg1 2 (by decide), hx2]
      have hx18_1 : (runN hkdf384Prog o 3 s).gprs 18 = BitVec.ofNat 32 (4 * infoW) := by rw [hg1 18 (by decide), hx18]
      refine ⟨rfl, rfl, rfl, hcs1, hls1, ?_, ?_, fun r h5 _ _ h17 => by simp [setX, h5, hg1 r h17]⟩
      · intro w hw; simp [setX, hx2_1, ha_d, dmemWriteWord, hw, hdm1]
      · intro j hj
        have hlt : 4 * k + j < infoLen := by omega
        simp [setX, hx2_1, hx18_1, ha_d, ha_i, dmemWriteWord, hdm1, hlt]
    · rfl
    · rfl
    · dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide)
  · -- Partial or past-end: pc = 175; run 175..176 (2 insns)
    simp only [hge4, ite_false] at hpc1
    have h120 :
        let s2 := runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)
        s2.pc = (if infoLen < 4 * k then 196 else 177) ∧
        s2.halted = false ∧ s2.faulted = false ∧
        s2.callStack = s.callStack ∧ s2.loopStack = s.loopStack ∧ s2.dmem = s.dmem ∧
        (∀ r : RegIdx, r ≠ 17 → s2.gprs r = s.gprs r) := by
      dsimp only
      rw [runN_succ, step_srli hh1 hf1 (by rw [hpc1]; exact hkdf384Prog_175)
            (by decide) (by decide) (by decide) (by decide)
            (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
      dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_bne_zero (hp := hkdf384Prog_176)]
      rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      rw [runN_zero]; dsimp only [advanceMai]
      have hx15_1 : (runN hkdf384Prog o 3 s).gprs 15 = BitVec.ofInt 32 ((infoLen : Int) - 4 * (k : Int)) := by
        rw [hg1 15 (by decide), hx15]
      refine ⟨?_, rfl, rfl, hcs1, hls1, hdm1, fun r hr => by simp [setX, hr, hg1 r hr]⟩
      simp [setX, hx15_1]
      by_cases hneg : infoLen < 4 * k
      · rw [bv32_sign_neg _ (by omega) (by omega)]; simp [hneg]
      · rw [bv32_sign_nonneg _ (by omega) (by omega)]; simp [hneg]
    dsimp only at h120
    rcases h120 with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hg2⟩
    have hls2' : LoopEndOutside (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)).loopStack 162 201 := by rw [hls2]; exact hls
    by_cases hneg : infoLen < 4 * k
    · -- Case 2: past end (`rem < 0`), already at pc 196!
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
      · -- Case 3: `rem == 0` -> 177 (not taken), 178 (sw x24), 179 (jal 196) = 3 insns
        refine ⟨3 + 2 + 3, ?_⟩
        dsimp only; rw [runN_add (a := 3 + 2), runN_add (a := 3)]
        rw [runN_succ, step_bne_zero hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_177)
              (by decide) (by decide) (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
        have hx15_0 : (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)).gprs 15 = 0#32 := by
          rw [hg2 15 (by decide), hx15, hr0]; simp
        rw [hx15_0, hpc2]; dsimp only [advanceMai]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, Nat.reduceAdd]
        rw [runN_succ, step_sw (hp := hkdf384Prog_178)]
        rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_jal_jump (hp := hkdf384Prog_179)]
        · rw [runN_zero]; dsimp only [advanceMai]
          have hx2_2 : (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)).gprs 2 = BitVec.ofNat 32 (4 * dstW) := by rw [hg2 2 (by decide), hx2]
          have hx24_2 : (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)).gprs 24 = BitVec.ofNat 32 ctr := by rw [hg2 24 (by decide), hx24]
          refine ⟨rfl, rfl, rfl, hcs2, hls2, ?_, ?_, fun r _ _ _ h17 => hg2 r h17⟩
          · intro w hw; simp [hx2_2, ha_d, dmemWriteWord, hw, hdm2]
          · intro j hj
            simp only [hx2_2, hx24_2, ha_d, dmemWriteWord, ↓reduceIte, partial_info_word_bytes_0 ctr hctr j hj]
            have hlt : ¬(4 * k + j < infoLen) := by omega
            have heq : (4 * k + j = infoLen) ↔ (j = 0) := by omega
            simp [hlt, heq]
        · rfl
        · rfl
        · dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide)
      · -- Case 4: `rem == 1` (6 + 3 = 9 insns)
        have hx15_1 : (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)).gprs 15 = BitVec.ofNat 32 1 := by
          rw [hg2 15 (by decide), hx15, hr1]
          have : ((4 * k + 1 : Nat) : Int) - 4 * (k : Int) = 1 := by omega
          rw [this]; rfl
        have hp1 := write_info384_partial_step1 o (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)) infoW 1 ctr
          hinfoW (Or.inl rfl) hpc2 hh2 hf2 hls2' hx15_1 (by rw [hg2 18 (by decide), hx18]) (by rw [hg2 24 (by decide), hx24])
        dsimp only at hp1
        rcases hp1 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hx5_3, hx7_3, hx8_3, _hx17_3, hg3⟩
        have hpf := write_info384_partial_finish o _ dstW _ _ _ hdstW (by simpa using hpc3) hh3 hf3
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
          simp only [hdm4, dmemWriteWord, ite_true, hdm2]
          rw [partial_info_word_bytes_1 _ ctr hctr j hj]
          have h1 : (4 * k + j < infoLen) ↔ (j < 1) := by omega
          have h2 : (4 * k + j = infoLen) ↔ (j = 1) := by omega
          simp [h1, h2]
      · -- Case 5: `rem == 2` (6 + 5 + 3 = 14 insns)
        have hx15_2 : (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)).gprs 15 = BitVec.ofNat 32 2 := by
          rw [hg2 15 (by decide), hx15, hr2]
          have : ((4 * k + 2 : Nat) : Int) - 4 * (k : Int) = 2 := by omega
          rw [this]; rfl
        have hp1 := write_info384_partial_step1 o (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)) infoW 2 ctr
          hinfoW (Or.inr (Or.inl rfl)) hpc2 hh2 hf2 hls2' hx15_2 (by rw [hg2 18 (by decide), hx18]) (by rw [hg2 24 (by decide), hx24])
        dsimp only at hp1
        rcases hp1 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hx5_3, _hx7_3, _hx8_3, hx17_3, hg3⟩
        have hp2 := write_info384_partial_step2 o _ 2 ctr (Or.inl rfl) (by simpa using hpc3) hh3 hf3
          (by rw [hls3]; exact hls2') (by rw [hg3 15 (by decide) (by decide) (by decide) (by decide), hx15_2])
          (by rw [hg3 24 (by decide) (by decide) (by decide) (by decide), hg2 24 (by decide), hx24])
        dsimp only at hp2
        rcases hp2 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, hx7_4, hx8_4, hg4⟩
        have hpf := write_info384_partial_finish o _ dstW _ _ _ hdstW (by simpa using hpc4) hh4 hf4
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
          simp only [hdm5, dmemWriteWord, ite_true, hdm2]
          rw [partial_info_word_bytes_2 _ ctr hctr j hj]
          have h1 : (4 * k + j < infoLen) ↔ (j < 2) := by omega
          have h2 : (4 * k + j = infoLen) ↔ (j = 2) := by omega
          simp [h1, h2]
      · -- Case 6: `rem == 3` (6 + 5 + 3 + 3 = 17 insns)
        have hx15_3 : (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)).gprs 15 = BitVec.ofNat 32 3 := by
          rw [hg2 15 (by decide), hx15, hr3]
          have : ((4 * k + 3 : Nat) : Int) - 4 * (k : Int) = 3 := by omega
          rw [this]; rfl
        have hp1 := write_info384_partial_step1 o (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)) infoW 3 ctr
          hinfoW (Or.inr (Or.inr rfl)) hpc2 hh2 hf2 hls2' hx15_3 (by rw [hg2 18 (by decide), hx18]) (by rw [hg2 24 (by decide), hx24])
        dsimp only at hp1
        rcases hp1 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hx5_3, _hx7_3, _hx8_3, hx17_3, hg3⟩
        have hp2 := write_info384_partial_step2 o _ 3 ctr (Or.inr rfl) (by simpa using hpc3) hh3 hf3
          (by rw [hls3]; exact hls2') (by rw [hg3 15 (by decide) (by decide) (by decide) (by decide), hx15_3])
          (by rw [hg3 24 (by decide) (by decide) (by decide) (by decide), hg2 24 (by decide), hx24])
        dsimp only at hp2
        rcases hp2 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, _hx7_4, _hx8_4, hg4⟩
        have hp3 := write_info384_partial_step3 o _ ctr (by simpa using hpc4) hh4 hf4
          (by rw [hls4, hls3]; exact hls2')
          (by rw [hg4 24 (by decide) (by decide) (by decide), hg3 24 (by decide) (by decide) (by decide) (by decide), hg2 24 (by decide), hx24])
        dsimp only at hp3
        rcases hp3 with ⟨hpc5, hh5, hf5, hcs5, hls5, hdm5, hx7_5, hx8_5, hg5⟩
        have hpf := write_info384_partial_finish o _ dstW _ _ _ hdstW hpc5 hh5 hf5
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
          simp only [hdm6, dmemWriteWord, ite_true, hdm2]
          rw [partial_info_word_bytes_3 _ ctr hctr j hj]
          have h1 : (4 * k + j < infoLen) ↔ (j < 3) := by omega
          have h2 : (4 * k + j = infoLen) ↔ (j = 3) := by omega
          simp [h1, h2]

private theorem write_info384_loop (o : Oracles) (dstBase infoLen ctr : Nat)
    (hdst : dstBase + 22 < 1024) (hdisj : dstBase + 22 ≤ word_info ∨ word_info + 22 ≤ dstBase)
    (hilen : infoLen ≤ 86) (hctr : ctr < 256) :
    ∀ (rem : Nat), 1 ≤ rem → rem ≤ 22 →
    ∀ (s : State),
    let k := 22 - rem
    s.pc = 169 → s.halted = false → s.faulted = false →
    LoopEndOutside s.loopStack 162 201 →
    s.gprs 2 = BitVec.ofNat 32 (4 * (dstBase + k)) →
    s.gprs 18 = BitVec.ofNat 32 (4 * (word_info + k)) →
    s.gprs 15 = BitVec.ofInt 32 ((infoLen : Int) - 4 * (k : Int)) →
    s.gprs 21 = BitVec.ofNat 32 rem →
    s.gprs 24 = BitVec.ofNat 32 ctr →
    (∀ t, k ≤ t → t < 22 → s.dmem (dstBase + t) = 0#32) →
    ∃ n : Nat,
      let s' := runN hkdf384Prog o n s
      s'.pc = 201 ∧ s'.halted = false ∧ s'.faulted = false ∧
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
    have hbody := write_info384_word_body o s (dstBase + k) (word_info + k) infoLen k ctr
      (by omega) (by unfold word_info; omega) hilen hk22 hctr hpc hh hf hls hx2 hx18 hx15 hx24
      (hzero k (Nat.le_refl k) hk22)
    rcases hbody with ⟨n1, hpc1, hh1, hf1, hcs1, hls1, hdm1_out, hdm1_in, hg1⟩
    have hnext := write_info384_next o (runN hkdf384Prog o n1 s) (dstBase + k) (word_info + k) (m + 1)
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
      have hrec := ih (by omega) (by omega) (runN hkdf384Prog o 5 (runN hkdf384Prog o n1 s))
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

theorem write_info_and_counter_384_spec (o : Oracles) (s : State)
    (dstBase infoLen ctr retPc : Nat) (cs : List Nat)
    (hdst : dstBase + 22 < 1024)
    (hdisj : dstBase + 22 ≤ word_info ∨ word_info + 22 ≤ dstBase)
    (hilen : infoLen ≤ 86) (hctr : ctr < 256)
    (hpc : s.pc = pc_write_info_and_counter_384)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 162 201)
    (hinfo_len : s.dmem word_info_len = BitVec.ofNat 32 infoLen)
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * dstBase))
    (hx24 : s.gprs 24 = BitVec.ofNat 32 ctr)
    (hzero : ∀ t, t < 22 → s.dmem (dstBase + t) = 0#32) :
    ∃ n : Nat,
      let s' := runN hkdf384Prog o n s
      s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
      (∀ w, (w < dstBase ∨ dstBase + 22 ≤ w) → s'.dmem w = s.dmem w) ∧
      (∀ i, i < 88 →
        dmemGetByte s'.dmem (4 * dstBase + i) =
          if i < infoLen then dmemGetByte s.dmem (4 * word_info + i)
          else if i = infoLen then BitVec.ofNat 8 ctr
          else 0#8) ∧
      (∀ r : RegIdx, r ∈ [10, 11, 12, 14, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  change s.pc = 162 at hpc
  -- Prologue 162..168 (7 insns)
  have h1 :
      let s1 := runN hkdf384Prog o 7 s
      s1.pc = 169 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.gprs 2 = BitVec.ofNat 32 (4 * (dstBase + 0)) ∧
      s1.gprs 18 = BitVec.ofNat 32 (4 * (word_info + 0)) ∧
      s1.gprs 15 = BitVec.ofInt 32 ((infoLen : Int) - 4 * (0 : Int)) ∧
      s1.gprs 21 = BitVec.ofNat 32 22 ∧
      (∀ r : RegIdx, r ∈ [10, 11, 12, 14, 24, 25, 26, 27] → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdf384Prog_162)
          (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_163)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdf384Prog_164)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_165)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_166)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_167)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_168)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    have ha_il : addrOffset (0xbc4#32) 0 / 4 = word_info_len := by decide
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
  have hloop := write_info384_loop o dstBase infoLen ctr hdst hdisj hilen hctr 22 (by omega) (by omega)
    (runN hkdf384Prog o 7 s) hpc1 hh1 hf1 (by rw [hls1]; exact hls) hx2_1 hx18_1 hx15_1 hx21_1
    (by rw [hg1 24 (by decide), hx24]) (fun t _ hhi => by rw [hdm1]; exact hzero t hhi)
  rcases hloop with ⟨nloop, hpc2, hh2, hf2, hcs2, hls2, hdm2_out, hdm2_in, hg2⟩
  refine ⟨7 + nloop + 1, ?_⟩
  dsimp only; rw [runN_add (a := 7 + nloop), runN_add (a := 7)]
  have hls2' : LoopEndOutside (runN hkdf384Prog o nloop (runN hkdf384Prog o 7 s)).loopStack 162 201 := by
    rw [hls2, hls1]; exact hls
  rw [runN_succ, step_ret hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_201) (by rw [hcs2, hcs1]) hret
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
-- 2. `hmac_sha384_inner` (pc 202..310 + sha384_masked)
-- ============================================================================

private theorem hmac384_inner_zero_loop_step (o : Oracles) (s : State) (k idx : Nat) (rest : List LoopFrame)
    (hk : 1 ≤ k) (hidx : idx < 8)
    (hpc : s.pc = 210) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 210, endPc := 212, itersLeft := k } :: rest)
    (hx3 : s.gprs 3 = 11#32)
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 32 + 8 * idx)))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 32 + 8 * idx))) :
    let s1 := runN hkdf384Prog o 3 s
    s1.pc = (if k > 1 then 210 else 213) ∧
    s1.loopStack = (if k > 1 then { startPc := 210, endPc := 212, itersLeft := k - 1 } :: rest else rest) ∧
    s1.halted = false ∧ s1.faulted = false ∧ s1.callStack = s.callStack ∧
    (∀ t, t < 8 → s1.dmem (word_msg_s0 + 32 + 8 * idx + t) = s1.dmem (word_msg_s1 + 32 + 8 * idx + t)) ∧
    (∀ w, (w < word_msg_s0 + 32 + 8 * idx ∨ word_msg_s0 + 32 + 8 * idx + 8 ≤ w) →
          (w < word_msg_s1 + 32 + 8 * idx ∨ word_msg_s1 + 32 + 8 * idx + 8 ≤ w) →
          s1.dmem w = s.dmem w) ∧
    s1.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 32 + 8 * (idx + 1))) ∧
    s1.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 32 + 8 * (idx + 1))) ∧
    (∀ r : RegIdx, r ≠ 10 → r ≠ 11 → s1.gprs r = s.gprs r) := by
  dsimp only
  have hne210 : LoopEndNe s.loopStack s.pc := by rw [hls, hpc]; simp [LoopEndNe]
  have hne211 : LoopEndNe s.loopStack 211 := by rw [hls]; simp [LoopEndNe]
  rw [runN_succ, step_bnWsrr_urnd hh hf (by rw [hpc]; exact hkdf384Prog_210) hne210]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnSid_incS1 (hp := hkdf384Prog_211)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; exact hne211
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  have ha0 : addrOffset (BitVec.ofNat 32 (4 * (word_msg_s0 + 32 + 8 * idx))) 0 / 4 = word_msg_s0 + 32 + 8 * idx :=
    addrOffset_word_zero _ (by unfold word_msg_s0; omega)
  have ha1 : addrOffset (BitVec.ofNat 32 (4 * (word_msg_s1 + 32 + 8 * idx))) 0 / 4 = word_msg_s1 + 32 + 8 * idx :=
    addrOffset_word_zero _ (by unfold word_msg_s1; omega)
  by_cases hgt : k > 1
  · rw [runN_succ, step_bnSid_incS1_loopEnd_gt1 (f := { startPc := 210, endPc := 212, itersLeft := k }) (rest := rest) (hp := hkdf384Prog_212)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; exact hls; rfl; exact hgt
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [hgt], by simp [hgt], rfl, rfl, rfl, ?_, ?_, ?_, ?_, fun r h10 h11 => by simp [setX, h10, h11]⟩
    · intro t ht
      simp [setX, setW, hx3, hx10, hx11, ha0, ha1,
            dmemWriteWdr_out_range _ (word_msg_s1 + 32 + 8 * idx) (word_msg_s0 + 32 + 8 * idx + t) _
              (Or.inl (by unfold word_msg_s0 word_msg_s1; omega))]
      rw [dmemWriteWdr_in_range _ _ _ _ (by omega) (by omega),
          dmemWriteWdr_in_range _ _ _ _ (by omega) (by omega)]
      simp
    · intro w hw0 hw1
      simp [setX, setW, hx3, hx10, hx11, ha0, ha1,
            dmemWriteWdr_out_range _ (word_msg_s1 + 32 + 8 * idx) w _ hw1,
            dmemWriteWdr_out_range _ (word_msg_s0 + 32 + 8 * idx) w _ hw0]
    · simp [setX, hx10, bv32_add_32]; congr 1
    · simp [setX, hx11, bv32_add_32]; congr 1
  · have heq : k = 1 := by omega
    rw [runN_succ, step_bnSid_incS1_loopEnd_eq1 (f := { startPc := 210, endPc := 212, itersLeft := k }) (rest := rest) (hp := hkdf384Prog_212)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; exact hls; rfl; exact heq
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [hgt], by simp [hgt], rfl, rfl, rfl, ?_, ?_, ?_, ?_, fun r h10 h11 => by simp [setX, h10, h11]⟩
    · intro t ht
      simp [setX, setW, hx3, hx10, hx11, ha0, ha1,
            dmemWriteWdr_out_range _ (word_msg_s1 + 32 + 8 * idx) (word_msg_s0 + 32 + 8 * idx + t) _
              (Or.inl (by unfold word_msg_s0 word_msg_s1; omega))]
      rw [dmemWriteWdr_in_range _ _ _ _ (by omega) (by omega),
          dmemWriteWdr_in_range _ _ _ _ (by omega) (by omega)]
      simp
    · intro w hw0 hw1
      simp [setX, setW, hx3, hx10, hx11, ha0, ha1,
            dmemWriteWdr_out_range _ (word_msg_s1 + 32 + 8 * idx) w _ hw1,
            dmemWriteWdr_out_range _ (word_msg_s0 + 32 + 8 * idx) w _ hw0]
    · simp [setX, hx10, bv32_add_32]; congr 1
    · simp [setX, hx11, bv32_add_32]; congr 1

private theorem hmac384_inner_zero_loop8 (o : Oracles) (s : State) (rest : List LoopFrame)
    (hpc : s.pc = 210) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 210, endPc := 212, itersLeft := 8 } :: rest)
    (hx3 : s.gprs 3 = 11#32)
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 32 + 8 * 0)))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 32 + 8 * 0))) :
    let s' := runN hkdf384Prog o 24 s
    s'.pc = 213 ∧ s'.loopStack = rest ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    (∀ t, t < 64 → s'.dmem (word_msg_s0 + 32 + t) = s'.dmem (word_msg_s1 + 32 + t)) ∧
    (∀ w, (w < word_msg_s0 + 32 ∨ word_msg_s0 + 96 ≤ w) →
          (w < word_msg_s1 + 32 ∨ word_msg_s1 + 96 ≤ w) → s'.dmem w = s.dmem w) ∧
    (∀ r : RegIdx, r ≠ 10 → r ≠ 11 → s'.gprs r = s.gprs r) := by
  have hgen : ∀ k, k ≤ 8 →
      let sk := runN hkdf384Prog o (3 * k) s
      sk.pc = (if k < 8 then 210 else 213) ∧
      sk.loopStack = (if k < 8 then { startPc := 210, endPc := 212, itersLeft := 8 - k } :: rest else rest) ∧
      sk.halted = false ∧ sk.faulted = false ∧ sk.callStack = s.callStack ∧
      (∀ t, t < 8 * k → sk.dmem (word_msg_s0 + 32 + t) = sk.dmem (word_msg_s1 + 32 + t)) ∧
      (∀ w, (w < word_msg_s0 + 32 ∨ word_msg_s0 + 32 + 8 * k ≤ w) →
            (w < word_msg_s1 + 32 ∨ word_msg_s1 + 32 + 8 * k ≤ w) → sk.dmem w = s.dmem w) ∧
      sk.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 32 + 8 * k)) ∧
      sk.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 32 + 8 * k)) ∧
      (∀ r : RegIdx, r ≠ 10 → r ≠ 11 → sk.gprs r = s.gprs r) := by
    intro k
    induction k with
    | zero =>
      intro _; dsimp only; rw [Nat.mul_zero, runN_zero]
      exact ⟨hpc, hls, hh, hf, rfl, fun t ht => by omega, fun _ _ _ => rfl, hx10, hx11, fun _ _ _ => rfl⟩
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hk8 : k < 8 := by omega
      simp only [hk8, ite_true] at hprev
      dsimp only
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, runN_add (a := 3 * k)]
      rcases (⟨runN hkdf384Prog o (3 * k) s, rfl⟩ : ∃ x, runN hkdf384Prog o (3 * k) s = x) with ⟨sA, hsA⟩
      rw [hsA] at hprev ⊢
      rcases hprev with ⟨pcA, lsA, hhA, hfA, csA, hzA, hdA, x10A, x11A, gpA⟩
      have hstep := hmac384_inner_zero_loop_step o sA (8 - k) k rest (by omega) hk8
        pcA hhA hfA lsA (by rw [gpA 3 (by decide) (by decide), hx3]) x10A x11A
      dsimp only at hstep
      rcases (⟨runN hkdf384Prog o 3 sA, rfl⟩ : ∃ x, runN hkdf384Prog o 3 sA = x) with ⟨sB, hsB⟩
      rw [hsB] at hstep ⊢
      rcases hstep with ⟨pcB, lsB, hhB, hfB, csB, hzB, hdB, x10B, x11B, gpB⟩
      have hiff : (8 - k > 1) ↔ (k + 1 < 8) := by omega
      refine ⟨?_, ?_, hhB, hfB, csB.trans csA, ?_, ?_, x10B, x11B,
              fun r h10 h11 => by rw [gpB r h10 h11, gpA r h10 h11]⟩
      · by_cases h1 : k + 1 < 8
        · rw [pcB, show (if 8 - k > 1 then 210 else 213) = 210 by simp [hiff.mpr h1],
              show (if k + 1 < 8 then 210 else 213) = 210 by simp [h1]]
        · rw [pcB, show (if 8 - k > 1 then 210 else 213) = 213 by simp [mt hiff.mp h1],
              show (if k + 1 < 8 then 210 else 213) = 213 by simp [h1]]
      · by_cases h1 : k + 1 < 8
        · rw [lsB, show (if 8 - k > 1 then { startPc := 210, endPc := 212, itersLeft := 8 - k - 1 } :: rest else rest) =
                { startPc := 210, endPc := 212, itersLeft := 8 - k - 1 } :: rest by simp [hiff.mpr h1],
              show (if k + 1 < 8 then { startPc := 210, endPc := 212, itersLeft := 8 - (k + 1) } :: rest else rest) =
                { startPc := 210, endPc := 212, itersLeft := 8 - (k + 1) } :: rest by simp [h1],
              show 8 - k - 1 = 8 - (k + 1) by omega]
        · rw [lsB, show (if 8 - k > 1 then { startPc := 210, endPc := 212, itersLeft := 8 - k - 1 } :: rest else rest) = rest by simp [mt hiff.mp h1],
              show (if k + 1 < 8 then { startPc := 210, endPc := 212, itersLeft := 8 - (k + 1) } :: rest else rest) = rest by simp [h1]]
      · intro t ht
        by_cases hlt : t < 8 * k
        · rw [hdB _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
              hdB _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega))]
          exact hzA t hlt
        · have h := hzB (t - 8 * k) (by omega)
          have ha : word_msg_s0 + 32 + 8 * k + (t - 8 * k) = word_msg_s0 + 32 + t := by omega
          have hb : word_msg_s1 + 32 + 8 * k + (t - 8 * k) = word_msg_s1 + 32 + t := by omega
          rw [ha, hb] at h; exact h
      · intro w hw0 hw1
        rw [hdB w (by omega) (by omega), hdA w (by omega) (by omega)]
  have h8 := hgen 8 (Nat.le_refl _)
  simp only [show ¬(8 < 8) by omega, ite_false] at h8
  rcases h8 with ⟨pc8, ls8, hh8, hf8, cs8, hz8, hd8, _, _, gp8⟩
  exact ⟨pc8, ls8, hh8, hf8, cs8, hz8, hd8, gp8⟩

/-- Phase A of `hmac_sha384_inner` (pc 202..226, 46 insns): random zero-sharing of `msg[128..383]` + loop setup. -/
private theorem hmac384_inner_phaseA (o : Oracles) (s : State) (msgLen : Nat)
    (hpc : s.pc = pc_hmac_sha384_inner)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 202 850)
    (hx14 : s.gprs 14 = BitVec.ofNat 32 msgLen) :
    let s1 := runN hkdf384Prog o 46 s
    s1.pc = 227 ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧
    (∀ w, (w < word_msg_s0 + 32 ∨ word_msg_s0 + 96 ≤ w) →
          (w < word_msg_s1 + 32 ∨ word_msg_s1 + 96 ≤ w) → s1.dmem w = s.dmem w) ∧
    (∀ t, t < 64 → s1.dmem (word_msg_s0 + 32 + t) = s1.dmem (word_msg_s1 + 32 + t)) ∧
    s1.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 32)) ∧
    s1.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 32)) ∧
    s1.gprs 12 = BitVec.ofNat 32 (4 * word_hmac_msg_s0) ∧
    s1.gprs 13 = BitVec.ofNat 32 (4 * word_hmac_msg_s1) ∧
    s1.gprs 15 = BitVec.ofInt 32 ((msgLen : Int) - 4 * (0 : Int)) ∧
    s1.gprs 21 = BitVec.ofNat 32 38 ∧
    (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s1.gprs r = s.gprs r) := by
  change s.pc = 202 at hpc
  dsimp only
  rw [show (46 : Nat) = 8 + 24 + 14 from rfl, runN_add (a := 8 + 24), runN_add (a := 8)]
  -- 202..209 (8 insns)
  have hp0 :
      let s0 := runN hkdf384Prog o 8 s
      s0.pc = 210 ∧ s0.halted = false ∧ s0.faulted = false ∧
      s0.callStack = s.callStack ∧
      s0.loopStack = { startPc := 210, endPc := 212, itersLeft := 8 } :: s.loopStack ∧
      s0.dmem = s.dmem ∧ s0.gprs 3 = 11#32 ∧
      s0.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 32 + 8 * 0)) ∧
      s0.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 32 + 8 * 0)) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s0.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdf384Prog_202)
          (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_203)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_204)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_205)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_206)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_207)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_208)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_loopi (hp := hkdf384Prog_209)]
    rotate_left; rfl; rfl; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)); decide
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [setX],
            by simp [setX]; decide, by simp [setX]; decide, ?_⟩
    intro r hr
    have hne : r ≠ 3 ∧ r ≠ 10 ∧ r ≠ 11 := by refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    simp [setX, hne.1, hne.2.1, hne.2.2]
  dsimp only at hp0
  rcases (⟨runN hkdf384Prog o 8 s, rfl⟩ : ∃ x, runN hkdf384Prog o 8 s = x) with ⟨s0, hs0⟩
  rw [hs0] at hp0 ⊢
  rcases hp0 with ⟨hpc0, hh0, hf0, hcs0, hls0, hdm0, hx3_0, hx10_0, hx11_0, hg0⟩
  have hl := hmac384_inner_zero_loop8 o s0 s.loopStack hpc0 hh0 hf0 hls0 hx3_0 hx10_0 hx11_0
  dsimp only at hl
  rcases (⟨runN hkdf384Prog o 24 s0, rfl⟩ : ∃ x, runN hkdf384Prog o 24 s0 = x) with ⟨sL, hsL⟩
  rw [hsL] at hl ⊢
  rcases hl with ⟨hpcL, hlsL, hhL, hfL, hcsL, hzL, hdL, hgL⟩
  -- 213..226 (14 insns)
  have hlsL' : LoopEndOutside sL.loopStack 202 850 := hlsL ▸ hls
  rw [runN_succ, step_bnWsrr_urnd hhL hfL (by rw [hpcL]; exact hkdf384Prog_213)
        (loopEndNe_of_outside hlsL' (by rw [hpcL]; decide) (by rw [hpcL]; decide))]
  dsimp only [advanceMai]; rw [hpcL]; simp only [Nat.reduceAdd]
  sstep384 step_bnXor hkdf384Prog_214 hlsL'
  rw [runN_succ, step_lui (hp := hkdf384Prog_215)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsL' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_216)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsL' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_217)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsL' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_218)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsL' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_219)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsL' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_220)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsL' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_221)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsL' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_222)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsL' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_223)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsL' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_224)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsL' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_225)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsL' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_226)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsL' (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  have hx14_L : sL.gprs 14 = BitVec.ofNat 32 msgLen := by
    rw [hgL 14 (by decide) (by decide), hg0 14 (by decide), hx14]
  refine ⟨rfl, rfl, rfl, hcsL.trans hcs0, hlsL,
          fun w hw0 hw1 => by rw [hdL w hw0 hw1, hdm0],
          hzL,
          by simp [setX]; decide, by simp [setX]; decide,
          by simp [setX]; decide, by simp [setX]; decide,
          by simp [setX, hx14_L], by simp [setX], ?_⟩
  intro r hr
  have hne : r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 12 ∧ r ≠ 13 ∧ r ≠ 15 ∧ r ≠ 21 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
  simp [setX, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
  rw [hgL r hne.1 hne.2.1, hg0 r hr]

/-- Shared tail of `.L_hmac384_inner_apply_pad` (pc 257..274, 18 insns) -> pc 275. -/
private theorem hmac384_inner_apply_pad (o : Oracles) (s : State) (dst0 dst1 src0 src1 : Nat)
    (m p : Word32)
    (hd0 : dst0 < 1024) (hd1 : dst1 < 1024) (hs0 : src0 < 1024) (hs1 : src1 < 1024)
    (hdisj : dst0 ≠ dst1 ∧ dst0 ≠ src1)
    (hpc : s.pc = 257) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 202 850)
    (hx7 : s.gprs 7 = m) (hx8 : s.gprs 8 = p)
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * dst0))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * dst1))
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * src0))
    (hx13 : s.gprs 13 = BitVec.ofNat 32 (4 * src1))
    (hzero : s.dmem dst0 = s.dmem dst1) :
    let s' := runN hkdf384Prog o 18 s
    s'.pc = 275 ∧ s'.halted = false ∧ s'.faulted = false ∧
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
  -- Share 0: 257..266 (10 insns)
  have h1 :
      let s1 := runN hkdf384Prog o 10 s
      s1.pc = 267 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = dmemWriteWord s.dmem dst0 (((s.dmem src0 &&& m) ||| (s.dmem dst0 &&& (m ^^^ 0xffffffff#32))) ^^^ p) ∧
      s1.gprs 7 = m ∧ s1.gprs 9 = m ^^^ 0xffffffff#32 ∧
      (∀ r : RegIdx, r ∈ [10, 11, 12, 13, 14, 15, 21, 24, 25, 26, 27] → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_xori hh hf (by rw [hpc]; exact hkdf384Prog_257)
          (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdf384Prog_258)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_and (hp := hkdf384Prog_259)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdf384Prog_260)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_and (hp := hkdf384Prog_261)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_or (hp := hkdf384Prog_262)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_xor (hp := hkdf384Prog_263)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_sw (hp := hkdf384Prog_264)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_265)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_266)]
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
  have hls1' : LoopEndOutside (runN hkdf384Prog o 10 s).loopStack 202 850 := by rw [hls1]; exact hls
  -- Share 1: 267..274 (8 insns)
  rw [runN_succ, step_lw hh1 hf1 (by rw [hpc1]; exact hkdf384Prog_267)
        (by decide) (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
  dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_and (hp := hkdf384Prog_268)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lw (hp := hkdf384Prog_269)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_and (hp := hkdf384Prog_270)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_or (hp := hkdf384Prog_271)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_sw (hp := hkdf384Prog_272)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_273)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_274)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  have hx11_1 : (runN hkdf384Prog o 10 s).gprs 11 = BitVec.ofNat 32 (4 * dst1) := by rw [hg1 11 (by decide), hx11]
  have hx13_1 : (runN hkdf384Prog o 10 s).gprs 13 = BitVec.ofNat 32 (4 * src1) := by rw [hg1 13 (by decide), hx13]
  refine ⟨rfl, rfl, rfl, hcs1, hls1, ?_, ?_, ?_⟩
  · intro w hw0 hw1
    simp [setX, hx11_1, ha_d1, dmemWriteWord, hw1, hdm1, hw0]
  · simp [setX, hx7_1, hx9_1, hx11_1, hx13_1, ha_d1, ha_s1, dmemWriteWord,
          hdm1, hdisj.1, hdisj.2.symm, hdisj.1.symm, hzero]
    exact hmac_pad_mask_cancel (s.dmem src0) (s.dmem src1) (s.dmem dst1) m p
  · intro r hr
    have hne : r ≠ 6 ∧ r ≠ 19 := by refine ⟨?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    simp [setX, hne.1, hne.2, hg1 r hr]

private theorem hmac384_inner_word_next (o : Oracles) (s : State)
    (d0 d1 s0 s1 remLoops : Nat) (remBytes : Int)
    (hrem : 1 ≤ remLoops) (hrem_hi : remLoops ≤ 38)
    (hpc : s.pc = 275) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 202 850)
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * d0))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * d1))
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * s0))
    (hx13 : s.gprs 13 = BitVec.ofNat 32 (4 * s1))
    (hx15 : s.gprs 15 = BitVec.ofInt 32 remBytes)
    (hx21 : s.gprs 21 = BitVec.ofNat 32 remLoops) :
    let s' := runN hkdf384Prog o 7 s
    s'.pc = (if remLoops > 1 then 227 else 282) ∧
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
  rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdf384Prog_275)
        (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_276)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_277)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_278)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_279)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_280)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bne_zero (hp := hkdf384Prog_281)]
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

private theorem hmac384_pad_setup_step1 (o : Oracles) (s : State) (rem : Nat)
    (hrem : rem = 1 ∨ rem = 2 ∨ rem = 3)
    (hpc : s.pc = 239) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 202 850)
    (hx15 : s.gprs 15 = BitVec.ofNat 32 rem) :
    let s1 := runN hkdf384Prog o 5 s
    s1.pc = (if rem = 1 then 257 else 249) ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
    s1.gprs 7 = 0x000000ff#32 ∧ s1.gprs 8 = 0x00008000#32 ∧
    s1.gprs 17 = BitVec.ofNat 32 (rem - 1) ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 8 → r ≠ 17 → s1.gprs r = s.gprs r) := by
  dsimp only
  have hne0 : (BitVec.ofNat 32 rem != 0#32) = true := by rcases hrem with rfl | rfl | rfl <;> decide
  have hsub1 : BitVec.ofNat 32 rem + 0xffffffff#32 = BitVec.ofNat 32 (rem - 1) := by rcases hrem with rfl | rfl | rfl <;> decide
  rw [runN_succ, step_bne_zero hh hf (by rw [hpc]; exact hkdf384Prog_239)
        (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  rw [hx15, hne0]; dsimp only [advanceMai]; simp only [ite_true]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_245)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_246)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_247)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_beq_zero (hp := hkdf384Prog_248)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl,
          by simp [setX], by simp [setX], by simp [setX, hx15, hsub1],
          fun r h7 h8 h17 => by simp [setX, h7, h8, h17]⟩
  rcases hrem with rfl | rfl | rfl <;> simp [setX, hx15, hsub1]

private theorem hmac384_pad_setup_step2 (o : Oracles) (s : State) (rem : Nat)
    (hrem : rem = 2 ∨ rem = 3)
    (hpc : s.pc = 249) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 202 850)
    (hx15 : s.gprs 15 = BitVec.ofNat 32 rem) :
    let s1 := runN hkdf384Prog o 5 s
    s1.pc = (if rem = 2 then 257 else 254) ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
    s1.gprs 7 = 0x0000ffff#32 ∧ s1.gprs 8 = 0x00800000#32 ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 8 → r ≠ 17 → s1.gprs r = s.gprs r) := by
  dsimp only
  have hsub2 : (2#32 : Word32) + 0xfffffffe#32 = 0#32 := by decide
  have hsub3 : (3#32 : Word32) + 0xfffffffe#32 = 1#32 := by decide
  rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdf384Prog_249)
        (by decide) (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_250)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_251)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_252)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_beq_zero (hp := hkdf384Prog_253)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl,
          by simp [setX], by simp [setX],
          fun r h7 h8 h17 => by simp [setX, h7, h8, h17]⟩
  rcases hrem with rfl | rfl <;> simp [setX, hx15, hsub2, hsub3]

private theorem hmac384_pad_setup_step3 (o : Oracles) (s : State)
    (hpc : s.pc = 254) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 202 850) :
    let s1 := runN hkdf384Prog o 3 s
    s1.pc = 257 ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
    s1.gprs 7 = 0x00ffffff#32 ∧ s1.gprs 8 = 0x80000000#32 ∧
    (∀ r : RegIdx, r ≠ 7 → r ≠ 8 → s1.gprs r = s.gprs r) := by
  dsimp only
  rw [runN_succ, step_lui hh hf (by rw [hpc]; exact hkdf384Prog_254)
        (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_255)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_256)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [setX], by simp [setX], fun r h7 h8 => by simp [setX, h7, h8]⟩

private theorem hmac384_inner_word_body (o : Oracles) (s : State) (msgLen k : Nat)
    (hml : msgLen ≤ 149) (hk : k < 38)
    (hpc : s.pc = 227) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 202 850)
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 32 + k)))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 32 + k)))
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + k)))
    (hx13 : s.gprs 13 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + k)))
    (hx15 : s.gprs 15 = BitVec.ofInt 32 ((msgLen : Int) - 4 * (k : Int)))
    (hzero : s.dmem (word_msg_s0 + 32 + k) = s.dmem (word_msg_s1 + 32 + k)) :
    ∃ n : Nat,
      let s' := runN hkdf384Prog o n s
      s'.pc = 275 ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
      (∀ w, w ≠ word_msg_s0 + 32 + k → w ≠ word_msg_s1 + 32 + k → s'.dmem w = s.dmem w) ∧
      (∀ j, j < 4 →
        (((s'.dmem (word_msg_s0 + 32 + k) ^^^ s'.dmem (word_msg_s1 + 32 + k)) >>> (j * 8)).truncate 8) =
          if 4 * k + j < msgLen then
            (((s.dmem (word_hmac_msg_s0 + k) ^^^ s.dmem (word_hmac_msg_s1 + k)) >>> (j * 8)).truncate 8)
          else if 4 * k + j = msgLen then 0x80#8
          else 0#8) ∧
      (∀ r : RegIdx, r ∈ [10, 11, 12, 13, 14, 15, 21, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  have hd0 : word_msg_s0 + 32 + k < 1024 := by unfold word_msg_s0; omega
  have hd1 : word_msg_s1 + 32 + k < 1024 := by unfold word_msg_s1; omega
  have hs0 : word_hmac_msg_s0 + k < 1024 := by unfold word_hmac_msg_s0; omega
  have hs1 : word_hmac_msg_s1 + k < 1024 := by unfold word_hmac_msg_s1; omega
  have ha_d0 : addrOffset (BitVec.ofNat 32 (4 * (word_msg_s0 + 32 + k))) 0 / 4 = word_msg_s0 + 32 + k := addrOffset_word_zero _ hd0
  have ha_d1 : addrOffset (BitVec.ofNat 32 (4 * (word_msg_s1 + 32 + k))) 0 / 4 = word_msg_s1 + 32 + k := addrOffset_word_zero _ hd1
  have ha_s0 : addrOffset (BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + k))) 0 / 4 = word_hmac_msg_s0 + k := addrOffset_word_zero _ hs0
  have ha_s1 : addrOffset (BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + k))) 0 / 4 = word_hmac_msg_s1 + k := addrOffset_word_zero _ hs1
  have hdisj : word_msg_s0 + 32 + k ≠ word_msg_s1 + 32 + k ∧ word_msg_s0 + 32 + k ≠ word_hmac_msg_s1 + k := by
    unfold word_msg_s0 word_msg_s1 word_hmac_msg_s1; omega
  -- 227..229 (3 insns)
  have hpref :
      let s1 := runN hkdf384Prog o 3 s
      s1.pc = (if 4 * k + 4 ≤ msgLen then 230 else 237) ∧
      s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      (∀ r : RegIdx, r ≠ 17 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdf384Prog_227)
          (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_srli (hp := hkdf384Prog_228)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bne_zero (hp := hkdf384Prog_229)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl, fun r hr => by simp [setX, hr]⟩
    simp [setX, hx15, bv32_ofInt_sub4]
    by_cases hge : 4 * k + 4 ≤ msgLen
    · rw [bv32_sign_nonneg _ (by omega) (by omega)]; simp [hge]
    · rw [bv32_sign_neg _ (by omega) (by omega)]; simp [hge]
  dsimp only at hpref
  rcases hpref with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hg1⟩
  have hls1' : LoopEndOutside (runN hkdf384Prog o 3 s).loopStack 202 850 := by rw [hls1]; exact hls
  by_cases hge4 : 4 * k + 4 ≤ msgLen
  · -- Case 1: full masked word copy (230..236, 7 insns)
    simp only [hge4, ite_true] at hpc1
    refine ⟨3 + 7, ?_⟩
    dsimp only; rw [runN_add]
    rw [runN_succ, step_lw hh1 hf1 (by rw [hpc1]; exact hkdf384Prog_230)
          (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
    dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_sw (hp := hkdf384Prog_231)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_232)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdf384Prog_233)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_sw (hp := hkdf384Prog_234)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_235)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_jump (hp := hkdf384Prog_236)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have hx10_1 : (runN hkdf384Prog o 3 s).gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 32 + k)) := by rw [hg1 10 (by decide), hx10]
      have hx11_1 : (runN hkdf384Prog o 3 s).gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 32 + k)) := by rw [hg1 11 (by decide), hx11]
      have hx12_1 : (runN hkdf384Prog o 3 s).gprs 12 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + k)) := by rw [hg1 12 (by decide), hx12]
      have hx13_1 : (runN hkdf384Prog o 3 s).gprs 13 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + k)) := by rw [hg1 13 (by decide), hx13]
      refine ⟨rfl, rfl, rfl, hcs1, hls1, ?_, ?_, ?_⟩
      · intro w hw0 hw1; simp [setX, hx10_1, hx11_1, ha_d0, ha_d1, dmemWriteWord, hw0, hw1, hdm1]
      · intro j hj
        have hlt : 4 * k + j < msgLen := by omega
        simp [setX, hx10_1, hx11_1, hx12_1, hx13_1, ha_d0, ha_d1, ha_s0, ha_s1,
              dmemWriteWord,
              show word_msg_s0 ≠ word_msg_s1 by decide,
              show word_hmac_msg_s1 ≠ word_msg_s0 + 32 by decide, hdm1, hlt]
      · intro r hr
        have hne : r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 17 := by refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
        simp [setX, hne.1, hne.2.1, hg1 r hne.2.2]
    · rfl
    · rfl
    · dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide)
  · -- pc = 237; run 237..238 (2 insns)
    simp only [hge4, ite_false] at hpc1
    have h182 :
        let s2 := runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)
        s2.pc = (if msgLen < 4 * k then 275 else 239) ∧
        s2.halted = false ∧ s2.faulted = false ∧
        s2.callStack = s.callStack ∧ s2.loopStack = s.loopStack ∧ s2.dmem = s.dmem ∧
        (∀ r : RegIdx, r ≠ 17 → s2.gprs r = s.gprs r) := by
      dsimp only
      rw [runN_succ, step_srli hh1 hf1 (by rw [hpc1]; exact hkdf384Prog_237)
            (by decide) (by decide) (by decide) (by decide)
            (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
      dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_bne_zero (hp := hkdf384Prog_238)]
      rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      rw [runN_zero]; dsimp only [advanceMai]
      have hx15_1 : (runN hkdf384Prog o 3 s).gprs 15 = BitVec.ofInt 32 ((msgLen : Int) - 4 * (k : Int)) := by
        rw [hg1 15 (by decide), hx15]
      refine ⟨?_, rfl, rfl, hcs1, hls1, hdm1, fun r hr => by simp [setX, hr, hg1 r hr]⟩
      simp [setX, hx15_1]
      by_cases hneg : msgLen < 4 * k
      · rw [bv32_sign_neg _ (by omega) (by omega)]; simp [hneg]
      · rw [bv32_sign_nonneg _ (by omega) (by omega)]; simp [hneg]
    dsimp only at h182
    rcases h182 with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hg2⟩
    have hls2' : LoopEndOutside (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)).loopStack 202 850 := by rw [hls2]; exact hls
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
      · -- Case 3: `rem == 0`: 239(not taken), 240..244 (6 insns) -> 275
        refine ⟨3 + 2 + 6, ?_⟩
        dsimp only; rw [runN_add (a := 3 + 2), runN_add (a := 3)]
        have hx15_0 : (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)).gprs 15 = 0#32 := by
          rw [hg2 15 (by decide), hx15, hr0]; simp
        rw [runN_succ, step_bne_zero hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_239)
              (by decide) (by decide) (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
        rw [hx15_0, hpc2]; dsimp only [advanceMai]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, Nat.reduceAdd]
        rw [runN_succ, step_lw (hp := hkdf384Prog_240)]
        rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_xori (hp := hkdf384Prog_241)]
        rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_sw (hp := hkdf384Prog_242)]
        rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_addi_reg (hp := hkdf384Prog_243)]
        rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_jal_jump (hp := hkdf384Prog_244)]
        · rw [runN_zero]; dsimp only [advanceMai]
          have hx10_2 : (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)).gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 32 + k)) := by rw [hg2 10 (by decide), hx10]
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
        have hx15_1 : (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)).gprs 15 = BitVec.ofNat 32 1 := by
          rw [hg2 15 (by decide), hx15, hr1]; have : ((4 * k + 1 : Nat) : Int) - 4 * (k : Int) = 1 := by omega
          rw [this]; rfl
        have hp1 := hmac384_pad_setup_step1 o (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)) 1 (Or.inl rfl) hpc2 hh2 hf2 hls2' hx15_1
        dsimp only at hp1
        rcases hp1 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hx7_3, hx8_3, _hx17_3, hg3⟩
        have happ := hmac384_inner_apply_pad o _ (word_msg_s0 + 32 + k) (word_msg_s1 + 32 + k)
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
        have hx15_2 : (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)).gprs 15 = BitVec.ofNat 32 2 := by
          rw [hg2 15 (by decide), hx15, hr2]; have : ((4 * k + 2 : Nat) : Int) - 4 * (k : Int) = 2 := by omega
          rw [this]; rfl
        have hp1 := hmac384_pad_setup_step1 o (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)) 2 (Or.inr (Or.inl rfl)) hpc2 hh2 hf2 hls2' hx15_2
        dsimp only at hp1
        rcases hp1 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, _hx7_3, _hx8_3, hx17_3, hg3⟩
        have hp2 := hmac384_pad_setup_step2 o _ 2 (Or.inl rfl) (by simpa using hpc3) hh3 hf3 (by rw [hls3]; exact hls2')
          (by rw [hg3 15 (by decide) (by decide) (by decide), hx15_2])
        dsimp only at hp2
        rcases hp2 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, hx7_4, hx8_4, hg4⟩
        have happ := hmac384_inner_apply_pad o _ (word_msg_s0 + 32 + k) (word_msg_s1 + 32 + k)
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
        have hx15_3 : (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)).gprs 15 = BitVec.ofNat 32 3 := by
          rw [hg2 15 (by decide), hx15, hr3]; have : ((4 * k + 3 : Nat) : Int) - 4 * (k : Int) = 3 := by omega
          rw [this]; rfl
        have hp1 := hmac384_pad_setup_step1 o (runN hkdf384Prog o 2 (runN hkdf384Prog o 3 s)) 3 (Or.inr (Or.inr rfl)) hpc2 hh2 hf2 hls2' hx15_3
        dsimp only at hp1
        rcases hp1 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, _hx7_3, _hx8_3, hx17_3, hg3⟩
        have hp2 := hmac384_pad_setup_step2 o _ 3 (Or.inr rfl) (by simpa using hpc3) hh3 hf3 (by rw [hls3]; exact hls2')
          (by rw [hg3 15 (by decide) (by decide) (by decide), hx15_3])
        dsimp only at hp2
        rcases hp2 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, _hx7_4, _hx8_4, hg4⟩
        have hp3 := hmac384_pad_setup_step3 o _ (by simpa using hpc4) hh4 hf4 (by rw [hls4, hls3]; exact hls2')
        dsimp only at hp3
        rcases hp3 with ⟨hpc5, hh5, hf5, hcs5, hls5, hdm5, hx7_5, hx8_5, hg5⟩
        have happ := hmac384_inner_apply_pad o _ (word_msg_s0 + 32 + k) (word_msg_s1 + 32 + k)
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

private theorem hmac384_inner_word_loop (o : Oracles) (msgLen : Nat) (hml : msgLen ≤ 149) :
    ∀ (rem : Nat), 1 ≤ rem → rem ≤ 38 →
    ∀ (s : State),
    let k := 38 - rem
    s.pc = 227 → s.halted = false → s.faulted = false →
    LoopEndOutside s.loopStack 202 850 →
    s.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 32 + k)) →
    s.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 32 + k)) →
    s.gprs 12 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + k)) →
    s.gprs 13 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + k)) →
    s.gprs 15 = BitVec.ofInt 32 ((msgLen : Int) - 4 * (k : Int)) →
    s.gprs 21 = BitVec.ofNat 32 rem →
    (∀ t, k ≤ t → t < 38 → s.dmem (word_msg_s0 + 32 + t) = s.dmem (word_msg_s1 + 32 + t)) →
    ∃ n : Nat,
      let s' := runN hkdf384Prog o n s
      s'.pc = 282 ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
      (∀ w, (w < word_msg_s0 + 32 + k ∨ word_msg_s0 + 70 ≤ w) →
            (w < word_msg_s1 + 32 + k ∨ word_msg_s1 + 70 ≤ w) → s'.dmem w = s.dmem w) ∧
      (∀ t, k ≤ t → t < 38 → ∀ j, j < 4 →
        (((s'.dmem (word_msg_s0 + 32 + t) ^^^ s'.dmem (word_msg_s1 + 32 + t)) >>> (j * 8)).truncate 8) =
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
    let k := 38 - (m + 1)
    have hk30 : k < 38 := by omega
    have hbody := hmac384_inner_word_body o s msgLen k hml hk30 hpc hh hf hls hx10 hx11 hx12 hx13 hx15
      (hzero k (Nat.le_refl k) hk30)
    rcases hbody with ⟨n1, hpc1, hh1, hf1, hcs1, hls1, hdm1_out, hdm1_in, hg1⟩
    have hnext := hmac384_inner_word_next o (runN hkdf384Prog o n1 s)
      (word_msg_s0 + 32 + k) (word_msg_s1 + 32 + k) (word_hmac_msg_s0 + k) (word_hmac_msg_s1 + k)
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
      have hk_succ : 38 - (m' + 1) = k + 1 := by omega
      have hsub_eq : ((msgLen : Int) - 4 * (k : Int)) - 4 = (msgLen : Int) - 4 * ((k + 1 : Nat) : Int) := by omega
      have hrec := ih (by omega) (by omega) (runN hkdf384Prog o 7 (runN hkdf384Prog o n1 s))
        hpc2 hh2 hf2 (by rw [hls2, hls1]; exact hls)
        (by rw [hk_succ, hx10_2]; congr 1)
        (by rw [hk_succ, hx11_2]; congr 1)
        (by rw [hk_succ, hx12_2]; congr 1)
        (by rw [hk_succ, hx13_2]; congr 1)
        (by rw [hk_succ, hx15_2, hsub_eq])
        (by rw [hx21_2]; congr 1)
        (fun t hlo hhi => by
          rw [hdm2,
              hdm1_out (word_msg_s0 + 32 + t) (by omega) (by unfold word_msg_s0 word_msg_s1; omega),
              hdm1_out (word_msg_s1 + 32 + t) (by unfold word_msg_s0 word_msg_s1; omega) (by omega)]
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
          rw [hdm3_out (word_msg_s0 + 32 + k) (Or.inl (by omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
              hdm3_out (word_msg_s1 + 32 + k) (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by omega)),
              hdm2]
          exact hdm1_in j hj
        · have hge : 38 - (m' + 1) ≤ t := by omega
          rw [hdm3_in t hge hhi j hj, hdm2,
              hdm1_out (word_hmac_msg_s0 + t) (by unfold word_msg_s0 word_hmac_msg_s0; omega) (by unfold word_msg_s1 word_hmac_msg_s0; omega),
              hdm1_out (word_hmac_msg_s1 + t) (by unfold word_msg_s0 word_hmac_msg_s1; omega) (by unfold word_msg_s1 word_hmac_msg_s1; omega)]


/-- Phase C of `hmac_sha384_inner` (pc 282..310): append big-endian bit length, init state, jump to `sha384_masked`. -/
private theorem hmac384_inner_phaseC (o : Oracles) (s : State) (msgLen : Nat) (retPc : Nat) (cs : List Nat)
    (hml : msgLen ≤ 149)
    (hdata : DataIntact384 s.dmem)
    (hpc : s.pc = 282) (hh : s.halted = false) (hf : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (_hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 202 850)
    (hx14 : s.gprs 14 = BitVec.ofNat 32 msgLen) :
    ∃ n : Nat,
      let s' := runN hkdf384Prog o n s
      let numBlocks := if msgLen < 112 then 2 else 3
      let lenWord := if msgLen < 112 then word_msg_s0 + 63 else word_msg_s0 + 95
      let x7 : Word32 := (BitVec.ofNat 32 msgLen + 0x80#32) <<< 3
      let x8 : Word32 := (x7 <<< 24) ||| (((x7 >>> 8) &&& 0xff#32) <<< 16)
      s'.pc = pc_sha384_masked ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = retPc :: cs ∧ s'.loopStack = s.loopStack ∧
      DataIntact384 s'.dmem ∧
      dmemReadWdr s'.dmem word_state_s0 ^^^ dmemReadWdr s'.dmem word_state_s1 = packSha384Efgh initSha384State ∧
      dmemReadWdr s'.dmem (word_state_s0 + 8) ^^^ dmemReadWdr s'.dmem (word_state_s1 + 8) = packSha384Abcd initSha384State ∧
      (∀ w, (w < 720 ∨ 752 ≤ w) → w ≠ lenWord → s'.dmem w = s.dmem w) ∧
      s'.dmem lenWord = s.dmem lenWord ^^^ x8 ∧
      s'.gprs 10 = BitVec.ofNat 32 (word_msg_s0 * 4) ∧
      s'.gprs 11 = BitVec.ofNat 32 (word_msg_s1 * 4) ∧
      s'.gprs 30 = BitVec.ofNat 32 numBlocks ∧
      (∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 → s'.gprs r = s.gprs r) := by
  -- 282..291 (10 insns)
  have h1 :
      let s1 := runN hkdf384Prog o 10 s
      let x7 : Word32 := (BitVec.ofNat 32 msgLen + 0x80#32) <<< 3
      s1.pc = (if msgLen < 112 then 297 else 292) ∧
      s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.gprs 8 = ((x7 <<< 24) ||| (((x7 >>> 8) &&& 0xff#32) <<< 16)) ∧
      (∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdf384Prog_282)
          (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_slli (hp := hkdf384Prog_283)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_slli (hp := hkdf384Prog_284)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_srli (hp := hkdf384Prog_285)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_andi_reg (hp := hkdf384Prog_286)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_slli (hp := hkdf384Prog_287)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_or (hp := hkdf384Prog_288)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_289)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_srli (hp := hkdf384Prog_290)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bne_zero (hp := hkdf384Prog_291)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    have hsub112 : BitVec.ofNat 32 msgLen + 0xffffff90#32 = BitVec.ofInt 32 ((msgLen : Int) - 112) := by
      rw [show (0xffffff90#32 : Word32) = BitVec.ofInt 32 (-112) by decide, ← bv32_ofInt_eq_ofNat, ← BitVec.ofInt_add]
      congr 1
    refine ⟨?_, rfl, rfl, hcs, rfl, rfl, by simp [setX, hx14], fun r hr => by rcases hr with rfl | rfl | rfl | rfl <;> simp [setX]⟩
    simp [setX, hx14, hsub112]
    by_cases hlt : msgLen < 112
    · rw [bv32_sign_neg _ (by omega) (by omega)]; simp [hlt]
    · rw [bv32_sign_nonneg _ (by omega) (by omega)]; simp [hlt]
  dsimp only at h1
  rcases (⟨runN hkdf384Prog o 10 s, rfl⟩ : ∃ x, runN hkdf384Prog o 10 s = x) with ⟨s1, hs1⟩
  rw [hs1] at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hx8_1, hg1⟩
  let numBlocks := if msgLen < 112 then 2 else 3
  let lenWord := if msgLen < 112 then word_msg_s0 + 63 else word_msg_s0 + 95
  -- Branch 292..300 -> 301
  have h2 :
      ∃ n2 : Nat,
        let s2 := runN hkdf384Prog o n2 s1
        s2.pc = 301 ∧ s2.halted = false ∧ s2.faulted = false ∧
        s2.callStack = retPc :: cs ∧ s2.loopStack = s.loopStack ∧ s2.dmem = s.dmem ∧
        s2.gprs 8 = s1.gprs 8 ∧
        s2.gprs 10 = BitVec.ofNat 32 (4 * lenWord) ∧
        s2.gprs 30 = BitVec.ofNat 32 numBlocks ∧
        (∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 → s2.gprs r = s.gprs r) := by
    have hls1' : LoopEndOutside s1.loopStack 202 850 := hls1 ▸ hls
    by_cases hlt : msgLen < 112
    · simp only [hlt, ite_true] at hpc1
      refine ⟨4, ?_⟩; dsimp only
      rw [runN_succ, step_addi_reg hh1 hf1 (by rw [hpc1]; exact hkdf384Prog_297)
            (by decide) (by decide) (by decide) (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
      dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_lui (hp := hkdf384Prog_298)]
      rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_addi_reg (hp := hkdf384Prog_299)]
      rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_addi_reg (hp := hkdf384Prog_300)]
      rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, hcs1, hls1, hdm1, by simp [setX],
              by dsimp only [lenWord]; simp [hlt, setX]; decide,
              by dsimp only [numBlocks]; simp [hlt, setX],
              fun r hr => by rcases hr with rfl | rfl | rfl | rfl <;> (simp [setX]; exact hg1 _ (by simp))⟩
    · simp only [hlt, ite_false] at hpc1
      refine ⟨5, ?_⟩; dsimp only
      rw [runN_succ, step_addi_reg hh1 hf1 (by rw [hpc1]; exact hkdf384Prog_292)
            (by decide) (by decide) (by decide) (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
      dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_lui (hp := hkdf384Prog_293)]
      rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_addi_reg (hp := hkdf384Prog_294)]
      rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_addi_reg (hp := hkdf384Prog_295)]
      rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_jal_jump (hp := hkdf384Prog_296)]
      rotate_left; rfl; rfl; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
      rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, hcs1, hls1, hdm1, by simp [setX],
              by dsimp only [lenWord]; simp [hlt, setX]; decide,
              by dsimp only [numBlocks]; simp [hlt, setX],
              fun r hr => by rcases hr with rfl | rfl | rfl | rfl <;> (simp [setX]; exact hg1 _ (by simp))⟩
  rcases h2 with ⟨n2, h2⟩
  dsimp only at h2
  rcases (⟨runN hkdf384Prog o n2 s1, rfl⟩ : ∃ x, runN hkdf384Prog o n2 s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at h2
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hx8_2, hx10_2, hx30_2, hg2⟩
  have hlw_lt720 : lenWord < 720 := by dsimp only [lenWord]; unfold word_msg_s0; split <;> omega
  have hlw_ge232 : 232 ≤ lenWord := by dsimp only [lenWord]; unfold word_msg_s0; split <;> omega
  -- 301..305 (5 insns): xor x8 into dmem[lenWord], call sha384_init_state_masked
  have h3 :
      let s3 := runN hkdf384Prog o 5 s2
      s3.pc = pc_sha384_init_state_masked ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = 306 :: retPc :: cs ∧ s3.loopStack = s.loopStack ∧
      s3.dmem = dmemWriteWord s.dmem lenWord (s.dmem lenWord ^^^ s1.gprs 8) ∧
      s3.gprs 30 = BitVec.ofNat 32 numBlocks ∧
      (∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 → s3.gprs r = s.gprs r) := by
    dsimp only
    have hls2' : LoopEndOutside s2.loopStack 202 850 := hls2 ▸ hls
    rw [runN_succ, step_lw hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_301)
          (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    dsimp only [advanceMai]; rw [hpc2]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_xor (hp := hkdf384Prog_302)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_sw (hp := hkdf384Prog_303)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_304)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_305)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have ha_lw : addrOffset (BitVec.ofNat 32 (4 * lenWord)) 0 / 4 = lenWord := addrOffset_word_zero lenWord (by omega)
      refine ⟨rfl, rfl, rfl, by rw [hcs2], hls2, ?_,
              by simp [setX, hx30_2],
              fun r hr => by rcases hr with rfl | rfl | rfl | rfl <;> (simp [setX]; exact hg2 _ (by simp))⟩
      simp [setX, hx10_2, hx8_2, ha_lw, hdm2]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide)
  dsimp only at h3
  rcases (⟨runN hkdf384Prog o 5 s2, rfl⟩ : ∃ x, runN hkdf384Prog o 5 s2 = x) with ⟨s3, hs3⟩
  rw [hs3] at h3
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hx30_3, hg3⟩
  -- Call `sha384_init_state_masked` (36 insns)
  have hdata3 : DataIntact384 s3.dmem := by
    rw [hdm3]; exact dataIntact384_writeWord hdata lenWord _ hlw_ge232
  have h4 := sha384_init_state_masked_spec o s3 306 (retPc :: cs)
    hpc3 hh3 hf3 hcs3 (by decide) (by rw [hls3]; exact loopEndOutside_mono hls (by decide) (by decide)) hdata3
  dsimp only at h4
  rcases (⟨runN hkdf384Prog o 36 s3, rfl⟩ : ∃ x, runN hkdf384Prog o 36 s3 = x) with ⟨s4, hs4⟩
  rw [hs4] at h4
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, hefgh4, habcd4, hdm4, hg4⟩
  -- 306..310 (5 insns): set x10 = msg_s0, x11 = msg_s1, jal x0, sha384_masked
  have hls4' : LoopEndOutside s4.loopStack 202 850 := by rw [hls4, hls3]; exact hls
  refine ⟨10 + n2 + 5 + 36 + 5, ?_⟩
  dsimp only
  rw [runN_add (a := 10 + n2 + 5 + 36), runN_add (a := 10 + n2 + 5),
      runN_add (a := 10 + n2), runN_add (a := 10), hs1, hs2, hs3, hs4]
  rw [runN_succ, step_lui hh4 hf4 (by rw [hpc4]; exact hkdf384Prog_306)
        (by decide) (by decide) (loopEndNe_of_outside hls4' (by rw [hpc4]; decide) (by rw [hpc4]; decide))]
  dsimp only [advanceMai]; rw [hpc4]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_307)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_lui (hp := hkdf384Prog_308)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_309)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_jal_jump (hp := hkdf384Prog_310)]
  · rw [runN_zero]; dsimp only [advanceMai]
    have hdata4 : DataIntact384 s4.dmem := fun i hi => by
      rw [hdm4 i (Or.inl (by omega))]; exact hdata3 i hi
    refine ⟨rfl, rfl, rfl, hcs4, by rw [hls4, hls3], hdata4, hefgh4, habcd4, ?_, ?_,
            by simp [setX]; decide, by simp [setX]; decide,
            by simp [setX]; rw [hg4 30 (by decide) (by decide) (by decide) (by decide) (by decide), hx30_3], ?_⟩
    · intro w hw hne; rw [hdm4 w hw, hdm3, dmemWriteWord_ne _ _ _ _ hne]
    · rw [hdm4 lenWord (Or.inl hlw_lt720), hdm3, dmemWriteWord, show (if lenWord = lenWord then s.dmem lenWord ^^^ s1.gprs 8 else s.dmem lenWord) = s.dmem lenWord ^^^ s1.gprs 8 by simp, hx8_1]
    · intro r hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        (simp [setX]; rw [hg4 _ (by decide) (by decide) (by decide) (by decide) (by decide), hg3 _ (by simp)])
  · rfl
  · rfl
  · dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide)

/-- Complete Hoare specification of `hmac_sha384_inner` (pc 202..310 + `sha384_masked`). -/
theorem hmac_sha384_inner_spec (o : Oracles) (s : State)
    (keyBlock : List Byte) (msgLen retPc : Nat) (cs : List Nat)
    (hkb_len : keyBlock.length = 128) (hml : msgLen ≤ 149)
    (hdata : DataIntact384 s.dmem)
    (hpc : s.pc = pc_hmac_sha384_inner)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 202 850)
    (hx14 : s.gprs 14 = BitVec.ofNat 32 msgLen)
    (hkb : ∀ i, i < 128 → dmemUnmaskedByte s.dmem word_msg_s0 word_msg_s1 i = keyBlock.getD i 0#8) :
    ∃ n : Nat,
      let s' := runN hkdf384Prog o n s
      let msg := dmemUnmaskedBytes s.dmem word_hmac_msg_s0 word_hmac_msg_s1 msgLen
      let padded := sha384Pad (keyBlock ++ msg)
      let numBlocks := padded.length / 128
      let st' := sha384Blocks initSha384State padded numBlocks
      s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
      DataIntact384 s'.dmem ∧
      dmemReadWdr s'.dmem word_state_s0 ^^^ dmemReadWdr s'.dmem word_state_s1 = packSha384Efgh st' ∧
      dmemReadWdr s'.dmem (word_state_s0 + 8) ^^^ dmemReadWdr s'.dmem (word_state_s1 + 8) = packSha384Abcd st' ∧
      (∀ w, (w < 560 ∨ 752 ≤ w) → s'.dmem w = s.dmem w) ∧
      (∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 → s'.gprs r = s.gprs r) := by
  change s.pc = 202 at hpc
  -- Phase A (46 insns)
  have hA := hmac384_inner_phaseA o s msgLen hpc hhalt hfault hls hx14
  dsimp only at hA
  rcases (⟨runN hkdf384Prog o 46 s, rfl⟩ : ∃ x, runN hkdf384Prog o 46 s = x) with ⟨sA, hsA⟩
  rw [hsA] at hA
  rcases hA with ⟨hpcA, hhA, hfA, hcsA, hlsA, hdmA_out, hdmA_zero, hx10A, hx11A, hx12A, hx13A, hx15A, hx21A, hgA⟩
  -- Phase B (38-word loop)
  have hB := hmac384_inner_word_loop o msgLen hml 38 (by omega) (by omega) sA
    hpcA hhA hfA (by rw [hlsA]; exact hls) hx10A hx11A hx12A hx13A hx15A hx21A
    (fun t _ hhi => hdmA_zero t (by omega))
  rcases hB with ⟨nB, hB⟩
  dsimp only at hB
  rcases (⟨runN hkdf384Prog o nB sA, rfl⟩ : ∃ x, runN hkdf384Prog o nB sA = x) with ⟨sB, hsB⟩
  rw [hsB] at hB
  rcases hB with ⟨hpcB, hhB, hfB, hcsB, hlsB, hdmB_out, hdmB_in, hgB⟩
  -- Phase C (bitlen + init + jump to sha384_masked)
  have hdataB : DataIntact384 sB.dmem := fun i hi => by
    rw [hdmB_out i (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)),
        hdmA_out i (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega))]
    exact hdata i hi
  have hC := hmac384_inner_phaseC o sB msgLen retPc cs hml hdataB
    hpcB hhB hfB (by rw [hcsB, hcsA, hcs]) hret (by rw [hlsB, hlsA]; exact hls)
    (by rw [hgB 14 (by decide), hgA 14 (by decide), hx14])
  rcases hC with ⟨nC, hC⟩
  dsimp only at hC
  rcases (⟨runN hkdf384Prog o nC sB, rfl⟩ : ∃ x, runN hkdf384Prog o nC sB = x) with ⟨sC, hsC⟩
  rw [hsC] at hC
  rcases hC with ⟨hpcC, hhC, hfC, hcsC, hlsC, hdataC, hefghC, habcdC, hdmC_out, hdmC_lw, hx10C, hx11C, hx30C, hgC⟩
  -- Tail-call `sha384_masked`
  let numBlocks := if msgLen < 112 then 2 else 3
  have hnum_lo : 1 ≤ numBlocks := by dsimp only [numBlocks]; split <;> omega
  have hnum_lt : numBlocks < 2 ^ 32 := by dsimp only [numBlocks]; split <;> omega
  have hb0 : word_msg_s0 + 32 * numBlocks ≤ 720 := by dsimp only [numBlocks]; unfold word_msg_s0; split <;> omega
  have hb1 : word_msg_s1 + 32 * numBlocks ≤ 720 := by dsimp only [numBlocks]; unfold word_msg_s1; split <;> omega
  have hSha := sha384_masked_spec o sC word_msg_s0 word_msg_s1 numBlocks initSha384State retPc cs
    hnum_lo hnum_lt hb0 hb1 hpcC hhC hfC hcsC hret
    (by rw [hlsC, hlsB, hlsA]; exact loopEndOutside_mono hls (by decide) (by decide))
    hdataC hx10C hx11C hx30C hefghC habcdC
  dsimp only at hSha
  rcases (⟨runN hkdf384Prog o (27 + numBlocks * 49271) sC, rfl⟩ : ∃ x, runN hkdf384Prog o (27 + numBlocks * 49271) sC = x) with ⟨sS, hsS⟩
  rw [hsS] at hSha
  rcases hSha with ⟨hpcS, hhS, hfS, hcsS, hlsS, _hcntS, hefghS, habcdS, hdmS_out, hgS⟩
  -- Prove `sha384DmemBlocks sC.dmem = sha384Blocks`!
  let msg := dmemUnmaskedBytes s.dmem word_hmac_msg_s0 word_hmac_msg_s1 msgLen
  have hmsg_len : msg.length = msgLen := dmemUnmaskedBytes_length _ _ _ _
  have hpad_len : (sha384Pad (keyBlock ++ msg)).length = numBlocks * 128 := by
    simpa [hmsg_len, numBlocks] using sha384Pad_key128_len keyBlock msg hkb_len (by omega)
  have hdiv : (sha384Pad (keyBlock ++ msg)).length / 128 = numBlocks := by rw [hpad_len]; omega
  have hblk_eq : sha384DmemBlocks sC.dmem word_msg_s0 word_msg_s1 initSha384State numBlocks =
      sha384Blocks initSha384State (sha384Pad (keyBlock ++ msg)) numBlocks := by
    apply sha384DmemBlocks_eq_sha384Blocks
    intro i hi
    have hpad_i := sha384Pad_key128_getD keyBlock msg hkb_len (by omega) i (by simpa [hmsg_len, numBlocks] using hi)
    dsimp only at hpad_i
    rw [hmsg_len] at hpad_i
    rw [hpad_i]
    let lenWord := if msgLen < 112 then word_msg_s0 + 63 else word_msg_s0 + 95
    have hnb_eq : (if msgLen < 112 then 2 else 3) = numBlocks := rfl
    rw [hnb_eq]
    by_cases h1 : i < 128
    · -- Key block bytes `0..127` (words 528..559 and 624..655), untouched!
      simp only [h1, ite_true]
      rw [← hkb i h1, dmemUnmaskedByte_word, dmemUnmaskedByte_word]
      have hw0_ne : word_msg_s0 + i / 4 ≠ lenWord := by dsimp only [lenWord]; unfold word_msg_s0; split <;> omega
      have hw1_ne : word_msg_s1 + i / 4 ≠ lenWord := by dsimp only [lenWord]; unfold word_msg_s0 word_msg_s1; split <;> omega
      rw [hdmC_out (word_msg_s0 + i / 4) (Or.inl (by unfold word_msg_s0; omega)) hw0_ne,
          hdmC_out (word_msg_s1 + i / 4) (Or.inl (by unfold word_msg_s1; omega)) hw1_ne,
          hdmB_out (word_msg_s0 + i / 4) (Or.inl (by omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
          hdmB_out (word_msg_s1 + i / 4) (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by omega)),
          hdmA_out (word_msg_s0 + i / 4) (Or.inl (by omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
          hdmA_out (word_msg_s1 + i / 4) (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by omega))]
    · simp only [h1, ite_false]
      by_cases hlen_b : i < numBlocks * 128 - 4
      · -- Body bytes `128 .. numBlocks*128 - 5`
        simp only [hlen_b, ite_true]
        let t := (i - 128) / 4
        let j := (i - 128) % 4
        have ht_lt : t < 64 := by dsimp only [t, numBlocks] at *; split at hi <;> omega
        have hj_lt : j < 4 := by dsimp only [j]; omega
        have hw0_eq : word_msg_s0 + i / 4 = word_msg_s0 + 32 + t := by dsimp only [t]; omega
        have hw1_eq : word_msg_s1 + i / 4 = word_msg_s1 + 32 + t := by dsimp only [t]; omega
        have hm_eq : i % 4 = j := by dsimp only [j]; omega
        have hw0_ne : word_msg_s0 + 32 + t ≠ lenWord := by
          dsimp only [lenWord, t, numBlocks] at *
          by_cases h112 : msgLen < 112 <;> simp only [h112, ite_true, ite_false] at * <;> omega
        have hw1_ne : word_msg_s1 + 32 + t ≠ lenWord := by
          dsimp only [lenWord, t]; unfold word_msg_s0 word_msg_s1; split <;> omega
        rw [dmemUnmaskedByte_word, hw0_eq, hw1_eq, hm_eq,
            hdmC_out _ (Or.inl (by unfold word_msg_s0; omega)) hw0_ne,
            hdmC_out _ (Or.inl (by unfold word_msg_s1; omega)) hw1_ne]
        by_cases ht38 : t < 38
        · have hbi := hdmB_in t (by omega) ht38 j hj_lt
          have hidx_eq : 4 * t + j = i - 128 := by dsimp only [t, j]; omega
          rw [hbi, hidx_eq]
          rw [hdmA_out (word_hmac_msg_s0 + t) (Or.inr (by unfold word_msg_s0 word_hmac_msg_s0; omega))
                (Or.inr (by unfold word_msg_s1 word_hmac_msg_s0; omega)),
              hdmA_out (word_hmac_msg_s1 + t) (Or.inr (by unfold word_msg_s0 word_hmac_msg_s1; omega))
                (Or.inr (by unfold word_msg_s1 word_hmac_msg_s1; omega))]
          by_cases h2 : i < 128 + msgLen
          · have h2' : i - 128 < msgLen := by omega
            simp only [h2, h2', ite_true]
            rw [dmemUnmaskedBytes_getD _ _ _ _ _ h2', dmemUnmaskedByte_word]
          · by_cases h3 : i = 128 + msgLen
            · simp [h3]
            · have h2' : ¬(i - 128 < msgLen) := by omega
              have h3' : ¬(i - 128 = msgLen) := by omega
              simp [h2, h2', h3, h3']
        · -- `38 ≤ t < 64`: untouched by Phase B, zero-shared by Phase A!
          have h2 : ¬(i < 128 + msgLen) := by dsimp only [t] at ht38; omega
          have h3 : ¬(i = 128 + msgLen) := by dsimp only [t] at ht38; omega
          simp only [h2, h3, ite_false]
          rw [hdmB_out _ (Or.inr (by omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
              hdmB_out _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inr (by omega)),
              hdmA_zero t ht_lt, BitVec.xor_self]
          have hz : ∀ k : Fin 4, ((0#32 : Word32) >>> (k.val * 8)).truncate 8 = 0#8 := by decide
          exact hz ⟨j, hj_lt⟩
      · -- Last 4 bytes: big-endian bit length at `lenWord`!
        have h2 : ¬(i < 128 + msgLen) := by dsimp only [numBlocks] at hlen_b; split at hlen_b <;> omega
        have h3 : ¬(i = 128 + msgLen) := by dsimp only [numBlocks] at hlen_b; split at hlen_b <;> omega
        simp only [h2, h3, hlen_b, ite_false]
        let t := if msgLen < 112 then 63 else 95
        let j := i - (numBlocks * 128 - 4)
        have hj4 : j < 4 := by dsimp only [j]; omega
        have hw0_eq : word_msg_s0 + i / 4 = lenWord := by
          dsimp only [lenWord, numBlocks] at *
          by_cases h112 : msgLen < 112 <;> simp only [h112, ite_true, ite_false] at * <;> omega
        have hw1_eq : word_msg_s1 + i / 4 = word_msg_s1 + t := by
          dsimp only [t, numBlocks] at *
          by_cases h112 : msgLen < 112 <;> simp only [h112, ite_true, ite_false] at * <;> omega
        have hm_eq : i % 4 = j := by
          dsimp only [j, numBlocks] at *; split at hi <;> omega
        have hw1_ne : word_msg_s1 + t ≠ lenWord := by
          dsimp only [lenWord, t]; unfold word_msg_s0 word_msg_s1; split <;> omega
        rw [dmemUnmaskedByte_word, hw0_eq, hw1_eq, hm_eq, hdmC_lw,
            hdmC_out _ (Or.inl (by dsimp only [t]; unfold word_msg_s1; split <;> omega)) hw1_ne]
        have hzero_byte : (((sB.dmem lenWord ^^^ sB.dmem (word_msg_s1 + t)) >>> (j * 8)).truncate 8) = 0#8 := by
          by_cases h112 : msgLen < 112
          · have hlw_eq : lenWord = word_msg_s0 + 32 + 31 := by dsimp only [lenWord]; simp [h112]
            have hw1_eq' : word_msg_s1 + t = word_msg_s1 + 32 + 31 := by dsimp only [t]; simp [h112]
            rw [hlw_eq, hw1_eq', hdmB_in 31 (by omega) (by omega) j hj4]
            simp [show ¬(4 * 31 + j < msgLen) by omega, show ¬(4 * 31 + j = msgLen) by omega]
          · have hlw_eq : lenWord = word_msg_s0 + 32 + 63 := by dsimp only [lenWord]; simp [h112]
            have hw1_eq' : word_msg_s1 + t = word_msg_s1 + 32 + 63 := by dsimp only [t]; simp [h112]
            rw [hlw_eq, hw1_eq',
                hdmB_out _ (Or.inr (by omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
                hdmB_out _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inr (by omega)),
                hdmA_zero 63 (by omega), BitVec.xor_self]
            have hz : ∀ k : Fin 4, ((0#32 : Word32) >>> (k.val * 8)).truncate 8 = 0#8 := by decide
            exact hz ⟨j, hj4⟩
        rw [xor_comm_assoc32, ← truncate8_shr_xor _ _ j hj4, hzero_byte, BitVec.zero_xor]
        have hbl := hmac384_bitlen_word_bytes msgLen hml j hj4
        dsimp only at hbl
        have hj_eq : i - (numBlocks * 128 - 4) = j := rfl
        rw [hj_eq]
        match hjm : j with
        | 0 => simpa [hjm] using hbl
        | 1 => simpa [hjm] using hbl
        | 2 => simpa [hjm] using hbl
        | 3 => simpa [hjm] using hbl
        | _ + 4 => omega
  refine ⟨46 + nB + nC + (27 + numBlocks * 49271), ?_⟩
  dsimp only
  rw [runN_add (a := 46 + nB + nC), runN_add (a := 46 + nB), runN_add (a := 46), hsA, hsB, hsC, hsS]
  refine ⟨hpcS, hhS, hfS, hcsS, by rw [hlsS, hlsC, hlsB, hlsA], ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => by rw [hdmS_out i (Or.inl (by omega))]; exact hdataC i hi
  · rw [hdiv, hefghS, hblk_eq]
  · rw [hdiv, habcdS, hblk_eq]
  · intro w hw
    have hlw_in : 560 ≤ (if msgLen < 112 then word_msg_s0 + 63 else word_msg_s0 + 95) ∧
                  (if msgLen < 112 then word_msg_s0 + 63 else word_msg_s0 + 95) < 752 := by
      unfold word_msg_s0; split <;> omega
    rw [hdmS_out w (by omega), hdmC_out w (by omega) (by omega),
        hdmB_out w (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega),
        hdmA_out w (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega)]
  · intro r hr
    rw [hgS r hr, hgC r hr,
        hgB r (by rcases hr with rfl | rfl | rfl | rfl <;> simp),
        hgA r (by rcases hr with rfl | rfl | rfl | rfl <;> simp)]

-- ============================================================================
-- 3. `hmac_sha384_outer` (pc 311..340 + sha384_masked)
-- ============================================================================

private theorem xor_80_comm (a b : Word32) : (a ^^^ 0x80#32) ^^^ b = (a ^^^ b) ^^^ 0x80#32 := by bv_decide

theorem hmac384_outer_pad_wdr3_bytes (j : Nat) (hj : j < 32) :
    let wdr := packLanes32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0x80050000#32
    let bitLen : BitVec 128 := BitVec.ofNat 128 ((128 + 48) * 8)
    ((getLane32 wdr (j / 4)) >>> ((j % 4) * 8)).truncate 8 =
      if j < 28 then 0#8
      else
        match j - 28 with
        | 0 => (bitLen >>> 24).truncate 8
        | 1 => (bitLen >>> 16).truncate 8
        | 2 => (bitLen >>> 8).truncate 8
        | _ => bitLen.truncate 8 := by
  have hall : ∀ k : Fin 32,
      let wdr := packLanes32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0x80050000#32
      let bitLen : BitVec 128 := BitVec.ofNat 128 ((128 + 48) * 8)
      ((getLane32 wdr (k.val / 4)) >>> ((k.val % 4) * 8)).truncate 8 =
        if k.val < 28 then 0#8
        else
          match k.val - 28 with
          | 0 => (bitLen >>> 24).truncate 8
          | 1 => (bitLen >>> 16).truncate 8
          | 2 => (bitLen >>> 8).truncate 8
          | _ => bitLen.truncate 8 := by decide
  exact hall ⟨j, hj⟩

/-- Complete Hoare specification of `hmac_sha384_outer` (pc 311..340 + `sha384_masked`). -/
theorem hmac_sha384_outer_spec (o : Oracles) (s : State)
    (keyBlock : List Byte) (innerSt : Sha384State) (retPc : Nat) (cs : List Nat)
    (hkb_len : keyBlock.length = 128)
    (hdata : DataIntact384 s.dmem)
    (hpc : s.pc = pc_hmac_sha384_outer)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 311 850)
    (hkb : ∀ i, i < 128 → dmemUnmaskedByte s.dmem word_msg_s0 word_msg_s1 i = keyBlock.getD i 0#8)
    (hefgh_in : dmemReadWdr s.dmem word_state_s0 ^^^ dmemReadWdr s.dmem word_state_s1 = packSha384Efgh innerSt)
    (habcd_in : dmemReadWdr s.dmem (word_state_s0 + 8) ^^^ dmemReadWdr s.dmem (word_state_s1 + 8) = packSha384Abcd innerSt) :
    ∃ n : Nat,
      let s' := runN hkdf384Prog o n s
      let padded := sha384Pad (keyBlock ++ sha384StateToBeBytes innerSt)
      let st' := sha384Blocks initSha384State padded 2
      s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
      DataIntact384 s'.dmem ∧
      dmemReadWdr s'.dmem word_state_s0 ^^^ dmemReadWdr s'.dmem word_state_s1 = packSha384Efgh st' ∧
      dmemReadWdr s'.dmem (word_state_s0 + 8) ^^^ dmemReadWdr s'.dmem (word_state_s1 + 8) = packSha384Abcd st' ∧
      (∀ w, (w < 560 ∨ 752 ≤ w) → s'.dmem w = s.dmem w) ∧
      (∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 → s'.gprs r = s.gprs r) := by
  change s.pc = 311 at hpc
  -- Chunk 1: 311..317 (7 insns) -> call `state_to_be_masked_sha384`
  have h1 :
      let s1 := runN hkdf384Prog o 7 s
      s1.pc = pc_state_to_be_masked_sha384 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 318 :: retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.gprs 12 = BitVec.ofNat 32 (4 * (word_msg_s0 + 32)) ∧
      s1.gprs 13 = BitVec.ofNat 32 (4 * (word_msg_s1 + 32)) ∧
      (∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdf384Prog_311)
          (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_312)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_313)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_314)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_315)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_316)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_317)]
    · rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcs], rfl, rfl,
              by simp [setX]; decide, by simp [setX]; decide,
              fun r hr => by rcases hr with rfl | rfl | rfl | rfl <;> simp [setX]⟩
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only at h1
  rcases (⟨runN hkdf384Prog o 7 s, rfl⟩ : ∃ x, runN hkdf384Prog o 7 s = x) with ⟨s1, hs1⟩
  rw [hs1] at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hx12_1, hx13_1, hg1⟩
  -- Call `state_to_be_masked_sha384` (170 insns)
  have h2 := state_to_be_masked_sha384_spec o s1 (word_msg_s0 + 32) (word_msg_s1 + 32) 318 (retPc :: cs) innerSt
    (by decide) (by decide) (Or.inl (by decide)) hpc1 hh1 hf1 hcs1 (by decide)
    (by rw [hls1]; exact loopEndOutside_mono hls (by decide) (by decide))
    (hdm1 ▸ hdata) hx12_1 hx13_1 (hdm1 ▸ hefgh_in) (hdm1 ▸ habcd_in)
  dsimp only at h2
  rcases (⟨runN hkdf384Prog o 170 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 170 s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at h2
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hbe0_2, hbe1_2, hdm2_out, hg2⟩
  have hbytes2 := dmemUnmaskedBytes_of_state_to_be_384 s2.dmem (word_msg_s0 + 32) (word_msg_s1 + 32) innerSt hbe0_2 hbe1_2
  -- Chunk 2: 318..332 (15 insns): XOR 0x80 at msg_s0+44 (byte 176), set up wdr2, call `mask_unmasked_wdr_384`
  have hls2' : LoopEndOutside s2.loopStack 311 850 := by rw [hls2, hls1]; exact hls
  have h3 :
      let s3 := runN hkdf384Prog o 15 s2
      s3.pc = pc_mask_unmasked_wdr_384 ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = 333 :: retPc :: cs ∧ s3.loopStack = s.loopStack ∧
      s3.dmem = dmemWriteWord s2.dmem (word_msg_s0 + 44) (s2.dmem (word_msg_s0 + 44) ^^^ 0x80#32) ∧
      s3.gprs 2 = BitVec.ofNat 32 (4 * word_hmac384_outer_pad_wdr2) ∧
      s3.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 48)) ∧
      s3.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 48)) ∧
      (∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 → s3.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_318)
          (by decide) (by decide) (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    dsimp only [advanceMai]; rw [hpc2]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_319)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdf384Prog_320)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_xori (hp := hkdf384Prog_321)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_sw (hp := hkdf384Prog_322)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_323)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_324)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_325)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_326)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_327)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_328)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_329)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_330)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_331)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_332)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have ha176 : addrOffset (0x840#32) 176 / 4 = word_msg_s0 + 44 := by decide
      refine ⟨rfl, rfl, rfl, by rw [hcs2], by rw [hls2, hls1], ?_,
              by simp [setX]; decide, by simp [setX]; decide, by simp [setX]; decide,
              fun r hr => by rcases hr with rfl | rfl | rfl | rfl <;> (simp [setX]; rw [hg2 _ (by decide) (by decide), hg1 _ (by simp)])⟩
      simp [setX, ha176]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide)
  dsimp only at h3
  rcases (⟨runN hkdf384Prog o 15 s2, rfl⟩ : ∃ x, runN hkdf384Prog o 15 s2 = x) with ⟨s3, hs3⟩
  rw [hs3] at h3
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hx2_3, hx10_3, hx11_3, hg3⟩
  -- Call 1 `mask_unmasked_wdr_384` (wdr2 = zeros, 14 insns)
  have h4 := mask_unmasked_wdr_384_spec o s3 word_hmac384_outer_pad_wdr2 (word_msg_s0 + 48) (word_msg_s1 + 48)
    333 (retPc :: cs) (by decide) (by decide) (by decide) (Or.inl (by decide))
    hpc3 hh3 hf3 hcs3 (by decide) (by rw [hls3]; exact loopEndOutside_mono hls (by decide) (by decide))
    hx2_3 hx10_3 hx11_3
  dsimp only at h4
  rcases (⟨runN hkdf384Prog o 14 s3, rfl⟩ : ∃ x, runN hkdf384Prog o 14 s3 = x) with ⟨s4, hs4⟩
  rw [hs4] at h4
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, hxor4, hdm4, hx2_4, hx10_4, hx11_4, hg4⟩
  -- 1 insn: 333 (jal x1, 357)
  have h5 :
      let s5 := runN hkdf384Prog o 1 s4
      s5.pc = pc_mask_unmasked_wdr_384 ∧ s5.halted = false ∧ s5.faulted = false ∧
      s5.callStack = 334 :: retPc :: cs ∧ s5.loopStack = s.loopStack ∧
      s5.dmem = s4.dmem ∧ s5.gprs = s4.gprs := by
    dsimp only
    rw [runN_succ, step_jal_call hh4 hf4 (by rw [hpc4]; exact hkdf384Prog_333) (by rw [hpc4]; decide)
          (loopEndNe_of_outside (by rw [hls4, hls3]; exact hls) (by rw [hpc4]; decide) (by rw [hpc4]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]; rw [hpc4, hcs4]
    exact ⟨rfl, rfl, rfl, rfl, by rw [hls4, hls3], rfl, rfl⟩
  dsimp only at h5
  rcases (⟨runN hkdf384Prog o 1 s4, rfl⟩ : ∃ x, runN hkdf384Prog o 1 s4 = x) with ⟨s5, hs5⟩
  rw [hs5] at h5
  rcases h5 with ⟨hpc5, hh5, hf5, hcs5, hls5, hdm5, hg5⟩
  -- Call 2 `mask_unmasked_wdr_384` (wdr3 = bitlen 1408, 14 insns)
  have h6 := mask_unmasked_wdr_384_spec o s5 word_hmac384_outer_pad_wdr3 (word_msg_s0 + 56) (word_msg_s1 + 56)
    334 (retPc :: cs) (by decide) (by decide) (by decide) (Or.inl (by decide))
    hpc5 hh5 hf5 hcs5 (by decide) (by rw [hls5]; exact loopEndOutside_mono hls (by decide) (by decide))
    (by rw [hg5, hx2_4]; decide) (by rw [hg5, hx10_4]) (by rw [hg5, hx11_4])
  dsimp only at h6
  rcases (⟨runN hkdf384Prog o 14 s5, rfl⟩ : ∃ x, runN hkdf384Prog o 14 s5 = x) with ⟨s6, hs6⟩
  rw [hs6] at h6
  rcases h6 with ⟨hpc6, hh6, hf6, hcs6, hls6, hxor6, hdm6, _hx2_6, _hx10_6, _hx11_6, hg6⟩
  -- 1 insn: 334 (jal x1, 420 -> sha384_init_state_masked)
  have h7 :
      let s7 := runN hkdf384Prog o 1 s6
      s7.pc = pc_sha384_init_state_masked ∧ s7.halted = false ∧ s7.faulted = false ∧
      s7.callStack = 335 :: retPc :: cs ∧ s7.loopStack = s.loopStack ∧
      s7.dmem = s6.dmem ∧ s7.gprs = s6.gprs := by
    dsimp only
    rw [runN_succ, step_jal_call hh6 hf6 (by rw [hpc6]; exact hkdf384Prog_334) (by rw [hpc6]; decide)
          (loopEndNe_of_outside (by rw [hls6, hls5]; exact hls) (by rw [hpc6]; decide) (by rw [hpc6]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]; rw [hpc6, hcs6]
    exact ⟨rfl, rfl, rfl, rfl, by rw [hls6, hls5], rfl, rfl⟩
  dsimp only at h7
  rcases (⟨runN hkdf384Prog o 1 s6, rfl⟩ : ∃ x, runN hkdf384Prog o 1 s6 = x) with ⟨s7, hs7⟩
  rw [hs7] at h7
  rcases h7 with ⟨hpc7, hh7, hf7, hcs7, hls7, hdm7, hg7⟩
  -- Call `sha384_init_state_masked` (36 insns)
  have hdata6 : DataIntact384 s6.dmem := fun i hi => by
    rw [hdm6 i (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm5,
        hdm4 i (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)),
        hdm3, dmemWriteWord_ne _ _ _ _ (by unfold word_msg_s0; omega),
        hdm2_out i (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm1]
    exact hdata i hi
  have h8 := sha384_init_state_masked_spec o s7 335 (retPc :: cs)
    hpc7 hh7 hf7 hcs7 (by decide) (by rw [hls7]; exact loopEndOutside_mono hls (by decide) (by decide)) (hdm7 ▸ hdata6)
  dsimp only at h8
  rcases (⟨runN hkdf384Prog o 36 s7, rfl⟩ : ∃ x, runN hkdf384Prog o 36 s7 = x) with ⟨s8, hs8⟩
  rw [hs8] at h8
  rcases h8 with ⟨hpc8, hh8, hf8, hcs8, hls8, hefgh8, habcd8, hdm8, hg8⟩
  -- Chunk 3: 335..340 (6 insns): x10 = msg_s0, x11 = msg_s1, x30 = 2, jal x0, 428
  have hls8' : LoopEndOutside s8.loopStack 311 850 := by rw [hls8, hls7]; exact hls
  have h9 :
      let s9 := runN hkdf384Prog o 6 s8
      s9.pc = pc_sha384_masked ∧ s9.halted = false ∧ s9.faulted = false ∧
      s9.callStack = retPc :: cs ∧ s9.loopStack = s.loopStack ∧ s9.dmem = s8.dmem ∧
      s9.gprs 10 = BitVec.ofNat 32 (word_msg_s0 * 4) ∧
      s9.gprs 11 = BitVec.ofNat 32 (word_msg_s1 * 4) ∧
      s9.gprs 30 = BitVec.ofNat 32 2 ∧
      (∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 → s9.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hh8 hf8 (by rw [hpc8]; exact hkdf384Prog_335)
          (by decide) (by decide) (loopEndNe_of_outside hls8' (by rw [hpc8]; decide) (by rw [hpc8]; decide))]
    dsimp only [advanceMai]; rw [hpc8]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_336)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls8' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_337)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls8' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_338)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls8' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_339)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls8' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_jump (hp := hkdf384Prog_340)]
    · rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, hcs8, by rw [hls8, hls7], rfl,
              by simp [setX]; decide, by simp [setX]; decide, by simp [setX], ?_⟩
      intro r hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        (simp [setX]; rw [hg8 _ (by decide) (by decide) (by decide) (by decide) (by decide), hg7,
          hg6 _ (by decide) (by decide) (by decide) (by decide) (by decide), hg5,
          hg4 _ (by decide) (by decide) (by decide) (by decide) (by decide), hg3 _ (by simp)])
    · rfl
    · rfl
    · dsimp only; exact loopEndNe_of_outside hls8' (by decide) (by decide)
  dsimp only at h9
  rcases (⟨runN hkdf384Prog o 6 s8, rfl⟩ : ∃ x, runN hkdf384Prog o 6 s8 = x) with ⟨s9, hs9⟩
  rw [hs9] at h9
  rcases h9 with ⟨hpc9, hh9, hf9, hcs9, hls9, hdm9, hx10_9, hx11_9, hx30_9, hg9⟩
  -- Tail-call `sha384_masked` (numBlocks = 2)
  have hdata9 : DataIntact384 s9.dmem := fun i hi => by
    rw [hdm9, hdm8 i (Or.inl (by omega)), hdm7]; exact hdata6 i hi
  have hSha := sha384_masked_spec o s9 word_msg_s0 word_msg_s1 2 initSha384State retPc cs
    (by decide) (by decide) (by decide) (by decide) hpc9 hh9 hf9 hcs9 hret
    (by rw [hls9]; exact loopEndOutside_mono hls (by decide) (by decide))
    hdata9 hx10_9 hx11_9 hx30_9 (hdm9 ▸ hefgh8) (hdm9 ▸ habcd8)
  dsimp only at hSha
  rcases (⟨runN hkdf384Prog o (27 + 2 * 49271) s9, rfl⟩ : ∃ x, runN hkdf384Prog o (27 + 2 * 49271) s9 = x) with ⟨sS, hsS⟩
  rw [hsS] at hSha
  rcases hSha with ⟨hpcS, hhS, hfS, hcsS, hlsS, _hcntS, hefghS, habcdS, hdmS_out, hgS⟩
  -- Bridge DMEM to `sha384Pad (keyBlock ++ sha384StateToBeBytes innerSt)`!
  have hinner_len : (sha384StateToBeBytes innerSt).length = 48 := by
    unfold sha384StateToBeBytes; simp [word64ToBeBytes]
  have hblk_eq : sha384DmemBlocks s9.dmem word_msg_s0 word_msg_s1 initSha384State 2 =
      sha384Blocks initSha384State (sha384Pad (keyBlock ++ sha384StateToBeBytes innerSt)) 2 := by
    apply sha384DmemBlocks_eq_sha384Blocks
    intro i hi
    have hpad_i := sha384Pad_key128_getD keyBlock (sha384StateToBeBytes innerSt) hkb_len (by omega) i
      (by simp [hinner_len]; omega)
    dsimp only at hpad_i
    rw [hinner_len] at hpad_i
    simp only [show (48 : Nat) < 112 by decide, ite_true] at hpad_i
    rw [hpad_i]
    have hdm9_eq : ∀ w, w < 720 → s9.dmem w = s6.dmem w := fun w hw => by
      rw [hdm9, hdm8 w (Or.inl hw), hdm7]
    by_cases h1 : i < 128
    · -- Key block bytes 0..127 (words 528..559, 624..655)
      simp only [h1, ite_true]
      rw [← hkb i h1, dmemUnmaskedByte_word, dmemUnmaskedByte_word,
          hdm9_eq _ (by unfold word_msg_s0; omega), hdm9_eq _ (by unfold word_msg_s1; omega),
          hdm6 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
          hdm6 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)),
          hdm5,
          hdm4 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
          hdm4 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)),
          hdm3, dmemWriteWord_ne _ _ _ _ (by unfold word_msg_s0; omega),
          dmemWriteWord_ne _ _ _ _ (by unfold word_msg_s0 word_msg_s1; omega),
          hdm2_out _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
          hdm2_out _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm1]
    · by_cases h2 : i < 176
      · -- Inner digest bytes 128..175 (words 560..571, 656..667)
        simp only [h1, h2, ite_false, ite_true]
        rw [← hbytes2.1, dmemUnmaskedBytes_getD _ _ _ _ _ (by omega), dmemUnmaskedByte_word, dmemUnmaskedByte_word]
        have hw0 : word_msg_s0 + i / 4 = word_msg_s0 + 32 + (i - 128) / 4 := by omega
        have hw1 : word_msg_s1 + i / 4 = word_msg_s1 + 32 + (i - 128) / 4 := by omega
        have hm : i % 4 = (i - 128) % 4 := by omega
        rw [hw0, hw1, hm, hdm9_eq _ (by unfold word_msg_s0; omega), hdm9_eq _ (by unfold word_msg_s1; omega),
            hdm6 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
            hdm6 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)),
            hdm5,
            hdm4 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
            hdm4 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)),
            hdm3, dmemWriteWord_ne _ _ _ _ (by omega),
            dmemWriteWord_ne _ _ _ _ (by unfold word_msg_s0 word_msg_s1; omega)]
      · by_cases h3 : i < 192
        · -- Bytes 176..191: word 44 has 0x80 XORed at byte 176; words 45..47 are masked zero!
          have h176_lt : i < 252 := by omega
          rw [dmemUnmaskedByte_word, hdm9_eq _ (by unfold word_msg_s0; omega), hdm9_eq _ (by unfold word_msg_s1; omega),
              hdm6 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
              hdm6 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)),
              hdm5,
              hdm4 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
              hdm4 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)),
              hdm3, dmemWriteWord_ne s2.dmem (word_msg_s0 + 44) (word_msg_s1 + i / 4) _ (by unfold word_msg_s0 word_msg_s1; omega)]
          have hz_i := hbytes2.2 (i - 128) (by omega) (by omega)
          rw [dmemUnmaskedByte_word] at hz_i
          have hw0 : word_msg_s0 + i / 4 = word_msg_s0 + 32 + (i - 128) / 4 := by omega
          have hw1 : word_msg_s1 + i / 4 = word_msg_s1 + 32 + (i - 128) / 4 := by omega
          have hm : i % 4 = (i - 128) % 4 := by omega
          by_cases h180 : i < 180
          · have h44 : word_msg_s0 + i / 4 = word_msg_s0 + 44 := by omega
            rw [h44, dmemWriteWord, show (if word_msg_s0 + 44 = word_msg_s0 + 44 then s2.dmem (word_msg_s0 + 44) ^^^ 0x80#32 else s2.dmem (word_msg_s0 + 44)) = s2.dmem (word_msg_s0 + 44) ^^^ 0x80#32 by simp, ← h44]
            rw [xor_80_comm, ← truncate8_shr_xor _ _ (i % 4) (by omega), hw0, hw1, hm, hz_i, BitVec.zero_xor]
            have hpad0 := hmac_pad_word_bytes_0 ((i - 128) % 4) (by omega)
            rw [hpad0]
            by_cases heq176 : i = 176
            · subst heq176; simp
            · have hm_ne : (i - 128) % 4 ≠ 0 := by omega
              simp [h1, h2, heq176, h176_lt, hm_ne]
          · have hne44 : word_msg_s0 + i / 4 ≠ word_msg_s0 + 44 := by omega
            have hne176 : i ≠ 176 := by omega
            rw [dmemWriteWord_ne s2.dmem (word_msg_s0 + 44) (word_msg_s0 + i / 4) _ hne44, hw0, hw1, hm, hz_i]
            simp [h1, h2, hne176, h176_lt]
        · by_cases h4 : i < 224
          · -- Bytes 192..223: WDR2 (all zeros)
            have hne176 : i ≠ 176 := by omega
            have hlt252 : i < 252 := by omega
            simp only [h1, h2, hne176, hlt252, ite_false, ite_true]
            have hshift : dmemUnmaskedByte s9.dmem word_msg_s0 word_msg_s1 i =
                dmemUnmaskedByte s9.dmem (word_msg_s0 + 48) (word_msg_s1 + 48) (i - 192) := by
              unfold dmemUnmaskedByte
              rw [show 4 * word_msg_s0 + i = 4 * (word_msg_s0 + 48) + (i - 192) by omega,
                  show 4 * word_msg_s1 + i = 4 * (word_msg_s1 + 48) + (i - 192) by omega]
            rw [hshift, dmemUnmaskedByte_of_wdr _ _ _ _ (by omega)]
            have hr0 : dmemReadWdr s9.dmem (word_msg_s0 + 48) = dmemReadWdr s4.dmem (word_msg_s0 + 48) :=
              dmemReadWdr_congr _ (fun j hj => by
                rw [hdm9_eq _ (by unfold word_msg_s0; omega),
                    hdm6 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)), hdm5])
            have hr1 : dmemReadWdr s9.dmem (word_msg_s1 + 48) = dmemReadWdr s4.dmem (word_msg_s1 + 48) :=
              dmemReadWdr_congr _ (fun j hj => by
                rw [hdm9_eq _ (by unfold word_msg_s1; omega),
                    hdm6 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm5])
            have hwdr2 : dmemReadWdr s3.dmem word_hmac384_outer_pad_wdr2 = 0#256 := by
              have hdata3 : DataIntact384 s3.dmem := fun k hk => by
                rw [hdm3, dmemWriteWord_ne _ _ _ _ (by unfold word_msg_s0; omega),
                    hdm2_out k (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm1]
                exact hdata k hk
              exact dataIntact384_outer_pad_wdr2 hdata3
            rw [hr0, hr1, hxor4, hwdr2]
            have hz : ∀ k : Fin 32, ((getLane32 0#256 (k.val / 4)) >>> ((k.val % 4) * 8)).truncate 8 = 0#8 := by decide
            exact hz ⟨i - 192, by omega⟩
          · -- Bytes 224..255: WDR3 (zeros + BE bitlen 1408)
            have hne176 : i ≠ 176 := by omega
            simp only [h1, h2, hne176, ite_false]
            have hshift : dmemUnmaskedByte s9.dmem word_msg_s0 word_msg_s1 i =
                dmemUnmaskedByte s9.dmem (word_msg_s0 + 56) (word_msg_s1 + 56) (i - 224) := by
              unfold dmemUnmaskedByte
              rw [show 4 * word_msg_s0 + i = 4 * (word_msg_s0 + 56) + (i - 224) by omega,
                  show 4 * word_msg_s1 + i = 4 * (word_msg_s1 + 56) + (i - 224) by omega]
            rw [hshift, dmemUnmaskedByte_of_wdr _ _ _ _ (by omega)]
            have hr0 : dmemReadWdr s9.dmem (word_msg_s0 + 56) = dmemReadWdr s6.dmem (word_msg_s0 + 56) :=
              dmemReadWdr_congr _ (fun j hj => hdm9_eq _ (by unfold word_msg_s0; omega))
            have hr1 : dmemReadWdr s9.dmem (word_msg_s1 + 56) = dmemReadWdr s6.dmem (word_msg_s1 + 56) :=
              dmemReadWdr_congr _ (fun j hj => hdm9_eq _ (by unfold word_msg_s1; omega))
            have hwdr3 : dmemReadWdr s5.dmem word_hmac384_outer_pad_wdr3 =
                packLanes32 0#32 0#32 0#32 0#32 0#32 0#32 0#32 0x80050000#32 := by
              have hdata5 : DataIntact384 s5.dmem := fun k hk => by
                rw [hdm5, hdm4 k (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)),
                    hdm3, dmemWriteWord_ne _ _ _ _ (by unfold word_msg_s0; omega),
                    hdm2_out k (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm1]
                exact hdata k hk
              exact dataIntact384_outer_pad_wdr3 hdata5
            rw [hr0, hr1, hxor6, hwdr3]
            have hpad3 := hmac384_outer_pad_wdr3_bytes (i - 224) (by omega)
            dsimp only at hpad3
            rw [hpad3]
            by_cases hlt252 : i < 252
            · simp [hlt252, show i - 224 < 28 by omega]
            · simp only [hlt252, show ¬(i - 224 < 28) by omega, ite_false]
              rw [show i - 224 - 28 = i - (2 * 128 - 4) by omega]
  refine ⟨7 + 170 + 15 + 14 + 1 + 14 + 1 + 36 + 6 + (27 + 2 * 49271), ?_⟩
  dsimp only
  rw [runN_add (a := 7 + 170 + 15 + 14 + 1 + 14 + 1 + 36 + 6),
      runN_add (a := 7 + 170 + 15 + 14 + 1 + 14 + 1 + 36),
      runN_add (a := 7 + 170 + 15 + 14 + 1 + 14 + 1),
      runN_add (a := 7 + 170 + 15 + 14 + 1 + 14),
      runN_add (a := 7 + 170 + 15 + 14 + 1),
      runN_add (a := 7 + 170 + 15 + 14),
      runN_add (a := 7 + 170 + 15),
      runN_add (a := 7 + 170),
      runN_add (a := 7), hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hsS]
  refine ⟨hpcS, hhS, hfS, hcsS, by rw [hlsS, hls9], ?_, ?_, ?_, ?_,
          fun r hr => by rw [hgS r hr, hg9 r hr]⟩
  · exact fun i hi => by rw [hdmS_out i (Or.inl (by omega))]; exact hdata9 i hi
  · rw [hefghS, hblk_eq]
  · rw [habcdS, hblk_eq]
  · intro w hw
    rw [hdmS_out w (by omega), hdm9, hdm8 w (by omega), hdm7,
        hdm6 w (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega), hdm5,
        hdm4 w (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega), hdm3,
        dmemWriteWord_ne _ _ _ _ (by unfold word_msg_s0; omega),
        hdm2_out w (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega), hdm1]

end OtbnHkdf384.HmacProof
