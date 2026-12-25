-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  End-to-end machine-checked correctness proof of OpenTitan's masked
  HKDF-SHA256 OTBN application (`run_hkdf_sha256.s` + `hkdf_sha256_masked.s`
  + `sha256_masked.s`) against FIPS 180-4 / RFC 2104 / RFC 5869 (`OtbnHkdf.Spec`).

  Top-level theorem: `main_hkdf_sha256_correct`
    For ALL 64-byte salts, ALL boolean-shared IKM (`0 ≤ ikmLen ≤ 96`),
    ALL unmasked info (`0 ≤ infoLen ≤ 86`), ALL `1 ≤ numBlocks ≤ 8`, and
    ALL arbitrary URND and MAI randomness oracle streams `o : Oracles`,
    running `hkdfProg` from `pc_main = 0` terminates cleanly at `ecall`
    (`halted = true`, `faulted = false` — passing both `w9 == w10` and `INSN_CNT`
    FI checks on every SHA-256 invocation) with:
      1. `dmemUnmaskedBytes s'.dmem word_prk_s0 word_prk_s1 32 = hkdfExtract salt ikm`
      2. `dmemUnmaskedBytes s'.dmem word_okm_s0 word_okm_s1 (32 * numBlocks) = hkdfExpandBlocks (hkdfExtract salt ikm) info numBlocks`
-/
import OtbnHkdf.Spec
import OtbnHkdf.OtbnISA
import OtbnHkdf.Program
import OtbnHkdf.Lemmas
import OtbnHkdf.SymExec
import OtbnHkdf.SymExecExtra
import OtbnHkdf.Sha256BlockProof
import OtbnHkdf.HkdfSubroutines
import OtbnHkdf.HmacProof

namespace OtbnHkdf.HkdfProof
open OtbnHkdf.ISA
open OtbnHkdf.Program
open OtbnHkdf.Spec hiding Word32
open OtbnHkdf.Lemmas
open OtbnHkdf.SymExec
open OtbnHkdf.SymExec.StepRules
open OtbnHkdf.Sha256BlockProof
open OtbnHkdf.HkdfSubroutines
open OtbnHkdf.HmacProof

private theorem mem_of_sub {α : Type} [DecidableEq α] {a b : List α} {x : α}
    (h : a.all (fun y => y ∈ b) = true) (hx : x ∈ a) : x ∈ b := by
  have := List.all_eq_true.mp h x hx
  simpa using this


-- ============================================================================
-- 0. Key-block & RFC 2104 / RFC 5869 algebraic helpers
-- ============================================================================

theorem padKey64_of_len64 (k : List Byte) (hk : k.length = 64) :
    padKey64 k = k := by
  unfold padKey64
  simp [hk]

theorem padKey64_of_len32 (k : List Byte) (hk : k.length = 32) :
    padKey64 k = k ++ List.replicate 32 0x00#8 := by
  unfold padKey64
  simp [hk]

theorem xorByteList_length (a : List Byte) (b : Byte) :
    (xorByteList a b).length = a.length := by
  simp [xorByteList]

theorem xorByteList_getD (a : List Byte) (b : Byte) (i : Nat) (hi : i < a.length) :
    (xorByteList a b).getD i 0#8 = a.getD i 0#8 ^^^ b := by
  simp [xorByteList, List.getD_eq_getElem?_getD, hi]

theorem salt_keyBlock_ipad (dm dm0 : Dmem) (hdata : DataIntact dm0)
    (h0 : dmemReadWdr dm word_msg_s0 ^^^ dmemReadWdr dm word_msg_s1 =
          dmemReadWdr dm0 word_salt ^^^ dmemReadWdr dm0 word_ipad_const)
    (h1 : dmemReadWdr dm (word_msg_s0 + 8) ^^^ dmemReadWdr dm (word_msg_s1 + 8) =
          dmemReadWdr dm0 (word_salt + 8) ^^^ dmemReadWdr dm0 word_ipad_const) :
    ∀ i, i < 64 →
      dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
        (xorByteList (padKey64 (dmemReadBytes dm0 (4 * word_salt) 64)) 0x36#8).getD i 0#8 := by
  intro i hi
  have hlen : (dmemReadBytes dm0 (4 * word_salt) 64).length = 64 := dmemReadBytes_length _ _ _
  rw [padKey64_of_len64 _ hlen, xorByteList_getD _ _ i (by omega), dmemReadBytes_getD _ _ _ i hi]
  rw [dataIntact_ipad_const hdata] at h0 h1
  by_cases h32 : i < 32
  · rw [dmemUnmaskedByte_of_wdr dm word_msg_s0 word_msg_s1 i h32, h0, getLane32_xor,
        getLane32_dmemReadWdr dm0 word_salt (i / 4) (by omega), dmemGetByte_word]
    have hl : getLane32 (packLanes32 0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32
                0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32) (i / 4) = 0x36363636#32 := by
      have hall : ∀ k : Fin 8, getLane32 (packLanes32 0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32
                0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32) k.val = 0x36363636#32 := by decide
      exact hall ⟨i / 4, by omega⟩
    rw [hl, byte_xor_ipad_const _ (i % 4) (by omega)]
  · have hbyte : dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
        dmemUnmaskedByte dm (word_msg_s0 + 8) (word_msg_s1 + 8) (i - 32) := by
      rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word]
      have ha : word_msg_s0 + i / 4 = word_msg_s0 + 8 + (i - 32) / 4 := by omega
      have hb : word_msg_s1 + i / 4 = word_msg_s1 + 8 + (i - 32) / 4 := by omega
      have hc : i % 4 = (i - 32) % 4 := by omega
      rw [ha, hb, hc]
    rw [hbyte, dmemUnmaskedByte_of_wdr dm (word_msg_s0 + 8) (word_msg_s1 + 8) (i - 32) (by omega), h1,
        getLane32_xor, getLane32_dmemReadWdr dm0 (word_salt + 8) ((i - 32) / 4) (by omega), dmemGetByte_word]
    have hl : getLane32 (packLanes32 0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32
                0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32) ((i - 32) / 4) = 0x36363636#32 := by
      have hall : ∀ k : Fin 8, getLane32 (packLanes32 0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32
                0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32) k.val = 0x36363636#32 := by decide
      exact hall ⟨(i - 32) / 4, by omega⟩
    rw [hl, byte_xor_ipad_const _ ((i - 32) % 4) (by omega)]
    have ha : word_salt + 8 + (i - 32) / 4 = word_salt + i / 4 := by omega
    have hb : (i - 32) % 4 = i % 4 := by omega
    rw [ha, hb]

theorem salt_keyBlock_opad (dm dm0 : Dmem) (hdata : DataIntact dm0)
    (h0 : dmemReadWdr dm word_msg_s0 ^^^ dmemReadWdr dm word_msg_s1 =
          dmemReadWdr dm0 word_salt ^^^ dmemReadWdr dm0 word_opad_const)
    (h1 : dmemReadWdr dm (word_msg_s0 + 8) ^^^ dmemReadWdr dm (word_msg_s1 + 8) =
          dmemReadWdr dm0 (word_salt + 8) ^^^ dmemReadWdr dm0 word_opad_const) :
    ∀ i, i < 64 →
      dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
        (xorByteList (padKey64 (dmemReadBytes dm0 (4 * word_salt) 64)) 0x5c#8).getD i 0#8 := by
  intro i hi
  have hlen : (dmemReadBytes dm0 (4 * word_salt) 64).length = 64 := dmemReadBytes_length _ _ _
  rw [padKey64_of_len64 _ hlen, xorByteList_getD _ _ i (by omega), dmemReadBytes_getD _ _ _ i hi]
  rw [dataIntact_opad_const hdata] at h0 h1
  by_cases h32 : i < 32
  · rw [dmemUnmaskedByte_of_wdr dm word_msg_s0 word_msg_s1 i h32, h0, getLane32_xor,
        getLane32_dmemReadWdr dm0 word_salt (i / 4) (by omega), dmemGetByte_word]
    have hl : getLane32 (packLanes32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32
                0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32) (i / 4) = 0x5c5c5c5c#32 := by
      have hall : ∀ k : Fin 8, getLane32 (packLanes32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32
                0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32) k.val = 0x5c5c5c5c#32 := by decide
      exact hall ⟨i / 4, by omega⟩
    rw [hl, byte_xor_opad_const _ (i % 4) (by omega)]
  · have hbyte : dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
        dmemUnmaskedByte dm (word_msg_s0 + 8) (word_msg_s1 + 8) (i - 32) := by
      rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word]
      have ha : word_msg_s0 + i / 4 = word_msg_s0 + 8 + (i - 32) / 4 := by omega
      have hb : word_msg_s1 + i / 4 = word_msg_s1 + 8 + (i - 32) / 4 := by omega
      have hc : i % 4 = (i - 32) % 4 := by omega
      rw [ha, hb, hc]
    rw [hbyte, dmemUnmaskedByte_of_wdr dm (word_msg_s0 + 8) (word_msg_s1 + 8) (i - 32) (by omega), h1,
        getLane32_xor, getLane32_dmemReadWdr dm0 (word_salt + 8) ((i - 32) / 4) (by omega), dmemGetByte_word]
    have hl : getLane32 (packLanes32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32
                0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32) ((i - 32) / 4) = 0x5c5c5c5c#32 := by
      have hall : ∀ k : Fin 8, getLane32 (packLanes32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32
                0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32) k.val = 0x5c5c5c5c#32 := by decide
      exact hall ⟨(i - 32) / 4, by omega⟩
    rw [hl, byte_xor_opad_const _ ((i - 32) % 4) (by omega)]
    have ha : word_salt + 8 + (i - 32) / 4 = word_salt + i / 4 := by omega
    have hb : (i - 32) % 4 = i % 4 := by omega
    rw [ha, hb]

theorem prk_keyBlock_ipad (dm dm0 : Dmem) (hdata : DataIntact dm0)
    (h0 : dmemReadWdr dm word_msg_s0 ^^^ dmemReadWdr dm word_msg_s1 =
          dmemReadWdr dm0 word_prk_s0 ^^^ dmemReadWdr dm0 word_prk_s1 ^^^ dmemReadWdr dm0 word_ipad_const)
    (h1 : dmemReadWdr dm (word_msg_s0 + 8) ^^^ dmemReadWdr dm (word_msg_s1 + 8) =
          dmemReadWdr dm0 word_ipad_const) :
    ∀ i, i < 64 →
      dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
        (xorByteList (padKey64 (dmemUnmaskedBytes dm0 word_prk_s0 word_prk_s1 32)) 0x36#8).getD i 0#8 := by
  intro i hi
  have hlen : (dmemUnmaskedBytes dm0 word_prk_s0 word_prk_s1 32).length = 32 := dmemUnmaskedBytes_length _ _ _ _
  rw [padKey64_of_len32 _ hlen, xorByteList_getD _ _ i (by simp [hlen]; omega)]
  rw [dataIntact_ipad_const hdata] at h0 h1
  have hget_app : ∀ (a b : List Byte) (idx : Nat),
      (a ++ b).getD idx 0#8 = if idx < a.length then a.getD idx 0#8 else b.getD (idx - a.length) 0#8 := by
    intro a b idx; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
  rw [hget_app, hlen]
  by_cases h32 : i < 32
  · simp only [h32, ite_true]
    rw [dmemUnmaskedBytes_getD _ _ _ _ _ h32, dmemUnmaskedByte_of_wdr dm word_msg_s0 word_msg_s1 i h32, h0,
        dmemUnmaskedByte_of_wdr dm0 word_prk_s0 word_prk_s1 i h32, getLane32_xor]
    have hl : getLane32 (packLanes32 0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32
                0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32) (i / 4) = 0x36363636#32 := by
      have hall : ∀ k : Fin 8, getLane32 (packLanes32 0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32
                0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32) k.val = 0x36363636#32 := by decide
      exact hall ⟨i / 4, by omega⟩
    rw [hl, byte_xor_ipad_const _ (i % 4) (by omega)]
  · simp only [h32, ite_false]
    have hrep : (List.replicate 32 0x00#8).getD (i - 32) 0#8 = 0#8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_replicate]; omega), Option.getD_some, List.getElem_replicate]
    rw [hrep, BitVec.zero_xor]
    have hbyte : dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
        dmemUnmaskedByte dm (word_msg_s0 + 8) (word_msg_s1 + 8) (i - 32) := by
      rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word]
      have ha : word_msg_s0 + i / 4 = word_msg_s0 + 8 + (i - 32) / 4 := by omega
      have hb : word_msg_s1 + i / 4 = word_msg_s1 + 8 + (i - 32) / 4 := by omega
      have hc : i % 4 = (i - 32) % 4 := by omega
      rw [ha, hb, hc]
    rw [hbyte, dmemUnmaskedByte_of_wdr dm (word_msg_s0 + 8) (word_msg_s1 + 8) (i - 32) (by omega), h1]
    have hl : getLane32 (packLanes32 0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32
                0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32) ((i - 32) / 4) = 0x36363636#32 := by
      have hall : ∀ k : Fin 8, getLane32 (packLanes32 0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32
                0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32) k.val = 0x36363636#32 := by decide
      exact hall ⟨(i - 32) / 4, by omega⟩
    rw [hl, byte_of_ipad_const ((i - 32) % 4) (by omega)]

theorem prk_keyBlock_opad (dm dm0 : Dmem) (hdata : DataIntact dm0)
    (h0 : dmemReadWdr dm word_msg_s0 ^^^ dmemReadWdr dm word_msg_s1 =
          dmemReadWdr dm0 word_prk_s0 ^^^ dmemReadWdr dm0 word_prk_s1 ^^^ dmemReadWdr dm0 word_opad_const)
    (h1 : dmemReadWdr dm (word_msg_s0 + 8) ^^^ dmemReadWdr dm (word_msg_s1 + 8) =
          dmemReadWdr dm0 word_opad_const) :
    ∀ i, i < 64 →
      dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
        (xorByteList (padKey64 (dmemUnmaskedBytes dm0 word_prk_s0 word_prk_s1 32)) 0x5c#8).getD i 0#8 := by
  intro i hi
  have hlen : (dmemUnmaskedBytes dm0 word_prk_s0 word_prk_s1 32).length = 32 := dmemUnmaskedBytes_length _ _ _ _
  rw [padKey64_of_len32 _ hlen, xorByteList_getD _ _ i (by simp [hlen]; omega)]
  rw [dataIntact_opad_const hdata] at h0 h1
  have hget_app : ∀ (a b : List Byte) (idx : Nat),
      (a ++ b).getD idx 0#8 = if idx < a.length then a.getD idx 0#8 else b.getD (idx - a.length) 0#8 := by
    intro a b idx; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
  rw [hget_app, hlen]
  by_cases h32 : i < 32
  · simp only [h32, ite_true]
    rw [dmemUnmaskedBytes_getD _ _ _ _ _ h32, dmemUnmaskedByte_of_wdr dm word_msg_s0 word_msg_s1 i h32, h0,
        dmemUnmaskedByte_of_wdr dm0 word_prk_s0 word_prk_s1 i h32, getLane32_xor]
    have hl : getLane32 (packLanes32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32
                0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32) (i / 4) = 0x5c5c5c5c#32 := by
      have hall : ∀ k : Fin 8, getLane32 (packLanes32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32
                0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32) k.val = 0x5c5c5c5c#32 := by decide
      exact hall ⟨i / 4, by omega⟩
    rw [hl, byte_xor_opad_const _ (i % 4) (by omega)]
  · simp only [h32, ite_false]
    have hrep : (List.replicate 32 0x00#8).getD (i - 32) 0#8 = 0#8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_replicate]; omega), Option.getD_some, List.getElem_replicate]
    rw [hrep, BitVec.zero_xor]
    have hbyte : dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
        dmemUnmaskedByte dm (word_msg_s0 + 8) (word_msg_s1 + 8) (i - 32) := by
      rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word]
      have ha : word_msg_s0 + i / 4 = word_msg_s0 + 8 + (i - 32) / 4 := by omega
      have hb : word_msg_s1 + i / 4 = word_msg_s1 + 8 + (i - 32) / 4 := by omega
      have hc : i % 4 = (i - 32) % 4 := by omega
      rw [ha, hb, hc]
    rw [hbyte, dmemUnmaskedByte_of_wdr dm (word_msg_s0 + 8) (word_msg_s1 + 8) (i - 32) (by omega), h1]
    have hl : getLane32 (packLanes32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32
                0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32) ((i - 32) / 4) = 0x5c5c5c5c#32 := by
      have hall : ∀ k : Fin 8, getLane32 (packLanes32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32
                0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32) k.val = 0x5c5c5c5c#32 := by decide
      exact hall ⟨(i - 32) / 4, by omega⟩
    rw [hl, byte_of_opad_const ((i - 32) % 4) (by omega)]

theorem sha256_outer_eq_hmac (key msg : List Byte) (hk : key.length = 64 ∨ key.length = 32) :
    let k0 := padKey64 key
    let innerPad := sha256Pad (xorByteList k0 0x36#8 ++ msg)
    let innerSt := sha256Blocks initShaState innerPad (innerPad.length / 64)
    let outerPad := sha256Pad (xorByteList k0 0x5c#8 ++ shaStateToBeBytes innerSt)
    shaStateToBeBytes (sha256Blocks initShaState outerPad 2) = hmacSha256 key msg := by
  unfold hmacSha256 sha256
  dsimp only
  have hk0 : (padKey64 key).length = 64 := by
    rcases hk with h64 | h32
    · rw [padKey64_of_len64 _ h64]; exact h64
    · rw [padKey64_of_len32 _ h32]; simp [h32]
  have hopad : (xorByteList (padKey64 key) 0x5c#8).length = 64 := by
    rw [xorByteList_length, hk0]
  have hdig : (shaStateToBeBytes (sha256Blocks initShaState
      (sha256Pad (xorByteList (padKey64 key) 0x36#8 ++ msg))
      ((sha256Pad (xorByteList (padKey64 key) 0x36#8 ++ msg)).length / 64))).length = 32 := by
    simp [shaStateToBeBytes, word32ToBeBytes]
  have hlen := sha256Pad_key64_len (xorByteList (padKey64 key) 0x5c#8) _ hopad (by rw [hdig]; decide)
  rw [hdig] at hlen
  have hdiv : (sha256Pad (xorByteList (padKey64 key) 0x5c#8 ++
      shaStateToBeBytes (sha256Blocks initShaState (sha256Pad (xorByteList (padKey64 key) 0x36#8 ++ msg))
        ((sha256Pad (xorByteList (padKey64 key) 0x36#8 ++ msg)).length / 64)))).length / 64 = 2 := by
    rw [hlen]; decide
  rw [hdiv]

-- ============================================================================
-- 1. `hkdf_extract_sha256_masked` (pc 5..32)
-- ============================================================================

private theorem extract_remask_step (o : Oracles) (s : State) (k idx : Nat) (rest : List LoopFrame)
    (hk : 1 ≤ k) (hidx : idx < 3)
    (hpc : s.pc = 15) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 15, endPc := 16, itersLeft := k } :: rest)
    (hw22 : s.wregs 22 = 0#256)
    (hx8 : s.gprs 8 = BitVec.ofNat 32 (4 * (word_ikm_s0 + 8 * idx)))
    (hx9 : s.gprs 9 = BitVec.ofNat 32 (4 * (word_ikm_s1 + 8 * idx)))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * idx)))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + 8 * idx))) :
    let s' := runN hkdfProg o 18 s
    s'.pc = (if k > 1 then 15 else 17) ∧
    s'.loopStack = (if k > 1 then { startPc := 15, endPc := 16, itersLeft := k - 1 } :: rest else rest) ∧
    s'.halted = false ∧ s'.faulted = false ∧ s'.callStack = s.callStack ∧
    s'.wregs 22 = 0#256 ∧
    dmemReadWdr s'.dmem (word_hmac_msg_s0 + 8 * idx) ^^^ dmemReadWdr s'.dmem (word_hmac_msg_s1 + 8 * idx) =
      dmemReadWdr s.dmem (word_ikm_s0 + 8 * idx) ^^^ dmemReadWdr s.dmem (word_ikm_s1 + 8 * idx) ∧
    (∀ w, (w < word_hmac_msg_s0 + 8 * idx ∨ word_hmac_msg_s0 + 8 * idx + 8 ≤ w) →
          (w < word_hmac_msg_s1 + 8 * idx ∨ word_hmac_msg_s1 + 8 * idx + 8 ≤ w) → s'.dmem w = s.dmem w) ∧
    s'.gprs 8 = BitVec.ofNat 32 (4 * (word_ikm_s0 + 8 * (idx + 1))) ∧
    s'.gprs 9 = BitVec.ofNat 32 (4 * (word_ikm_s1 + 8 * (idx + 1))) ∧
    s'.gprs 10 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * (idx + 1))) ∧
    s'.gprs 11 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + 8 * (idx + 1))) := by
  dsimp only
  rw [show (18 : Nat) = 1 + 16 + 1 from rfl, runN_add (a := 1 + 16), runN_add (a := 1)]
  have h1 :
      let s1 := runN hkdfProg o 1 s
      s1.pc = pc_remask_shared_wdr ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 16 :: s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.wregs = s.wregs ∧ s1.gprs = s.gprs := by
    dsimp only
    have hne : LoopEndNe s.loopStack s.pc := by rw [hls, hpc]; simp [LoopEndNe]
    rw [runN_succ, step_jal_call hh hf (by rw [hpc]; exact hkdfProg_15) (by rw [hpc]; decide) hne]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, by rw [hpc], rfl, rfl, rfl, rfl⟩
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hw1, hg1⟩
  have h2 := remask_shared_wdr_spec o _ (word_ikm_s0 + 8 * idx) (word_ikm_s1 + 8 * idx)
    (word_hmac_msg_s0 + 8 * idx) (word_hmac_msg_s1 + 8 * idx) 16 s.callStack
    (by unfold word_ikm_s0; omega) (by unfold word_ikm_s1; omega)
    (by unfold word_hmac_msg_s0; omega) (by unfold word_hmac_msg_s1; omega)
    (Or.inr (by unfold word_ikm_s1 word_hmac_msg_s0; omega))
    (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega))
    hpc1 hh1 hf1 hcs1 (by decide) (by rw [hls1, hls]; simp [LoopEndOutside])
    (by rw [hg1, hx8]) (by rw [hg1, hx9]) (by rw [hg1, hx10]) (by rw [hg1, hx11])
  dsimp only at h2
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hw22_2, hxor2, hdm2, hx8_2, hx9_2, hx10_2, hx11_2, _hg2⟩
  have hls2' : (runN hkdfProg o 16 (runN hkdfProg o 1 s)).loopStack =
      { startPc := 15, endPc := 16, itersLeft := k } :: rest := by rw [hls2, hls1, hls]
  by_cases hgt : k > 1
  · rw [runN_succ, step_nop_loopEnd_gt1 hh2 hf2 (by rw [hpc2]; exact hkdfProg_16) hls2' hpc2 hgt]
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [hgt], by simp [hgt], rfl, rfl, hcs2, by rw [hw22_2, hw1, hw22], ?_,
            fun w hw0 hw1 => by rw [hdm2 w hw0 hw1, hdm1],
            by rw [hx8_2]; congr 1, by rw [hx9_2]; congr 1,
            by rw [hx10_2]; congr 1, by rw [hx11_2]; congr 1⟩
    rw [hxor2, hdm1, hw1, hw22, BitVec.xor_zero]
  · have heq : k = 1 := by omega
    rw [runN_succ, step_nop_loopEnd_eq1 hh2 hf2 (by rw [hpc2]; exact hkdfProg_16) hls2' hpc2 heq]
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [hgt, hpc2], by simp [hgt], rfl, rfl, hcs2, by rw [hw22_2, hw1, hw22], ?_,
            fun w hw0 hw1 => by rw [hdm2 w hw0 hw1, hdm1],
            by rw [hx8_2]; congr 1, by rw [hx9_2]; congr 1,
            by rw [hx10_2]; congr 1, by rw [hx11_2]; congr 1⟩
    rw [hxor2, hdm1, hw1, hw22, BitVec.xor_zero]

theorem hkdf_extract_sha256_masked_spec (o : Oracles) (s : State)
    (ikmLen retPc : Nat) (cs : List Nat)
    (hikm : ikmLen ≤ 96)
    (hdata : DataIntact s.dmem)
    (hpc : s.pc = pc_hkdf_extract_sha256_masked)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 5 648)
    (hikm_len : s.dmem word_ikm_len = BitVec.ofNat 32 ikmLen) :
    ∃ n : Nat,
      let s' := runN hkdfProg o n s
      let salt := dmemReadBytes s.dmem (4 * word_salt) 64
      let ikm := dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen
      s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
      DataIntact s'.dmem ∧
      dmemUnmaskedBytes s'.dmem word_prk_s0 word_prk_s1 32 = hkdfExtract salt ikm ∧
      (∀ w, (w < 192 ∨ 208 ≤ w) → (w < 336 ∨ 448 ≤ w) → (w < 456 ∨ 520 ≤ w) → s'.dmem w = s.dmem w) := by
  change s.pc = 5 at hpc
  have hls_sub : ∀ a b, 5 ≤ a → b ≤ 648 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  -- 5..14 (10 insns)
  have h1 :
      let s1 := runN hkdfProg o 10 s
      s1.pc = 15 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = retPc :: cs ∧
      s1.loopStack = { startPc := 15, endPc := 16, itersLeft := 3 } :: s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.wregs 22 = 0#256 ∧
      s1.gprs 8 = BitVec.ofNat 32 (4 * (word_ikm_s0 + 8 * 0)) ∧
      s1.gprs 9 = BitVec.ofNat 32 (4 * (word_ikm_s1 + 8 * 0)) ∧
      s1.gprs 10 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * 0)) ∧
      s1.gprs 11 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + 8 * 0)) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdfProg_5)
          (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_6)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_7)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_8)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_9)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_10)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_11)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_12)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    sstep step_bnXor hkdfProg_13 hls
    rw [runN_succ, step_loopi (hp := hkdfProg_14)]
    rotate_left; rfl; rfl; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)); decide
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, hcs, rfl, rfl, by simp [setW],
           by simp [setX]; decide, by simp [setX]; decide,
           by simp [setX]; decide, by simp [setX]; decide⟩
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hw22_1, hx8_1, hx9_1, hx10_1, hx11_1⟩
  -- 3 iterations of `loopi 3, 2` (18 * 3 = 54 insns) -> pc 17
  have hr1 := extract_remask_step o _ 3 0 s.loopStack (by omega) (by omega) hpc1 hh1 hf1 hls1 hw22_1 hx8_1 hx9_1 hx10_1 hx11_1
  dsimp only at hr1; rcases hr1 with ⟨hpcr1, hlsr1, hhr1, hfr1, hcsr1, hw22r1, hxorr1, hdmr1, hx8r1, hx9r1, hx10r1, hx11r1⟩
  have hr2 := extract_remask_step o _ 2 1 s.loopStack (by omega) (by omega) (by simpa using hpcr1) hhr1 hfr1 (by simpa using hlsr1) hw22r1 hx8r1 hx9r1 hx10r1 hx11r1
  dsimp only at hr2; rcases hr2 with ⟨hpcr2, hlsr2, hhr2, hfr2, hcsr2, hw22r2, hxorr2, hdmr2, hx8r2, hx9r2, hx10r2, hx11r2⟩
  have hr3 := extract_remask_step o _ 1 2 s.loopStack (by omega) (by omega) (by simpa using hpcr2) hhr2 hfr2 (by simpa using hlsr2) hw22r2 hx8r2 hx9r2 hx10r2 hx11r2
  dsimp only at hr3; rcases hr3 with ⟨hpcr3, hlsr3, hhr3, hfr3, hcsr3, _hw22r3, hxorr3, hdmr3, _, _, _, _⟩
  rcases (⟨runN hkdfProg o 18 (runN hkdfProg o 18 (runN hkdfProg o 18 (runN hkdfProg o 10 s))), rfl⟩ : ∃ x, runN hkdfProg o 18 (runN hkdfProg o 18 (runN hkdfProg o 18 (runN hkdfProg o 10 s))) = x) with ⟨sR, hsR⟩
  rw [hsR] at hpcr3 hhr3 hfr3 hcsr3 hlsr3 hxorr3 hdmr3
  have hpcR : sR.pc = 17 := by simpa using hpcr3
  have hlsR : sR.loopStack = s.loopStack := by simpa using hlsr3
  have hcsR : sR.callStack = retPc :: cs := by rw [hcsr3, hcsr2, hcsr1, hcs1]
  have hdmR_out : ∀ w, (w < 456 ∨ 520 ≤ w) → sR.dmem w = s.dmem w := by
    intro w hw
    rw [hdmr3 w (by unfold word_hmac_msg_s0; omega) (by unfold word_hmac_msg_s1; omega),
        hdmr2 w (by unfold word_hmac_msg_s0; omega) (by unfold word_hmac_msg_s1; omega),
        hdmr1 w (by unfold word_hmac_msg_s0; omega) (by unfold word_hmac_msg_s1; omega), hdm1]
  have hdataR : DataIntact sR.dmem := fun i hi => by rw [hdmR_out i (Or.inl (by omega))]; exact hdata i hi
  have hikmR : dmemUnmaskedBytes sR.dmem word_hmac_msg_s0 word_hmac_msg_s1 ikmLen =
      dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen := by
    unfold dmemUnmaskedBytes
    apply List.map_congr_left
    intro i hi; rw [List.mem_range] at hi
    by_cases h0 : i < 32
    · rw [dmemUnmaskedByte_of_wdr sR.dmem word_hmac_msg_s0 word_hmac_msg_s1 i h0,
          dmemUnmaskedByte_of_wdr s.dmem word_ikm_s0 word_ikm_s1 i h0]
      have ha : dmemReadWdr sR.dmem word_hmac_msg_s0 = dmemReadWdr (runN hkdfProg o 18 (runN hkdfProg o 10 s)).dmem word_hmac_msg_s0 := by
        exact dmemReadWdr_congr _ (fun j hj => by rw [hdmr3 _ (Or.inl (by unfold word_hmac_msg_s0; omega)) (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)), hdmr2 _ (Or.inl (by unfold word_hmac_msg_s0; omega)) (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega))])
      have hb : dmemReadWdr sR.dmem word_hmac_msg_s1 = dmemReadWdr (runN hkdfProg o 18 (runN hkdfProg o 10 s)).dmem word_hmac_msg_s1 := by
        exact dmemReadWdr_congr _ (fun j hj => by rw [hdmr3 _ (Or.inr (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)) (Or.inl (by unfold word_hmac_msg_s1; omega)), hdmr2 _ (Or.inr (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)) (Or.inl (by unfold word_hmac_msg_s1; omega))])
      rw [ha, hb]; simpa [hdm1] using congrArg (fun v => ((getLane32 v (i / 4)) >>> ((i % 4) * 8)).truncate 8) hxorr1
    · by_cases h1b : i < 64
      · have hs1 : dmemUnmaskedByte sR.dmem word_hmac_msg_s0 word_hmac_msg_s1 i =
            dmemUnmaskedByte sR.dmem (word_hmac_msg_s0 + 8) (word_hmac_msg_s1 + 8) (i - 32) := by
          rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word]
          have a1 : word_hmac_msg_s0 + i / 4 = word_hmac_msg_s0 + 8 + (i - 32) / 4 := by omega
          have a2 : word_hmac_msg_s1 + i / 4 = word_hmac_msg_s1 + 8 + (i - 32) / 4 := by omega
          have a3 : i % 4 = (i - 32) % 4 := by omega
          rw [a1, a2, a3]
        have hs2 : dmemUnmaskedByte s.dmem word_ikm_s0 word_ikm_s1 i =
            dmemUnmaskedByte s.dmem (word_ikm_s0 + 8) (word_ikm_s1 + 8) (i - 32) := by
          rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word]
          have a1 : word_ikm_s0 + i / 4 = word_ikm_s0 + 8 + (i - 32) / 4 := by omega
          have a2 : word_ikm_s1 + i / 4 = word_ikm_s1 + 8 + (i - 32) / 4 := by omega
          have a3 : i % 4 = (i - 32) % 4 := by omega
          rw [a1, a2, a3]
        rw [hs1, hs2, dmemUnmaskedByte_of_wdr _ _ _ (i - 32) (by omega), dmemUnmaskedByte_of_wdr _ _ _ (i - 32) (by omega)]
        have ha : dmemReadWdr sR.dmem (word_hmac_msg_s0 + 8) = dmemReadWdr (runN hkdfProg o 18 (runN hkdfProg o 18 (runN hkdfProg o 10 s))).dmem (word_hmac_msg_s0 + 8) := by
          exact dmemReadWdr_congr _ (fun j hj => by rw [hdmr3 _ (Or.inl (by unfold word_hmac_msg_s0; omega)) (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega))])
        have hb : dmemReadWdr sR.dmem (word_hmac_msg_s1 + 8) = dmemReadWdr (runN hkdfProg o 18 (runN hkdfProg o 18 (runN hkdfProg o 10 s))).dmem (word_hmac_msg_s1 + 8) := by
          exact dmemReadWdr_congr _ (fun j hj => by rw [hdmr3 _ (Or.inr (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)) (Or.inl (by unfold word_hmac_msg_s1; omega))])
        have hc : dmemReadWdr (runN hkdfProg o 18 (runN hkdfProg o 10 s)).dmem (word_ikm_s0 + 8) = dmemReadWdr s.dmem (word_ikm_s0 + 8) := by
          exact dmemReadWdr_congr _ (fun j hj => by rw [hdmr1 _ (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s1; omega)), hdm1])
        have hd : dmemReadWdr (runN hkdfProg o 18 (runN hkdfProg o 10 s)).dmem (word_ikm_s1 + 8) = dmemReadWdr s.dmem (word_ikm_s1 + 8) := by
          exact dmemReadWdr_congr _ (fun j hj => by rw [hdmr1 _ (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s1; omega)), hdm1])
        rw [ha, hb]; rw [hc, hd] at hxorr2; simpa using congrArg (fun v => ((getLane32 v ((i - 32) / 4)) >>> (((i - 32) % 4) * 8)).truncate 8) hxorr2
      · have hs1 : dmemUnmaskedByte sR.dmem word_hmac_msg_s0 word_hmac_msg_s1 i =
            dmemUnmaskedByte sR.dmem (word_hmac_msg_s0 + 16) (word_hmac_msg_s1 + 16) (i - 64) := by
          rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word]
          have a1 : word_hmac_msg_s0 + i / 4 = word_hmac_msg_s0 + 16 + (i - 64) / 4 := by omega
          have a2 : word_hmac_msg_s1 + i / 4 = word_hmac_msg_s1 + 16 + (i - 64) / 4 := by omega
          have a3 : i % 4 = (i - 64) % 4 := by omega
          rw [a1, a2, a3]
        have hs2 : dmemUnmaskedByte s.dmem word_ikm_s0 word_ikm_s1 i =
            dmemUnmaskedByte s.dmem (word_ikm_s0 + 16) (word_ikm_s1 + 16) (i - 64) := by
          rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word]
          have a1 : word_ikm_s0 + i / 4 = word_ikm_s0 + 16 + (i - 64) / 4 := by omega
          have a2 : word_ikm_s1 + i / 4 = word_ikm_s1 + 16 + (i - 64) / 4 := by omega
          have a3 : i % 4 = (i - 64) % 4 := by omega
          rw [a1, a2, a3]
        rw [hs1, hs2, dmemUnmaskedByte_of_wdr _ _ _ (i - 64) (by omega), dmemUnmaskedByte_of_wdr _ _ _ (i - 64) (by omega)]
        have hc : dmemReadWdr (runN hkdfProg o 18 (runN hkdfProg o 18 (runN hkdfProg o 10 s))).dmem (word_ikm_s0 + 16) = dmemReadWdr s.dmem (word_ikm_s0 + 16) := by
          exact dmemReadWdr_congr _ (fun j hj => by rw [hdmr2 _ (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s1; omega)), hdmr1 _ (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s1; omega)), hdm1])
        have hd : dmemReadWdr (runN hkdfProg o 18 (runN hkdfProg o 18 (runN hkdfProg o 10 s))).dmem (word_ikm_s1 + 16) = dmemReadWdr s.dmem (word_ikm_s1 + 16) := by
          exact dmemReadWdr_congr _ (fun j hj => by rw [hdmr2 _ (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s1; omega)), hdmr1 _ (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s1; omega)), hdm1])
        rw [hc, hd] at hxorr3; simpa using congrArg (fun v => ((getLane32 v ((i - 64) / 4)) >>> (((i - 64) % 4) * 8)).truncate 8) hxorr3
  -- 17..19 (3 insns) -> call `prepare_salt_key_block(ipad_const)` (36 insns)
  have h17 :
      let sA := runN hkdfProg o 3 sR
      sA.pc = pc_prepare_salt_key_block ∧ sA.halted = false ∧ sA.faulted = false ∧
      sA.callStack = 20 :: retPc :: cs ∧ sA.loopStack = s.loopStack ∧ sA.dmem = sR.dmem ∧
      sA.gprs 12 = BitVec.ofNat 32 (4 * word_ipad_const) := by
    dsimp only
    have hlsR' : LoopEndOutside sR.loopStack 5 648 := by rw [hlsR]; exact hls
    rw [runN_succ, step_lui hhr3 hfr3 (by rw [hpcR]; exact hkdfProg_17)
          (by decide) (by decide) (loopEndNe_of_outside hlsR' (by rw [hpcR]; decide) (by rw [hpcR]; decide))]
    dsimp only [advanceMai]; rw [hpcR]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_18)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsR' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_19)]
    · rw [runN_zero]; dsimp only [advanceMai]
      exact ⟨rfl, rfl, rfl, by rw [hcsR], hlsR, rfl, by simp [setX]; decide⟩
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hlsR' (by decide) (by decide)
  dsimp only at h17
  rcases h17 with ⟨hpcA, hhA, hfA, hcsA, hlsA, hdmA, hx12A⟩
  have hpI := prepare_salt_key_block_spec o _ word_ipad_const 20 (retPc :: cs) (by decide)
    hpcA hhA hfA hcsA (by decide) (by rw [hlsA]; exact hls_sub 84 308 (by decide) (by decide)) hx12A
  dsimp only at hpI
  rcases hpI with ⟨hpcPI, hhPI, hfPI, hcsPI, hlsPI, hxorPI0, hxorPI1, hdmPI, _hgPI⟩
  -- 20..23 (4 insns): load `ikm_len`, call `hmac_sha256_inner`
  rcases (⟨runN hkdfProg o 36 (runN hkdfProg o 3 sR), rfl⟩ : ∃ x, runN hkdfProg o 36 (runN hkdfProg o 3 sR) = x) with ⟨sPI, hsPI⟩
  rw [hsPI] at hpcPI hhPI hfPI hcsPI hlsPI hxorPI0 hxorPI1 hdmPI
  have h20 :
      let sB := runN hkdfProg o 4 sPI
      sB.pc = pc_hmac_sha256_inner ∧ sB.halted = false ∧ sB.faulted = false ∧
      sB.callStack = 24 :: retPc :: cs ∧ sB.loopStack = s.loopStack ∧ sB.dmem = sPI.dmem ∧
      sB.gprs 14 = BitVec.ofNat 32 ikmLen := by
    dsimp only
    have hlsPI' : LoopEndOutside sPI.loopStack 5 648 := by rw [hlsPI, hlsA]; exact hls
    rw [runN_succ, step_lui hhPI hfPI (by rw [hpcPI]; exact hkdfProg_20)
          (by decide) (by decide) (loopEndNe_of_outside hlsPI' (by rw [hpcPI]; decide) (by rw [hpcPI]; decide))]
    dsimp only [advanceMai]; rw [hpcPI]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_21)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsPI' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdfProg_22)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsPI' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_23)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have ha_il : addrOffset 0x700#32 0 / 4 = word_ikm_len := by decide
      have hdm_il : sPI.dmem word_ikm_len = BitVec.ofNat 32 ikmLen := by
        rw [hdmPI word_ikm_len (Or.inr (by decide)) (Or.inr (by decide)), hdmA, hdmR_out word_ikm_len (Or.inl (by decide)), hikm_len]
      exact ⟨rfl, rfl, rfl, by rw [hcsPI], by rw [hlsPI, hlsA], rfl, by simp [setX, ha_il, hdm_il]⟩
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hlsPI' (by decide) (by decide)
  dsimp only at h20
  rcases h20 with ⟨hpcB, hhB, hfB, hcsB, hlsB, hdmB, hx14B⟩
  rcases (⟨runN hkdfProg o 4 sPI, rfl⟩ : ∃ x, runN hkdfProg o 4 sPI = x) with ⟨sB, hsB⟩
  rw [hsB] at hpcB hhB hfB hcsB hlsB hdmB hx14B
  let salt := dmemReadBytes s.dmem (4 * word_salt) 64
  have hsalt_len : salt.length = 64 := dmemReadBytes_length _ _ _
  let ipadKB := xorByteList (padKey64 salt) 0x36#8
  have hipadKB_len : ipadKB.length = 64 := by simp [ipadKB, xorByteList_length, padKey64_of_len64 _ hsalt_len, hsalt_len]
  have hdataB : DataIntact sB.dmem := fun i hi => by
    rw [hdmB, hdmPI i (Or.inl (by omega)) (Or.inl (by omega)), hdmA]; exact hdataR i hi
  have hkbI : ∀ i, i < 64 → dmemUnmaskedByte sB.dmem word_msg_s0 word_msg_s1 i = ipadKB.getD i 0#8 := by
    have hsalt_eq : dmemReadBytes sR.dmem (4 * word_salt) 64 = salt := by
      unfold dmemReadBytes salt; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
      rw [dmemGetByte_word, dmemGetByte_word, hdmR_out _ (Or.inl (by unfold word_salt; omega))]
    intro i hi
    have h := salt_keyBlock_ipad sB.dmem sR.dmem hdataR
      (by rw [hdmB, hxorPI0, hdmA]) (by rw [hdmB, hxorPI1, hdmA]) i hi
    rw [hsalt_eq] at h; exact h
  have hIn := hmac_sha256_inner_spec o sB ipadKB ikmLen 24 (retPc :: cs) hipadKB_len (by omega)
    hdataB hpcB hhB hfB hcsB (by decide) (by rw [hlsB]; exact hls_sub 147 648 (by decide) (by decide)) hx14B hkbI
  rcases hIn with ⟨nIn, hpcIn, hhIn, hfIn, hcsIn, hlsIn, hdataIn, hstIn, hdmIn, _hgIn⟩
  rcases (⟨runN hkdfProg o nIn sB, rfl⟩ : ∃ x, runN hkdfProg o nIn sB = x) with ⟨sIn, hsIn⟩
  rw [hsIn] at hpcIn hhIn hfIn hcsIn hlsIn hdataIn hstIn hdmIn
  have hmsgB_eq : dmemUnmaskedBytes sB.dmem word_hmac_msg_s0 word_hmac_msg_s1 ikmLen =
      dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen := by
    rw [← hikmR]; unfold dmemUnmaskedBytes; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word, hdmB,
        hdmPI _ (Or.inr (by unfold word_hmac_msg_s0; omega)) (Or.inr (by unfold word_hmac_msg_s0; omega)),
        hdmPI _ (Or.inr (by unfold word_hmac_msg_s1; omega)) (Or.inr (by unfold word_hmac_msg_s1; omega)), hdmA]
  rw [hmsgB_eq] at hstIn
  -- 24..26 (3 insns) -> call `prepare_salt_key_block(opad_const)` (36 insns)
  have h24 :
      let sC := runN hkdfProg o 3 sIn
      sC.pc = pc_prepare_salt_key_block ∧ sC.halted = false ∧ sC.faulted = false ∧
      sC.callStack = 27 :: retPc :: cs ∧ sC.loopStack = s.loopStack ∧ sC.dmem = sIn.dmem ∧
      sC.gprs 12 = BitVec.ofNat 32 (4 * word_opad_const) := by
    dsimp only
    have hlsIn' : LoopEndOutside sIn.loopStack 5 648 := by rw [hlsIn, hlsB]; exact hls
    rw [runN_succ, step_lui hhIn hfIn (by rw [hpcIn]; exact hkdfProg_24)
          (by decide) (by decide) (loopEndNe_of_outside hlsIn' (by rw [hpcIn]; decide) (by rw [hpcIn]; decide))]
    dsimp only [advanceMai]; rw [hpcIn]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_25)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsIn' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_26)]
    · rw [runN_zero]; dsimp only [advanceMai]
      exact ⟨rfl, rfl, rfl, by rw [hcsIn], by rw [hlsIn, hlsB], rfl, by simp [setX]; decide⟩
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hlsIn' (by decide) (by decide)
  dsimp only at h24
  rcases h24 with ⟨hpcC, hhC, hfC, hcsC, hlsC, hdmC, hx12C⟩
  have hpO := prepare_salt_key_block_spec o _ word_opad_const 27 (retPc :: cs) (by decide)
    hpcC hhC hfC hcsC (by decide) (by rw [hlsC]; exact hls_sub 84 308 (by decide) (by decide)) hx12C
  dsimp only at hpO
  rcases hpO with ⟨hpcPO, hhPO, hfPO, hcsPO, hlsPO, hxorPO0, hxorPO1, hdmPO, _hgPO⟩
  rcases (⟨runN hkdfProg o 36 (runN hkdfProg o 3 sIn), rfl⟩ : ∃ x, runN hkdfProg o 36 (runN hkdfProg o 3 sIn) = x) with ⟨sPO, hsPO⟩
  rw [hsPO] at hpcPO hhPO hfPO hcsPO hlsPO hxorPO0 hxorPO1 hdmPO
  -- 27 (1 insn) -> call `hmac_sha256_outer`
  have h27 :
      let sD := runN hkdfProg o 1 sPO
      sD.pc = pc_hmac_sha256_outer ∧ sD.halted = false ∧ sD.faulted = false ∧
      sD.callStack = 28 :: retPc :: cs ∧ sD.loopStack = s.loopStack ∧ sD.dmem = sPO.dmem := by
    dsimp only
    have hlsPO' : LoopEndOutside sPO.loopStack 5 648 := by rw [hlsPO, hlsC]; exact hls
    rw [runN_succ, step_jal_call hhPO hfPO (by rw [hpcPO]; exact hkdfProg_27) (by rw [hpcPO]; decide)
          (loopEndNe_of_outside hlsPO' (by rw [hpcPO]; decide) (by rw [hpcPO]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, by rw [hpcPO, hcsPO], by rw [hlsPO, hlsC], rfl⟩
  dsimp only at h27
  rcases h27 with ⟨hpcD, hhD, hfD, hcsD, hlsD, hdmD⟩
  rcases (⟨runN hkdfProg o 1 sPO, rfl⟩ : ∃ x, runN hkdfProg o 1 sPO = x) with ⟨sD, hsD⟩
  rw [hsD] at hpcD hhD hfD hcsD hlsD hdmD
  let opadKB := xorByteList (padKey64 salt) 0x5c#8
  have hopadKB_len : opadKB.length = 64 := by simp [opadKB, xorByteList_length, padKey64_of_len64 _ hsalt_len, hsalt_len]
  have hdataD : DataIntact sD.dmem := fun i hi => by
    rw [hdmD, hdmPO i (Or.inl (by omega)) (Or.inl (by omega)), hdmC]; exact hdataIn i hi
  have hkbO : ∀ i, i < 64 → dmemUnmaskedByte sD.dmem word_msg_s0 word_msg_s1 i = opadKB.getD i 0#8 := by
    have hsalt_eq : dmemReadBytes sIn.dmem (4 * word_salt) 64 = salt := by
      unfold dmemReadBytes salt; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
      rw [dmemGetByte_word, dmemGetByte_word,
          hdmIn _ (Or.inl (by unfold word_salt; omega)), hdmB,
          hdmPI _ (Or.inl (by unfold word_salt; omega)) (Or.inl (by unfold word_salt; omega)),
          hdmA, hdmR_out _ (Or.inl (by unfold word_salt; omega))]
    intro i hi
    have h := salt_keyBlock_opad sD.dmem sIn.dmem hdataIn
      (by rw [hdmD, hxorPO0, hdmC]) (by rw [hdmD, hxorPO1, hdmC]) i hi
    rw [hsalt_eq] at h; exact h
  have hstD : dmemReadWdr sD.dmem word_state_s0 ^^^ dmemReadWdr sD.dmem word_state_s1 =
      packShaState (sha256Blocks initShaState (sha256Pad (ipadKB ++ dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen))
        ((sha256Pad (ipadKB ++ dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen)).length / 64)) := by
    have hs0 : dmemReadWdr sD.dmem word_state_s0 = dmemReadWdr sIn.dmem word_state_s0 := by
      exact dmemReadWdr_congr _ (fun j hj => by rw [hdmD, hdmPO _ (Or.inr (by unfold word_state_s0; omega)) (Or.inr (by unfold word_state_s0; omega)), hdmC])
    have hs1 : dmemReadWdr sD.dmem word_state_s1 = dmemReadWdr sIn.dmem word_state_s1 := by
      exact dmemReadWdr_congr _ (fun j hj => by rw [hdmD, hdmPO _ (Or.inr (by unfold word_state_s1; omega)) (Or.inr (by unfold word_state_s1; omega)), hdmC])
    rw [hs0, hs1]; exact hstIn
  have hOut := hmac_sha256_outer_spec o sD opadKB _ 28 (retPc :: cs) hopadKB_len hdataD
    hpcD hhD hfD hcsD (by decide) (by rw [hlsD]; exact hls_sub 256 648 (by decide) (by decide)) hkbO hstD
  rcases hOut with ⟨nOut, hpcOut, hhOut, hfOut, hcsOut, hlsOut, hdataOut, hstOut, hdmOut, _hgOut⟩
  rcases (⟨runN hkdfProg o nOut sD, rfl⟩ : ∃ x, runN hkdfProg o nOut sD = x) with ⟨sOut, hsOut⟩
  rw [hsOut] at hpcOut hhOut hfOut hcsOut hlsOut hdataOut hstOut hdmOut
  -- 28..32 (5 insns) -> tail-call `state_to_be_masked(prk_s0, prk_s1)` (83 insns)
  have h28 :
      let sE := runN hkdfProg o 5 sOut
      sE.pc = pc_state_to_be_masked ∧ sE.halted = false ∧ sE.faulted = false ∧
      sE.callStack = retPc :: cs ∧ sE.loopStack = s.loopStack ∧ sE.dmem = sOut.dmem ∧
      sE.gprs 12 = BitVec.ofNat 32 (4 * word_prk_s0) ∧
      sE.gprs 13 = BitVec.ofNat 32 (4 * word_prk_s1) := by
    dsimp only
    have hlsOut' : LoopEndOutside sOut.loopStack 5 648 := by rw [hlsOut, hlsD]; exact hls
    rw [runN_succ, step_lui hhOut hfOut (by rw [hpcOut]; exact hkdfProg_28)
          (by decide) (by decide) (loopEndNe_of_outside hlsOut' (by rw [hpcOut]; decide) (by rw [hpcOut]; decide))]
    dsimp only [advanceMai]; rw [hpcOut]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_29)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsOut' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_30)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsOut' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_31)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsOut' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_jump (hp := hkdfProg_32)]
    · rw [runN_zero]; dsimp only [advanceMai]
      exact ⟨rfl, rfl, rfl, hcsOut, by rw [hlsOut, hlsD], rfl, by simp [setX]; decide, by simp [setX]; decide⟩
    · rfl
    · rfl
    · dsimp only; exact loopEndNe_of_outside hlsOut' (by decide) (by decide)
  dsimp only at h28
  rcases h28 with ⟨hpcE, hhE, hfE, hcsE, hlsE, hdmE, hx12E, hx13E⟩
  have hFin := state_to_be_masked_spec o _ word_prk_s0 word_prk_s1 retPc _ cs
    (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
    (by rw [hdmE]; exact hdataOut) hpcE hhE hfE hcsE hret
    (by rw [hlsE]; exact hls_sub 309 410 (by decide) (by decide)) hx12E hx13E (by rw [hdmE]; exact hstOut)
  dsimp only at hFin
  rcases hFin with ⟨hpcF, hhF, hfF, hcsF, hlsF, _hxorF, hbytesF, hdmF, _hgF⟩
  -- Compose total step count!
  refine ⟨10 + 18 + 18 + 18 + 3 + 36 + 4 + nIn + 3 + 36 + 1 + nOut + 5 + 83, ?_⟩
  dsimp only
  rw [runN_add (a := 10 + 18 + 18 + 18 + 3 + 36 + 4 + nIn + 3 + 36 + 1 + nOut + 5),
      runN_add (a := 10 + 18 + 18 + 18 + 3 + 36 + 4 + nIn + 3 + 36 + 1 + nOut),
      runN_add (a := 10 + 18 + 18 + 18 + 3 + 36 + 4 + nIn + 3 + 36 + 1),
      runN_add (a := 10 + 18 + 18 + 18 + 3 + 36 + 4 + nIn + 3 + 36),
      runN_add (a := 10 + 18 + 18 + 18 + 3 + 36 + 4 + nIn + 3),
      runN_add (a := 10 + 18 + 18 + 18 + 3 + 36 + 4 + nIn),
      runN_add (a := 10 + 18 + 18 + 18 + 3 + 36 + 4),
      runN_add (a := 10 + 18 + 18 + 18 + 3 + 36),
      runN_add (a := 10 + 18 + 18 + 18 + 3),
      runN_add (a := 10 + 18 + 18 + 18),
      runN_add (a := 10 + 18 + 18),
      runN_add (a := 10 + 18),
      runN_add (a := 10),
      hsR, hsPI, hsB, hsIn, hsPO, hsD, hsOut]
  refine ⟨hpcF, hhF, hfF, hcsF, by rw [hlsF, hlsE], ?_, ?_, ?_⟩
  · intro i hi
    rw [hdmF i (Or.inl (by unfold word_prk_s0; omega)) (Or.inl (by unfold word_prk_s1; omega)), hdmE]
    exact hdataOut i hi
  · rw [hbytesF]
    exact sha256_outer_eq_hmac salt (dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen) (Or.inl hsalt_len)
  · intro w hw1 hw2 hw3
    rw [hdmF w (by unfold word_prk_s0; omega) (by unfold word_prk_s1; omega), hdmE,
        hdmOut w (by omega), hdmD, hdmPO w (by omega) (by omega), hdmC,
        hdmIn w (by omega), hdmB, hdmPI w (by omega) (by omega), hdmA, hdmR_out w hw3]

-- ============================================================================
-- 2. `hkdf_expand_sha256_masked` (pc 33..83)
-- ============================================================================

private theorem expand_mask_step (o : Oracles) (s : State) (k idx base0 base1 : Nat) (rest : List LoopFrame)
    (hk : 1 ≤ k) (hidx : idx < 3)
    (hb0 : base0 + 24 ≤ 488) (hb1 : base1 + 16 < 1024) (hdisj : base0 + 24 ≤ base1)
    (hpc : s.pc = 65) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 65, endPc := 66, itersLeft := k } :: rest)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * (base0 + 8 * idx)))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * (base0 + 8 * idx)))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * (base1 + 8 * idx))) :
    let s' := runN hkdfProg o 16 s
    s'.pc = (if k > 1 then 65 else 67) ∧
    s'.loopStack = (if k > 1 then { startPc := 65, endPc := 66, itersLeft := k - 1 } :: rest else rest) ∧
    s'.halted = false ∧ s'.faulted = false ∧ s'.callStack = s.callStack ∧
    dmemReadWdr s'.dmem (base0 + 8 * idx) ^^^ dmemReadWdr s'.dmem (base1 + 8 * idx) =
      dmemReadWdr s.dmem (base0 + 8 * idx) ∧
    (∀ w, (w < base0 + 8 * idx ∨ base0 + 8 * idx + 8 ≤ w) →
          (w < base1 + 8 * idx ∨ base1 + 8 * idx + 8 ≤ w) → s'.dmem w = s.dmem w) ∧
    s'.gprs 2 = BitVec.ofNat 32 (4 * (base0 + 8 * (idx + 1))) ∧
    s'.gprs 10 = BitVec.ofNat 32 (4 * (base0 + 8 * (idx + 1))) ∧
    s'.gprs 11 = BitVec.ofNat 32 (4 * (base1 + 8 * (idx + 1))) ∧
    (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  dsimp only
  rw [show (16 : Nat) = 1 + 14 + 1 from rfl, runN_add (a := 1 + 14), runN_add (a := 1)]
  have h1 :
      let s1 := runN hkdfProg o 1 s
      s1.pc = pc_mask_unmasked_wdr ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 66 :: s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.gprs = s.gprs := by
    dsimp only
    have hne : LoopEndNe s.loopStack s.pc := by rw [hls, hpc]; simp [LoopEndNe]
    rw [runN_succ, step_jal_call hh hf (by rw [hpc]; exact hkdfProg_65) (by rw [hpc]; decide) hne]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, by rw [hpc], rfl, rfl, rfl⟩
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hg1⟩
  have h2 := mask_unmasked_wdr_spec o _ (base0 + 8 * idx) (base0 + 8 * idx) (base1 + 8 * idx) 66 s.callStack
    (by omega) (by omega) (by omega) (Or.inl (by omega))
    hpc1 hh1 hf1 hcs1 (by decide) (by rw [hls1, hls]; simp [LoopEndOutside])
    (by rw [hg1, hx2]) (by rw [hg1, hx10]) (by rw [hg1, hx11])
  dsimp only at h2
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hxor2, hdm2, hx2_2, hx10_2, hx11_2, hg2⟩
  have hls2' : (runN hkdfProg o 14 (runN hkdfProg o 1 s)).loopStack =
      { startPc := 65, endPc := 66, itersLeft := k } :: rest := by rw [hls2, hls1, hls]
  have hg_pres : ∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] →
      (runN hkdfProg o 14 (runN hkdfProg o 1 s)).gprs r = s.gprs r := by
    intro r hr
    have hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 10 ∧ r ≠ 11 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    rw [hg2 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2, hg1]
  by_cases hgt : k > 1
  · rw [runN_succ, step_nop_loopEnd_gt1 hh2 hf2 (by rw [hpc2]; exact hkdfProg_66) hls2' hpc2 hgt]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨by simp [hgt], by simp [hgt], rfl, rfl, hcs2, by rw [hxor2, hdm1],
           fun w hw0 hw1 => by rw [hdm2 w hw0 hw1, hdm1],
           by rw [hx2_2]; congr 1, by rw [hx10_2]; congr 1,
           by rw [hx11_2]; congr 1, hg_pres⟩
  · have heq : k = 1 := by omega
    rw [runN_succ, step_nop_loopEnd_eq1 hh2 hf2 (by rw [hpc2]; exact hkdfProg_66) hls2' hpc2 heq]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨by simp [hgt, hpc2], by simp [hgt], rfl, rfl, hcs2, by rw [hxor2, hdm1],
           fun w hw0 hw1 => by rw [hdm2 w hw0 hw1, hdm1],
           by rw [hx2_2]; congr 1, by rw [hx10_2]; congr 1,
           by rw [hx11_2]; congr 1, hg_pres⟩

/-- Prepare `hmac_msg` for Expand block `blkIdx` (`1 ≤ blkIdx ≤ 8`): pc 41..67. -/
private theorem expand_prep_msg (o : Oracles) (s : State)
    (prk info : List Byte) (infoLen blkIdx remBlocks : Nat)
    (_hprk_len : prk.length = 32)
    (hilen : infoLen ≤ 86) (hblk_lo : 1 ≤ blkIdx) (hblk_hi : blkIdx ≤ 8) (_hrem : 1 ≤ remBlocks)
    (hpc : s.pc = 41) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 33 648)
    (hinfo_eq : dmemReadBytes s.dmem (4 * word_info) infoLen = info)
    (hinfo_len : s.dmem word_info_len = BitVec.ofNat 32 infoLen)
    (hprev : blkIdx > 1 →
      dmemUnmaskedBytes s.dmem (word_okm_s0 + 8 * (blkIdx - 2)) (word_okm_s1 + 8 * (blkIdx - 2)) 32 =
        hkdfExpandBlock prk info (blkIdx - 1))
    (hx24 : s.gprs 24 = BitVec.ofNat 32 blkIdx)
    (_hx25 : s.gprs 25 = BitVec.ofNat 32 remBlocks)
    (hx26 : s.gprs 26 = BitVec.ofNat 32 (4 * (word_okm_s0 + 8 * (blkIdx - 1))))
    (hx27 : s.gprs 27 = BitVec.ofNat 32 (4 * (word_okm_s1 + 8 * (blkIdx - 1)))) :
    ∃ n : Nat,
      let s' := runN hkdfProg o n s
      let msgLen := (if blkIdx = 1 then 0 else 32) + infoLen + 1
      s'.pc = 67 ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
      s'.gprs 14 = BitVec.ofNat 32 msgLen ∧
      (∀ r : RegIdx, r ∈ [24, 25, 26, 27] → s'.gprs r = s.gprs r) ∧
      (∀ w, (w < 456 ∨ 520 ≤ w) → s'.dmem w = s.dmem w) ∧
      dmemUnmaskedBytes s'.dmem word_hmac_msg_s0 word_hmac_msg_s1 msgLen =
        hkdfExpandBlock prk info (blkIdx - 1) ++ info ++ [BitVec.ofNat 8 blkIdx] := by
  have hls_sub : ∀ a b, 33 ≤ a → b ≤ 648 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  -- 41..50 (10 insns)
  have h1 :
      let s1 := runN hkdfProg o 10 s
      s1.pc = (if blkIdx = 1 then 56 else 51) ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.gprs 14 = BitVec.ofNat 32 (infoLen + 1) ∧
      s1.gprs 10 = BitVec.ofNat 32 (4 * word_hmac_msg_s0) ∧
      s1.gprs 11 = BitVec.ofNat 32 (4 * word_hmac_msg_s1) ∧
      (∀ r : RegIdx, r ∈ [24, 25, 26, 27] → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hh hf (by rw [hpc]; exact hkdfProg_41)
          (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_42)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdfProg_43)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_44)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_45)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_46)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_47)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_48)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_49)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_beq_reg (hp := hkdfProg_50)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    have ha_il : addrOffset 0x704#32 0 / 4 = word_info_len := by decide
    have hadd1 : BitVec.ofNat 32 infoLen + 1#32 = BitVec.ofNat 32 (infoLen + 1) := by
      rw [show (1#32 : Word32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl,
            by simp [setX, ha_il, hinfo_len, hadd1],
            by simp [setX]; decide, by simp [setX]; decide, ?_⟩
    · simp [setX, hx24]
      by_cases h1b : blkIdx = 1
      · simp [h1b]
      · simp [h1b]; intro heq; have hv := congrArg BitVec.toNat heq; simp at hv; omega
    · intro r hr
      have hne : r ≠ 2 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 14 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp [setX, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hx14_1, hx10_1, hx11_1, hg1⟩
  -- Unify `blkIdx = 1` vs `blkIdx > 1` into reaching `pc 56`!
  let base0 := if blkIdx = 1 then word_hmac_msg_s0 else word_hmac_msg_s0 + 8
  let base1 := if blkIdx = 1 then word_hmac_msg_s1 else word_hmac_msg_s1 + 8
  have h56 :
      ∃ nA : Nat,
        let sA := runN hkdfProg o nA (runN hkdfProg o 10 s)
        sA.pc = 56 ∧ sA.halted = false ∧ sA.faulted = false ∧
        sA.callStack = s.callStack ∧ sA.loopStack = s.loopStack ∧
        sA.gprs 10 = BitVec.ofNat 32 (4 * base0) ∧
        sA.gprs 11 = BitVec.ofNat 32 (4 * base1) ∧
        sA.gprs 14 = BitVec.ofNat 32 ((if blkIdx = 1 then 0 else 32) + infoLen + 1) ∧
        (∀ r : RegIdx, r ∈ [24, 25, 26, 27] → sA.gprs r = s.gprs r) ∧
        (∀ w, (w < 456 ∨ 520 ≤ w) → sA.dmem w = s.dmem w) ∧
        (blkIdx > 1 → dmemUnmaskedBytes sA.dmem word_hmac_msg_s0 word_hmac_msg_s1 32 =
          hkdfExpandBlock prk info (blkIdx - 1)) := by
    by_cases h1b : blkIdx = 1
    · refine ⟨0, ?_⟩
      rw [runN_zero]; dsimp only [base0, base1]
      simp only [h1b, ite_true] at hpc1 ⊢
      exact ⟨hpc1, hh1, hf1, hcs1, hls1, hx10_1, hx11_1, by simpa using hx14_1, hg1,
             fun w _ => by rw [hdm1], fun h => by omega⟩
    · simp only [h1b, ite_false] at hpc1 ⊢
      -- 51..55 (5 insns) + `remask_shared_wdr` (16 insns) = 21 insns -> pc 56!
      have h51 :
          let s2 := runN hkdfProg o 5 (runN hkdfProg o 10 s)
          s2.pc = pc_remask_shared_wdr ∧ s2.halted = false ∧ s2.faulted = false ∧
          s2.callStack = 56 :: s.callStack ∧ s2.loopStack = s.loopStack ∧
          s2.dmem = s.dmem ∧ s2.wregs 22 = 0#256 ∧
          s2.gprs 8 = BitVec.ofNat 32 (4 * (word_okm_s0 + 8 * (blkIdx - 2))) ∧
          s2.gprs 9 = BitVec.ofNat 32 (4 * (word_okm_s1 + 8 * (blkIdx - 2))) ∧
          s2.gprs 10 = BitVec.ofNat 32 (4 * word_hmac_msg_s0) ∧
          s2.gprs 11 = BitVec.ofNat 32 (4 * word_hmac_msg_s1) ∧
          s2.gprs 14 = BitVec.ofNat 32 (32 + infoLen + 1) ∧
          (∀ r : RegIdx, r ∈ [24, 25, 26, 27] → s2.gprs r = s.gprs r) := by
        dsimp only
        have hls1' : LoopEndOutside (runN hkdfProg o 10 s).loopStack 33 648 := by rw [hls1]; exact hls
        rw [runN_succ, step_addi_reg hh1 hf1 (by rw [hpc1]; exact hkdfProg_51)
              (by decide) (by decide) (by decide)
              (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
        dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_addi_reg (hp := hkdfProg_52)]
        rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_addi_reg (hp := hkdfProg_53)]
        rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        sstep step_bnXor hkdfProg_54 hls1'
        rw [runN_succ, step_jal_call (hp := hkdfProg_55)]
        · rw [runN_zero]; dsimp only [advanceMai]
          have hsub32 : ∀ w : Nat, 8 ≤ w → BitVec.ofNat 32 (4 * w) + 0xffffffe0#32 = BitVec.ofNat 32 (4 * (w - 8)) := by
            intro w hw
            have ha : BitVec.ofNat 32 (4 * w) = BitVec.ofNat 32 (4 * (w - 8)) + 0x20#32 := by
              rw [show (0x20#32 : Word32) = BitVec.ofNat 32 32 from rfl, ← BitVec.ofNat_add]; congr 1; omega
            have hb : (0x20#32 : Word32) + 0xffffffe0#32 = 0#32 := by decide
            rw [ha, BitVec.add_assoc, hb, BitVec.add_zero]
          have hx26_1 : (runN hkdfProg o 10 s).gprs 26 = BitVec.ofNat 32 (4 * (word_okm_s0 + 8 * (blkIdx - 1))) := by
            rw [hg1 26 (by decide), hx26]
          have hx27_1 : (runN hkdfProg o 10 s).gprs 27 = BitVec.ofNat 32 (4 * (word_okm_s1 + 8 * (blkIdx - 1))) := by
            rw [hg1 27 (by decide), hx27]
          have hadd32 : BitVec.ofNat 32 (infoLen + 1) + 0x20#32 = BitVec.ofNat 32 (32 + infoLen + 1) := by
            rw [show (0x20#32 : Word32) = BitVec.ofNat 32 32 from rfl, ← BitVec.ofNat_add]; congr 1; omega
          have heq0 : word_okm_s0 + 8 * (blkIdx - 1) - 8 = word_okm_s0 + 8 * (blkIdx - 2) := by omega
          have heq1 : word_okm_s1 + 8 * (blkIdx - 1) - 8 = word_okm_s1 + 8 * (blkIdx - 2) := by omega
          refine ⟨rfl, rfl, rfl, by rw [hcs1], hls1, hdm1, by simp [setW],
                  by simp [setX, hx26_1]; rw [hsub32 (word_okm_s0 + 8 * (blkIdx - 1)) (by unfold word_okm_s0; omega), heq0],
                  by simp [setX, hx27_1]; rw [hsub32 (word_okm_s1 + 8 * (blkIdx - 1)) (by unfold word_okm_s1; omega), heq1],
                  by simp [setX, hx10_1], by simp [setX, hx11_1], by simp [setX, hx14_1, hadd32], ?_⟩
          intro r hr
          have hne : r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 14 := by refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
          simp [setX, hne.1, hne.2.1, hne.2.2, hg1 r hr]
        · rfl
        · rfl
        · dsimp only; decide
        · dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide)
      dsimp only at h51
      rcases h51 with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hw22_2, hx8_2, hx9_2, hx10_2, hx11_2, hx14_2, hg2⟩
      have hrm := remask_shared_wdr_spec o _ (word_okm_s0 + 8 * (blkIdx - 2)) (word_okm_s1 + 8 * (blkIdx - 2))
        word_hmac_msg_s0 word_hmac_msg_s1 56 s.callStack
        (by unfold word_okm_s0; omega) (by unfold word_okm_s1; omega)
        (by decide) (by decide)
        (Or.inr (by unfold word_okm_s1 word_hmac_msg_s0; omega)) (Or.inl (by decide))
        hpc2 hh2 hf2 hcs2 (by decide) (by rw [hls2]; exact hls_sub 279 294 (by decide) (by decide))
        hx8_2 hx9_2 hx10_2 hx11_2
      dsimp only at hrm
      rcases hrm with ⟨hpc3, hh3, hf3, hcs3, hls3, _hw22_3, hxor3, hdm3, _, _, hx10_3, hx11_3, hg3⟩
      refine ⟨5 + 16, ?_⟩
      rw [runN_add]
      refine ⟨hpc3, hh3, hf3, hcs3, by rw [hls3, hls2],
              by dsimp only [base0]; simp [h1b, hx10_3],
              by dsimp only [base1]; simp [h1b, hx11_3],
              by rw [hg3 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx14_2],
              fun r hr => by
                have hne : r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 := by
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
                rw [hg3 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2, hg2 r hr],
              fun w hw => by rw [hdm3 w (by unfold word_hmac_msg_s0; omega) (by unfold word_hmac_msg_s1; omega), hdm2],
              ?_⟩
      intro hgt
      rw [← hprev hgt]
      unfold dmemUnmaskedBytes
      apply List.map_congr_left
      intro i hi; rw [List.mem_range] at hi
      rw [dmemUnmaskedByte_of_wdr _ _ _ i hi, dmemUnmaskedByte_of_wdr _ _ _ i hi, hxor3, hdm2, hw22_2, BitVec.xor_zero]
  rcases h56 with ⟨nA, hpcA, hhA, hfA, hcsA, hlsA, hx10A, hx11A, hx14A, hgA, hdmA_out, hprevA⟩
  rcases (⟨runN hkdfProg o nA (runN hkdfProg o 10 s), rfl⟩ : ∃ x, runN hkdfProg o nA (runN hkdfProg o 10 s) = x) with ⟨sA, hsA⟩
  rw [hsA] at hpcA hhA hfA hcsA hlsA hx10A hx11A hx14A hgA hdmA_out hprevA
  -- 56..62 (7 insns): zero 3 WDRs at `base0` and call `write_info_and_counter`!
  have hb0_lt : base0 + 24 ≤ 488 := by dsimp only [base0]; unfold word_hmac_msg_s0; split <;> omega
  have hb1_lt : base1 + 16 < 1024 := by dsimp only [base1]; unfold word_hmac_msg_s1; split <;> omega
  have hb_disj : base0 + 24 ≤ base1 := by dsimp only [base0, base1]; unfold word_hmac_msg_s0 word_hmac_msg_s1; split <;> omega
  have h56_62 :
      let sB := runN hkdfProg o 7 sA
      sB.pc = pc_write_info_and_counter ∧ sB.halted = false ∧ sB.faulted = false ∧
      sB.callStack = 63 :: s.callStack ∧ sB.loopStack = s.loopStack ∧
      sB.gprs 10 = BitVec.ofNat 32 (4 * base0) ∧
      sB.gprs 11 = BitVec.ofNat 32 (4 * base1) ∧
      sB.gprs 12 = BitVec.ofNat 32 (4 * base0) ∧
      sB.gprs 14 = BitVec.ofNat 32 ((if blkIdx = 1 then 0 else 32) + infoLen + 1) ∧
      (∀ r : RegIdx, r ∈ [24, 25, 26, 27] → sB.gprs r = s.gprs r) ∧
      (∀ w, (w < base0 ∨ base0 + 24 ≤ w) → sB.dmem w = sA.dmem w) ∧
      (∀ t, t < 24 → sB.dmem (base0 + t) = 0#32) := by
    dsimp only
    have hlsA' : LoopEndOutside sA.loopStack 33 648 := by rw [hlsA]; exact hls
    rw [runN_succ, step_addi_reg hhA hfA (by rw [hpcA]; exact hkdfProg_56)
          (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hlsA' (by rw [hpcA]; decide) (by rw [hpcA]; decide))]
    dsimp only [advanceMai]; rw [hpcA]; simp only [Nat.reduceAdd]
    sstep step_bnXor hkdfProg_57 hlsA'
    rw [runN_succ, step_addi_reg (hp := hkdfProg_58)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsA' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnSid_noinc (hp := hkdfProg_59)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsA' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnSid_noinc (hp := hkdfProg_60)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsA' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnSid_noinc (hp := hkdfProg_61)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsA' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_62)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have ha0 : addrOffset (BitVec.ofNat 32 (4 * base0)) 0 / 4 = base0 := addrOffset_word_zero base0 (by omega)
      have ha1 : addrOffset (BitVec.ofNat 32 (4 * base0)) 32 / 4 = base0 + 8 := addrOffset_word_off base0 32 (by omega) (by decide)
      have ha2 : addrOffset (BitVec.ofNat 32 (4 * base0)) 64 / 4 = base0 + 16 := addrOffset_word_off base0 64 (by omega) (by decide)
      refine ⟨rfl, rfl, rfl, by rw [hcsA], hlsA,
              by simp [setX, hx10A], by simp [setX, hx11A], by simp [setX, hx10A], by simp [setX, hx14A],
              fun r hr => by
                have hne : r ≠ 3 ∧ r ≠ 12 := by refine ⟨?_, ?_⟩ <;> (intro h; subst h; simp at hr)
                simp [setX, hne.1, hne.2, hgA r hr],
              ?_, ?_⟩
      · intro w hw
        simp [setX, setW, hx10A, ha0, ha1, ha2,
              dmemWriteWdr_out_range _ (base0 + 16) w _ (by omega),
              dmemWriteWdr_out_range _ (base0 + 8) w _ (by omega),
              dmemWriteWdr_out_range _ base0 w _ (by omega)]
      · intro t ht
        have hget0 : ∀ k, getLane32 0#256 k = 0#32 := by intro k; simp [getLane32]
        simp [setX, setW, hx10A, ha0, ha1, ha2]
        by_cases ht16 : 16 ≤ t
        · rw [dmemWriteWdr_in_range _ (base0 + 16) (base0 + t) _ (by omega) (by omega), hget0]
        · by_cases ht8 : 8 ≤ t
          · rw [dmemWriteWdr_out_range _ (base0 + 16) (base0 + t) _ (Or.inl (by omega)),
                dmemWriteWdr_in_range _ (base0 + 8) (base0 + t) _ (by omega) (by omega), hget0]
          · rw [dmemWriteWdr_out_range _ (base0 + 16) (base0 + t) _ (Or.inl (by omega)),
                dmemWriteWdr_out_range _ (base0 + 8) (base0 + t) _ (Or.inl (by omega)),
                dmemWriteWdr_in_range _ base0 (base0 + t) _ (by omega) (by omega), hget0]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hlsA' (by decide) (by decide)
  dsimp only at h56_62
  rcases h56_62 with ⟨hpcB, hhB, hfB, hcsB, hlsB, hx10B, hx11B, hx12B, hx14B, hgB, hdmB_out, hdmB_zero⟩
  rcases (⟨runN hkdfProg o 7 sA, rfl⟩ : ∃ x, runN hkdfProg o 7 sA = x) with ⟨sB, hsB⟩
  rw [hsB] at hpcB hhB hfB hcsB hlsB hx10B hx11B hx12B hx14B hgB hdmB_out hdmB_zero
  -- Call `write_info_and_counter`
  have hWic := write_info_and_counter_spec o sB base0 infoLen blkIdx 63 s.callStack
    (by omega) (Or.inr (by dsimp only [base0]; unfold word_info word_hmac_msg_s0; split <;> omega))
    hilen (by omega) hpcB hhB hfB hcsB (by decide) (by rw [hlsB]; exact hls_sub 107 146 (by decide) (by decide))
    (by rw [hdmB_out word_info_len (Or.inl (by dsimp only [base0]; unfold word_info_len word_hmac_msg_s0; split <;> omega)),
            hdmA_out word_info_len (Or.inl (by decide)), hinfo_len])
    hx12B (by rw [hgB 24 (by decide), hx24]) (fun t ht => hdmB_zero t (by omega))
  rcases hWic with ⟨nWic, hpcW, hhW, hfW, hcsW, hlsW, hdmW_out, hdmW_in, hgW⟩
  rcases (⟨runN hkdfProg o nWic sB, rfl⟩ : ∃ x, runN hkdfProg o nWic sB = x) with ⟨sW, hsW⟩
  rw [hsW] at hpcW hhW hfW hcsW hlsW hdmW_out hdmW_in hgW
  -- 63..64 (2 insns): `addi x2, x12, 0; loopi 3, 2`
  have h63 :
      let sC := runN hkdfProg o 2 sW
      sC.pc = 65 ∧ sC.halted = false ∧ sC.faulted = false ∧
      sC.callStack = s.callStack ∧
      sC.loopStack = { startPc := 65, endPc := 66, itersLeft := 3 } :: s.loopStack ∧
      sC.dmem = sW.dmem ∧
      sC.gprs 2 = BitVec.ofNat 32 (4 * (base0 + 8 * 0)) ∧
      sC.gprs 10 = BitVec.ofNat 32 (4 * (base0 + 8 * 0)) ∧
      sC.gprs 11 = BitVec.ofNat 32 (4 * (base1 + 8 * 0)) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → sC.gprs r = sW.gprs r) := by
    dsimp only
    have hlsW' : LoopEndOutside sW.loopStack 33 648 := by rw [hlsW, hlsB]; exact hls
    rw [runN_succ, step_addi_reg hhW hfW (by rw [hpcW]; exact hkdfProg_63)
          (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hlsW' (by rw [hpcW]; decide) (by rw [hpcW]; decide))]
    dsimp only [advanceMai]; rw [hpcW]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_loopi (hp := hkdfProg_64)]
    rotate_left; rfl; rfl; decide; (dsimp only; exact loopEndNe_of_outside hlsW' (by decide) (by decide)); decide
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨rfl, rfl, rfl, hcsW, by rw [hlsW, hlsB], rfl,
            by simp [setX, hgW 12 (by decide), hx12B],
            by simp [setX, hgW 10 (by decide), hx10B],
            by simp [setX, hgW 11 (by decide), hx11B], ?_⟩
    intro r hr
    have hne : r ≠ 2 := by intro h; subst h; simp at hr
    simp [setX, hne]
  dsimp only at h63
  rcases h63 with ⟨hpcC, hhC, hfC, hcsC, hlsC, hdmC, hx2C, hx10C, hx11C, hgC⟩
  -- 3 iterations of `loopi 3, 2` masking `base0..base0+23` into `(base0, base1)` (16 * 3 = 48 insns)
  have hm1 := expand_mask_step o _ 3 0 base0 base1 s.loopStack (by omega) (by omega) hb0_lt hb1_lt hb_disj hpcC hhC hfC hlsC hx2C hx10C hx11C
  dsimp only at hm1; rcases hm1 with ⟨hpcm1, hlsm1, hhm1, hfm1, hcsm1, hxorm1, hdmm1, hx2m1, hx10m1, hx11m1, hgm1⟩
  have hm2 := expand_mask_step o _ 2 1 base0 base1 s.loopStack (by omega) (by omega) hb0_lt hb1_lt hb_disj (by simpa using hpcm1) hhm1 hfm1 (by simpa using hlsm1) hx2m1 hx10m1 hx11m1
  dsimp only at hm2; rcases hm2 with ⟨hpcm2, hlsm2, hhm2, hfm2, hcsm2, hxorm2, hdmm2, hx2m2, hx10m2, hx11m2, hgm2⟩
  have hm3 := expand_mask_step o _ 1 2 base0 base1 s.loopStack (by omega) (by omega) hb0_lt hb1_lt hb_disj (by simpa using hpcm2) hhm2 hfm2 (by simpa using hlsm2) hx2m2 hx10m2 hx11m2
  dsimp only at hm3; rcases hm3 with ⟨hpcm3, hlsm3, hhm3, hfm3, hcsm3, hxorm3, hdmm3, _, _, _, hgm3⟩
  -- Compose!
  refine ⟨10 + nA + 7 + nWic + 2 + 16 + 16 + 16, ?_⟩
  dsimp only
  rw [runN_add (a := 10 + nA + 7 + nWic + 2 + 16 + 16), runN_add (a := 10 + nA + 7 + nWic + 2 + 16),
      runN_add (a := 10 + nA + 7 + nWic + 2), runN_add (a := 10 + nA + 7 + nWic),
      runN_add (a := 10 + nA + 7), runN_add (a := 10 + nA), runN_add (a := 10), hsA, hsB, hsW]
  let sF := runN hkdfProg o 16 (runN hkdfProg o 16 (runN hkdfProg o 16 (runN hkdfProg o 2 sW)))
  refine ⟨by simpa using hpcm3, hhm3, hfm3,
          by rw [hcsm3, hcsm2, hcsm1, hcsC], by simpa using hlsm3,
          by rw [hgm3 14 (by decide), hgm2 14 (by decide), hgm1 14 (by decide), hgC 14 (by decide), hgW 14 (by decide), hx14B],
          fun r hr => by
            have hr5 : r ∈ [14, 24, 25, 26, 27] := mem_of_sub (by decide) hr
            have hr8 : r ∈ [10, 11, 12, 14, 24, 25, 26, 27] := mem_of_sub (by decide) hr
            rw [hgm3 r hr5, hgm2 r hr5, hgm1 r hr5, hgC r hr5, hgW r hr8, hgB r hr],
          ?_, ?_⟩
  · intro w hw
    have hw_b0 : w < base0 ∨ base0 + 24 ≤ w := by dsimp only [base0]; unfold word_hmac_msg_s0; split <;> omega
    have hw_b1 : w < base1 ∨ base1 + 24 ≤ w := by dsimp only [base1]; unfold word_hmac_msg_s1; split <;> omega
    rw [hdmm3 w (by omega) (by omega), hdmm2 w (by omega) (by omega), hdmm1 w (by omega) (by omega), hdmC,
        hdmW_out w (by omega), hdmB_out w hw_b0, hdmA_out w hw]
  · -- Prove unmasked bytes of `hmac_msg` = `hkdfExpandBlock prk info (blkIdx - 1) ++ info ++ [blkIdx]`!
    have hprev_len : (hkdfExpandBlock prk info (blkIdx - 1)).length = if blkIdx = 1 then 0 else 32 := by
      by_cases h1b : blkIdx = 1
      · simp [h1b, hkdfExpandBlock]
      · have hpos : blkIdx - 1 = (blkIdx - 2) + 1 := by omega
        rw [hpos]; simp [h1b, hkdfExpandBlock, hmacSha256, sha256, shaStateToBeBytes, word32ToBeBytes]
    have hinfo_l : info.length = infoLen := by rw [← hinfo_eq]; exact dmemReadBytes_length _ _ _
    apply list_eq_of_getD 0#8
    · simp [dmemUnmaskedBytes_length, hprev_len, hinfo_l]; omega
    intro i hi
    rw [dmemUnmaskedBytes_length] at hi
    rw [dmemUnmaskedBytes_getD _ _ _ _ _ hi]
    have hget_app : ∀ (a b : List Byte) (idx : Nat),
        (a ++ b).getD idx 0#8 = if idx < a.length then a.getD idx 0#8 else b.getD (idx - a.length) 0#8 := by
      intro a b idx; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
    rw [hget_app, hget_app, List.length_append, hprev_len, hinfo_l]
    -- Helper: unmasked byte at `base0/base1 + j` (`j < 88`) equals `dmemGetByte sW.dmem (4 * base0 + j)`!
    have hmask_eq : ∀ j, j < 88 → dmemUnmaskedByte sF.dmem base0 base1 j = dmemGetByte sW.dmem (4 * base0 + j) := by
      intro j hj
      by_cases hj32 : j < 32
      · rw [dmemUnmaskedByte_of_wdr _ _ _ j hj32, dmemGetByte_word]
        have ha : dmemReadWdr sF.dmem base0 = dmemReadWdr (runN hkdfProg o 16 (runN hkdfProg o 2 sW)).dmem base0 := by
          exact dmemReadWdr_congr _ (fun j hj => by rw [hdmm3 _ (Or.inl (by omega)) (Or.inl (by omega)), hdmm2 _ (Or.inl (by omega)) (Or.inl (by omega))])
        have hb : dmemReadWdr sF.dmem base1 = dmemReadWdr (runN hkdfProg o 16 (runN hkdfProg o 2 sW)).dmem base1 := by
          exact dmemReadWdr_congr _ (fun j hj => by rw [hdmm3 _ (Or.inr (by omega)) (Or.inl (by omega)), hdmm2 _ (Or.inr (by omega)) (Or.inl (by omega))])
        rw [ha, hb]; simpa [hdmC, getLane32_dmemReadWdr _ _ (j / 4) (by omega)] using
          congrArg (fun v => ((getLane32 v (j / 4)) >>> ((j % 4) * 8)).truncate 8) hxorm1
      · by_cases hj64 : j < 64
        · have hb1_eq : dmemUnmaskedByte sF.dmem base0 base1 j = dmemUnmaskedByte sF.dmem (base0 + 8) (base1 + 8) (j - 32) := by
            rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word]
            have a1 : base0 + j / 4 = base0 + 8 + (j - 32) / 4 := by omega
            have a2 : base1 + j / 4 = base1 + 8 + (j - 32) / 4 := by omega
            have a3 : j % 4 = (j - 32) % 4 := by omega
            rw [a1, a2, a3]
          rw [hb1_eq, dmemUnmaskedByte_of_wdr _ _ _ (j - 32) (by omega), dmemGetByte_word]
          have ha : dmemReadWdr sF.dmem (base0 + 8) = dmemReadWdr (runN hkdfProg o 16 (runN hkdfProg o 16 (runN hkdfProg o 2 sW))).dmem (base0 + 8) := by
            exact dmemReadWdr_congr _ (fun j hj => by rw [hdmm3 _ (Or.inl (by omega)) (Or.inl (by omega))])
          have hb : dmemReadWdr sF.dmem (base1 + 8) = dmemReadWdr (runN hkdfProg o 16 (runN hkdfProg o 16 (runN hkdfProg o 2 sW))).dmem (base1 + 8) := by
            exact dmemReadWdr_congr _ (fun j hj => by rw [hdmm3 _ (Or.inr (by omega)) (Or.inl (by omega))])
          have hc : dmemReadWdr (runN hkdfProg o 16 (runN hkdfProg o 2 sW)).dmem (base0 + 8) = dmemReadWdr sW.dmem (base0 + 8) := by
            exact dmemReadWdr_congr _ (fun j hj => by rw [hdmm1 _ (Or.inr (by omega)) (Or.inl (by omega)), hdmC])
          rw [ha, hb]; rw [hc] at hxorm2
          have hl := congrArg (fun v => ((getLane32 v ((j - 32) / 4)) >>> (((j - 32) % 4) * 8)).truncate 8) hxorm2
          have a1 : base0 + 8 + (j - 32) / 4 = base0 + j / 4 := by omega
          have a2 : (j - 32) % 4 = j % 4 := by omega
          rw [getLane32_dmemReadWdr _ _ ((j - 32) / 4) (by omega), a1, a2] at hl; rw [a2]; exact hl
        · have hb2_eq : dmemUnmaskedByte sF.dmem base0 base1 j = dmemUnmaskedByte sF.dmem (base0 + 16) (base1 + 16) (j - 64) := by
            rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word]
            have a1 : base0 + j / 4 = base0 + 16 + (j - 64) / 4 := by omega
            have a2 : base1 + j / 4 = base1 + 16 + (j - 64) / 4 := by omega
            have a3 : j % 4 = (j - 64) % 4 := by omega
            rw [a1, a2, a3]
          rw [hb2_eq, dmemUnmaskedByte_of_wdr _ _ _ (j - 64) (by omega), dmemGetByte_word]
          have hc : dmemReadWdr (runN hkdfProg o 16 (runN hkdfProg o 16 (runN hkdfProg o 2 sW))).dmem (base0 + 16) = dmemReadWdr sW.dmem (base0 + 16) := by
            exact dmemReadWdr_congr _ (fun j hj => by rw [hdmm2 _ (Or.inr (by omega)) (Or.inl (by omega)), hdmm1 _ (Or.inr (by omega)) (Or.inl (by omega)), hdmC])
          rw [hc] at hxorm3
          have hl := congrArg (fun v => ((getLane32 v ((j - 64) / 4)) >>> (((j - 64) % 4) * 8)).truncate 8) hxorm3
          have a1 : base0 + 16 + (j - 64) / 4 = base0 + j / 4 := by omega
          have a2 : (j - 64) % 4 = j % 4 := by omega
          rw [getLane32_dmemReadWdr _ _ ((j - 64) / 4) (by omega), a1, a2] at hl; rw [a2]; exact hl
    by_cases h1b : blkIdx = 1
    · simp only [h1b, ite_true] at hi ⊢
      have hb0_eq : base0 = word_hmac_msg_s0 := by dsimp only [base0]; simp [h1b]
      have hb1_eq : base1 = word_hmac_msg_s1 := by dsimp only [base1]; simp [h1b]
      rw [← hb0_eq, ← hb1_eq, hmask_eq i (by omega), hdmW_in i (by omega)]
      by_cases hi_info : i < infoLen
      · simp only [hi_info, ite_true, show i < 0 + infoLen by omega, show ¬(i < 0) by omega, ite_false, Nat.sub_zero]
        rw [← hinfo_eq, dmemReadBytes_getD _ _ _ i hi_info, dmemGetByte_word, dmemGetByte_word,
            hdmB_out _ (Or.inl (by dsimp only [base0]; unfold word_info word_hmac_msg_s0; split <;> omega)),
            hdmA_out _ (Or.inl (by unfold word_info; omega))]
      · have heq_il : i = infoLen := by omega
        simp [heq_il, h1b]
    · simp only [h1b, ite_false] at hi ⊢
      have hb0_eq : base0 = word_hmac_msg_s0 + 8 := by dsimp only [base0]; simp [h1b]
      have hb1_eq : base1 = word_hmac_msg_s1 + 8 := by dsimp only [base1]; simp [h1b]
      by_cases hi32 : i < 32
      · simp only [hi32, show i < 32 + infoLen by omega, ite_true]
        rw [← hprevA (by omega), dmemUnmaskedBytes_getD _ _ _ _ i hi32,
            dmemUnmaskedByte_word, dmemUnmaskedByte_word]
        rw [hdmm3 _ (Or.inl (by rw [hb0_eq]; omega)) (Or.inl (by rw [hb1_eq]; unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)),
            hdmm3 _ (Or.inr (by rw [hb0_eq]; unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)) (Or.inl (by rw [hb1_eq]; omega)),
            hdmm2 _ (Or.inl (by rw [hb0_eq]; omega)) (Or.inl (by rw [hb1_eq]; unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)),
            hdmm2 _ (Or.inr (by rw [hb0_eq]; unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)) (Or.inl (by rw [hb1_eq]; omega)),
            hdmm1 _ (Or.inl (by rw [hb0_eq]; omega)) (Or.inl (by rw [hb1_eq]; unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)),
            hdmm1 _ (Or.inr (by rw [hb0_eq]; unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)) (Or.inl (by rw [hb1_eq]; omega)),
            hdmC,
            hdmW_out _ (Or.inl (by rw [hb0_eq]; omega)),
            hdmW_out _ (Or.inr (by rw [hb0_eq]; unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)),
            hdmB_out _ (Or.inl (by rw [hb0_eq]; omega)),
            hdmB_out _ (Or.inr (by rw [hb0_eq]; unfold word_hmac_msg_s0 word_hmac_msg_s1; omega))]
      · have hsh : dmemUnmaskedByte sF.dmem word_hmac_msg_s0 word_hmac_msg_s1 i =
            dmemUnmaskedByte sF.dmem base0 base1 (i - 32) := by
          rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word, hb0_eq, hb1_eq]
          have a1 : word_hmac_msg_s0 + i / 4 = word_hmac_msg_s0 + 8 + (i - 32) / 4 := by omega
          have a2 : word_hmac_msg_s1 + i / 4 = word_hmac_msg_s1 + 8 + (i - 32) / 4 := by omega
          have a3 : i % 4 = (i - 32) % 4 := by omega
          rw [a1, a2, a3]
        rw [hsh, hmask_eq (i - 32) (by omega), hdmW_in (i - 32) (by omega)]
        by_cases hi_info : i < 32 + infoLen
        · have hi' : i - 32 < infoLen := by omega
          simp only [hi32, hi_info, hi', ite_false, ite_true]
          rw [← hinfo_eq, dmemReadBytes_getD _ _ _ (i - 32) hi', dmemGetByte_word, dmemGetByte_word,
              hdmB_out _ (Or.inl (by rw [hb0_eq]; unfold word_info word_hmac_msg_s0; omega)),
              hdmA_out _ (Or.inl (by unfold word_info; omega))]
        · have heq_il : i - 32 = infoLen := by omega
          have heq_sub : i - (32 + infoLen) = 0 := by omega
          simp [hi_info, heq_il, heq_sub]

/-- One full Expand loop iteration (pc 41..82 -> pc 41 if `remBlocks > 1`, else pc 83). -/
private theorem expand_one_block (o : Oracles) (s : State)
    (prk info : List Byte) (infoLen blkIdx remBlocks : Nat)
    (hprk_len : prk.length = 32)
    (hilen : infoLen ≤ 86) (hblk_lo : 1 ≤ blkIdx) (hblk_hi : blkIdx ≤ 8)
    (hrem : 1 ≤ remBlocks) (hrem_hi : blkIdx + remBlocks - 1 ≤ 8)
    (hdata : DataIntact s.dmem)
    (hpc : s.pc = 41) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 33 648)
    (hprk_eq : dmemUnmaskedBytes s.dmem word_prk_s0 word_prk_s1 32 = prk)
    (hinfo_eq : dmemReadBytes s.dmem (4 * word_info) infoLen = info)
    (hinfo_len : s.dmem word_info_len = BitVec.ofNat 32 infoLen)
    (hprev : blkIdx > 1 →
      dmemUnmaskedBytes s.dmem (word_okm_s0 + 8 * (blkIdx - 2)) (word_okm_s1 + 8 * (blkIdx - 2)) 32 =
        hkdfExpandBlock prk info (blkIdx - 1))
    (hx24 : s.gprs 24 = BitVec.ofNat 32 blkIdx)
    (hx25 : s.gprs 25 = BitVec.ofNat 32 remBlocks)
    (hx26 : s.gprs 26 = BitVec.ofNat 32 (4 * (word_okm_s0 + 8 * (blkIdx - 1))))
    (hx27 : s.gprs 27 = BitVec.ofNat 32 (4 * (word_okm_s1 + 8 * (blkIdx - 1)))) :
    ∃ n : Nat,
      let s' := runN hkdfProg o n s
      s'.pc = (if remBlocks > 1 then 41 else 83) ∧
      s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
      DataIntact s'.dmem ∧
      dmemUnmaskedBytes s'.dmem (word_okm_s0 + 8 * (blkIdx - 1)) (word_okm_s1 + 8 * (blkIdx - 1)) 32 =
        hkdfExpandBlock prk info blkIdx ∧
      (∀ w, (w < word_okm_s0 + 8 * (blkIdx - 1) ∨ word_okm_s0 + 8 * blkIdx ≤ w) →
            (w < word_okm_s1 + 8 * (blkIdx - 1) ∨ word_okm_s1 + 8 * blkIdx ≤ w) →
            (w < 336 ∨ 448 ≤ w) → (w < 456 ∨ 520 ≤ w) → s'.dmem w = s.dmem w) ∧
      s'.gprs 24 = BitVec.ofNat 32 (blkIdx + 1) ∧
      s'.gprs 25 = BitVec.ofNat 32 (remBlocks - 1) ∧
      s'.gprs 26 = BitVec.ofNat 32 (4 * (word_okm_s0 + 8 * blkIdx)) ∧
      s'.gprs 27 = BitVec.ofNat 32 (4 * (word_okm_s1 + 8 * blkIdx)) := by
  have hls_sub : ∀ a b, 33 ≤ a → b ≤ 648 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  -- Prep `hmac_msg` (pc 41..67)
  have hP := expand_prep_msg o s prk info infoLen blkIdx remBlocks hprk_len hilen hblk_lo hblk_hi hrem
    hpc hh hf hls hinfo_eq hinfo_len hprev hx24 hx25 hx26 hx27
  rcases hP with ⟨nP, hpcP, hhP, hfP, hcsP, hlsP, hx14P, hgP, hdmP_out, hmsgP⟩
  rcases (⟨runN hkdfProg o nP s, rfl⟩ : ∃ x, runN hkdfProg o nP s = x) with ⟨sP, hsP⟩
  rw [hsP] at hpcP hhP hfP hcsP hlsP hx14P hgP hmsgP hdmP_out
  let msgLen := (if blkIdx = 1 then 0 else 32) + infoLen + 1
  have hdataP : DataIntact sP.dmem := fun i hi => by rw [hdmP_out i (Or.inl (by omega))]; exact hdata i hi
  -- 67..69 (3 insns) -> call `prepare_prk_key_block(ipad_const)` (43 insns)
  have h67 :
      let s1 := runN hkdfProg o 3 sP
      s1.pc = pc_prepare_prk_key_block ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 70 :: s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = sP.dmem ∧
      s1.gprs 12 = BitVec.ofNat 32 (4 * word_ipad_const) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s1.gprs r = sP.gprs r) := by
    dsimp only
    have hlsP' : LoopEndOutside sP.loopStack 33 648 := by rw [hlsP]; exact hls
    rw [runN_succ, step_lui hhP hfP (by rw [hpcP]; exact hkdfProg_67)
          (by decide) (by decide) (loopEndNe_of_outside hlsP' (by rw [hpcP]; decide) (by rw [hpcP]; decide))]
    dsimp only [advanceMai]; rw [hpcP]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_68)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsP' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_69)]
    · rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcsP], hlsP, rfl, by simp [setX]; decide, ?_⟩
      intro r hr; have hne : r ≠ 12 := by intro h; subst h; simp at hr
      simp [setX, hne]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hlsP' (by decide) (by decide)
  dsimp only at h67
  rcases h67 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hx12_1, hg1⟩
  have hpI := prepare_prk_key_block_spec o _ word_ipad_const 70 s.callStack (by decide)
    hpc1 hh1 hf1 hcs1 (by decide) (by rw [hls1]; exact hls_sub 94 308 (by decide) (by decide)) hx12_1
  dsimp only at hpI
  rcases hpI with ⟨hpcPI, hhPI, hfPI, hcsPI, hlsPI, hxorPI0, hxorPI1, hdmPI, hgPI⟩
  rcases (⟨runN hkdfProg o 43 (runN hkdfProg o 3 sP), rfl⟩ : ∃ x, runN hkdfProg o 43 (runN hkdfProg o 3 sP) = x) with ⟨sPI, hsPI⟩
  rw [hsPI] at hpcPI hhPI hfPI hcsPI hlsPI hxorPI0 hxorPI1 hdmPI hgPI
  -- 70 (1 insn) -> call `hmac_sha256_inner`
  have h70 :
      let s2 := runN hkdfProg o 1 sPI
      s2.pc = pc_hmac_sha256_inner ∧ s2.halted = false ∧ s2.faulted = false ∧
      s2.callStack = 71 :: s.callStack ∧ s2.loopStack = s.loopStack ∧ s2.dmem = sPI.dmem ∧
      s2.gprs = sPI.gprs := by
    dsimp only
    have hlsPI' : LoopEndOutside sPI.loopStack 33 648 := by rw [hlsPI, hls1]; exact hls
    rw [runN_succ, step_jal_call hhPI hfPI (by rw [hpcPI]; exact hkdfProg_70) (by rw [hpcPI]; decide)
          (loopEndNe_of_outside hlsPI' (by rw [hpcPI]; decide) (by rw [hpcPI]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, by rw [hpcPI, hcsPI], by rw [hlsPI, hls1], rfl, rfl⟩
  dsimp only at h70
  rcases h70 with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hg2⟩
  rcases (⟨runN hkdfProg o 1 sPI, rfl⟩ : ∃ x, runN hkdfProg o 1 sPI = x) with ⟨s2, hs2⟩
  rw [hs2] at hpc2 hh2 hf2 hcs2 hls2 hdm2 hg2
  let ipadKB := xorByteList (padKey64 prk) 0x36#8
  have hipadKB_len : ipadKB.length = 64 := by simp [ipadKB, xorByteList_length, padKey64_of_len32 _ hprk_len, hprk_len]
  have hdata2 : DataIntact s2.dmem := fun i hi => by
    rw [hdm2, hdmPI i (Or.inl (by omega)) (Or.inl (by omega)), hdm1]; exact hdataP i hi
  have hkbI : ∀ i, i < 64 → dmemUnmaskedByte s2.dmem word_msg_s0 word_msg_s1 i = ipadKB.getD i 0#8 := by
    have hprk_P : dmemUnmaskedBytes sP.dmem word_prk_s0 word_prk_s1 32 = prk := by
      rw [← hprk_eq]; unfold dmemUnmaskedBytes; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
      rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word,
          hdmP_out _ (Or.inl (by unfold word_prk_s0; omega)), hdmP_out _ (Or.inl (by unfold word_prk_s1; omega))]
    intro i hi
    have h := prk_keyBlock_ipad s2.dmem sP.dmem hdataP
      (by rw [hdm2, hxorPI0, hdm1]) (by rw [hdm2, hxorPI1, hdm1]) i hi
    rw [hprk_P] at h; exact h
  have hx14_2 : s2.gprs 14 = BitVec.ofNat 32 msgLen := by
    rw [hg2, hgPI 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hg1 14 (by decide), hx14P]
  have hIn := hmac_sha256_inner_spec o s2 ipadKB msgLen 71 s.callStack hipadKB_len
    (by dsimp only [msgLen]; split <;> omega) hdata2 hpc2 hh2 hf2 hcs2 (by decide)
    (by rw [hls2]; exact hls_sub 147 648 (by decide) (by decide)) hx14_2 hkbI
  rcases hIn with ⟨nIn, hpcIn, hhIn, hfIn, hcsIn, hlsIn, hdataIn, hstIn, hdmIn, hgIn⟩
  rcases (⟨runN hkdfProg o nIn s2, rfl⟩ : ∃ x, runN hkdfProg o nIn s2 = x) with ⟨sIn, hsIn⟩
  rw [hsIn] at hpcIn hhIn hfIn hcsIn hlsIn hdataIn hstIn hdmIn hgIn
  have hmsg2_eq : dmemUnmaskedBytes s2.dmem word_hmac_msg_s0 word_hmac_msg_s1 msgLen =
      hkdfExpandBlock prk info (blkIdx - 1) ++ info ++ [BitVec.ofNat 8 blkIdx] := by
    rw [← hmsgP]; unfold dmemUnmaskedBytes; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word, hdm2,
        hdmPI _ (Or.inr (by unfold word_hmac_msg_s0; omega)) (Or.inr (by unfold word_hmac_msg_s0; omega)),
        hdmPI _ (Or.inr (by unfold word_hmac_msg_s1; omega)) (Or.inr (by unfold word_hmac_msg_s1; omega)), hdm1]
  rw [hmsg2_eq] at hstIn
  -- 71..73 (3 insns) -> call `prepare_prk_key_block(opad_const)` (43 insns)
  have h71 :
      let s3 := runN hkdfProg o 3 sIn
      s3.pc = pc_prepare_prk_key_block ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = 74 :: s.callStack ∧ s3.loopStack = s.loopStack ∧ s3.dmem = sIn.dmem ∧
      s3.gprs 12 = BitVec.ofNat 32 (4 * word_opad_const) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s3.gprs r = sIn.gprs r) := by
    dsimp only
    have hlsIn' : LoopEndOutside sIn.loopStack 33 648 := by rw [hlsIn, hls2]; exact hls
    rw [runN_succ, step_lui hhIn hfIn (by rw [hpcIn]; exact hkdfProg_71)
          (by decide) (by decide) (loopEndNe_of_outside hlsIn' (by rw [hpcIn]; decide) (by rw [hpcIn]; decide))]
    dsimp only [advanceMai]; rw [hpcIn]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_72)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsIn' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_73)]
    · rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcsIn], by rw [hlsIn, hls2], rfl, by simp [setX]; decide, ?_⟩
      intro r hr; have hne : r ≠ 12 := by intro h; subst h; simp at hr
      simp [setX, hne]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hlsIn' (by decide) (by decide)
  dsimp only at h71
  rcases h71 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hx12_3, hg3⟩
  have hpO := prepare_prk_key_block_spec o _ word_opad_const 74 s.callStack (by decide)
    hpc3 hh3 hf3 hcs3 (by decide) (by rw [hls3]; exact hls_sub 94 308 (by decide) (by decide)) hx12_3
  dsimp only at hpO
  rcases hpO with ⟨hpcPO, hhPO, hfPO, hcsPO, hlsPO, hxorPO0, hxorPO1, hdmPO, hgPO⟩
  rcases (⟨runN hkdfProg o 43 (runN hkdfProg o 3 sIn), rfl⟩ : ∃ x, runN hkdfProg o 43 (runN hkdfProg o 3 sIn) = x) with ⟨sPO, hsPO⟩
  rw [hsPO] at hpcPO hhPO hfPO hcsPO hlsPO hxorPO0 hxorPO1 hdmPO hgPO
  -- 74 (1 insn) -> call `hmac_sha256_outer`
  have h74 :
      let s4 := runN hkdfProg o 1 sPO
      s4.pc = pc_hmac_sha256_outer ∧ s4.halted = false ∧ s4.faulted = false ∧
      s4.callStack = 75 :: s.callStack ∧ s4.loopStack = s.loopStack ∧ s4.dmem = sPO.dmem ∧
      s4.gprs = sPO.gprs := by
    dsimp only
    have hlsPO' : LoopEndOutside sPO.loopStack 33 648 := by rw [hlsPO, hls3]; exact hls
    rw [runN_succ, step_jal_call hhPO hfPO (by rw [hpcPO]; exact hkdfProg_74) (by rw [hpcPO]; decide)
          (loopEndNe_of_outside hlsPO' (by rw [hpcPO]; decide) (by rw [hpcPO]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, by rw [hpcPO, hcsPO], by rw [hlsPO, hls3], rfl, rfl⟩
  dsimp only at h74
  rcases h74 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, hg4⟩
  rcases (⟨runN hkdfProg o 1 sPO, rfl⟩ : ∃ x, runN hkdfProg o 1 sPO = x) with ⟨s4, hs4⟩
  rw [hs4] at hpc4 hh4 hf4 hcs4 hls4 hdm4 hg4
  let opadKB := xorByteList (padKey64 prk) 0x5c#8
  have hopadKB_len : opadKB.length = 64 := by simp [opadKB, xorByteList_length, padKey64_of_len32 _ hprk_len, hprk_len]
  have hdata4 : DataIntact s4.dmem := fun i hi => by
    rw [hdm4, hdmPO i (Or.inl (by omega)) (Or.inl (by omega)), hdm3]; exact hdataIn i hi
  have hkbO : ∀ i, i < 64 → dmemUnmaskedByte s4.dmem word_msg_s0 word_msg_s1 i = opadKB.getD i 0#8 := by
    have hprk_In : dmemUnmaskedBytes sIn.dmem word_prk_s0 word_prk_s1 32 = prk := by
      rw [← hprk_eq]; unfold dmemUnmaskedBytes; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
      rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word,
          hdmIn _ (Or.inl (by unfold word_prk_s0; omega)), hdmIn _ (Or.inl (by unfold word_prk_s1; omega)),
          hdm2, hdmPI _ (Or.inl (by unfold word_prk_s0; omega)) (Or.inl (by unfold word_prk_s0; omega)),
          hdmPI _ (Or.inl (by unfold word_prk_s1; omega)) (Or.inl (by unfold word_prk_s1; omega)),
          hdm1, hdmP_out _ (Or.inl (by unfold word_prk_s0; omega)), hdmP_out _ (Or.inl (by unfold word_prk_s1; omega))]
    intro i hi
    have h := prk_keyBlock_opad s4.dmem sIn.dmem hdataIn
      (by rw [hdm4, hxorPO0, hdm3]) (by rw [hdm4, hxorPO1, hdm3]) i hi
    rw [hprk_In] at h; exact h
  have hst4 : dmemReadWdr s4.dmem word_state_s0 ^^^ dmemReadWdr s4.dmem word_state_s1 =
      packShaState (sha256Blocks initShaState
        (sha256Pad (ipadKB ++ (hkdfExpandBlock prk info (blkIdx - 1) ++ info ++ [BitVec.ofNat 8 blkIdx])))
        ((sha256Pad (ipadKB ++ (hkdfExpandBlock prk info (blkIdx - 1) ++ info ++ [BitVec.ofNat 8 blkIdx]))).length / 64)) := by
    have hs0 : dmemReadWdr s4.dmem word_state_s0 = dmemReadWdr sIn.dmem word_state_s0 := by
      exact dmemReadWdr_congr _ (fun j hj => by rw [hdm4, hdmPO _ (Or.inr (by unfold word_state_s0; omega)) (Or.inr (by unfold word_state_s0; omega)), hdm3])
    have hs1 : dmemReadWdr s4.dmem word_state_s1 = dmemReadWdr sIn.dmem word_state_s1 := by
      exact dmemReadWdr_congr _ (fun j hj => by rw [hdm4, hdmPO _ (Or.inr (by unfold word_state_s1; omega)) (Or.inr (by unfold word_state_s1; omega)), hdm3])
    rw [hs0, hs1]; exact hstIn
  have hOut := hmac_sha256_outer_spec o s4 opadKB _ 75 s.callStack hopadKB_len hdata4
    hpc4 hh4 hf4 hcs4 (by decide) (by rw [hls4]; exact hls_sub 256 648 (by decide) (by decide)) hkbO hst4
  rcases hOut with ⟨nOut, hpcOut, hhOut, hfOut, hcsOut, hlsOut, hdataOut, hstOut, hdmOut, hgOut⟩
  rcases (⟨runN hkdfProg o nOut s4, rfl⟩ : ∃ x, runN hkdfProg o nOut s4 = x) with ⟨sOut, hsOut⟩
  rw [hsOut] at hpcOut hhOut hfOut hcsOut hlsOut hdataOut hstOut hdmOut hgOut
  have hgOut_pres : ∀ r : RegIdx, r ∈ [24, 25, 26, 27] → sOut.gprs r = s.gprs r := by
    intro r hr
    have hr5 : r ∈ [14, 24, 25, 26, 27] := mem_of_sub (by decide) hr
    have hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 5 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 11 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    rw [hgOut r hr5, hg4,
        hgPO r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2,
        hg3 r hr5, hgIn r hr5, hg2,
        hgPI r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2,
        hg1 r hr5, hgP r hr]
  -- 75..77 (3 insns) -> call `state_to_be_masked(x26, x27)` (83 insns)
  have h75 :
      let s5 := runN hkdfProg o 3 sOut
      s5.pc = pc_state_to_be_masked ∧ s5.halted = false ∧ s5.faulted = false ∧
      s5.callStack = 78 :: s.callStack ∧ s5.loopStack = s.loopStack ∧ s5.dmem = sOut.dmem ∧
      s5.gprs 12 = BitVec.ofNat 32 (4 * (word_okm_s0 + 8 * (blkIdx - 1))) ∧
      s5.gprs 13 = BitVec.ofNat 32 (4 * (word_okm_s1 + 8 * (blkIdx - 1))) ∧
      (∀ r : RegIdx, r ∈ [24, 25, 26, 27] → s5.gprs r = s.gprs r) := by
    dsimp only
    have hlsOut' : LoopEndOutside sOut.loopStack 33 648 := by rw [hlsOut, hls4]; exact hls
    rw [runN_succ, step_addi_reg hhOut hfOut (by rw [hpcOut]; exact hkdfProg_75)
          (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hlsOut' (by rw [hpcOut]; decide) (by rw [hpcOut]; decide))]
    dsimp only [advanceMai]; rw [hpcOut]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_76)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsOut' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdfProg_77)]
    · rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcsOut], by rw [hlsOut, hls4], rfl,
              by simp [setX, hgOut_pres 26 (by decide), hx26],
              by simp [setX, hgOut_pres 27 (by decide), hx27], ?_⟩
      intro r hr; have hne : r ≠ 12 ∧ r ≠ 13 := by refine ⟨?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp [setX, hne.1, hne.2, hgOut_pres r hr]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hlsOut' (by decide) (by decide)
  dsimp only at h75
  rcases h75 with ⟨hpc5, hh5, hf5, hcs5, hls5, hdm5, hx12_5, hx13_5, hg5⟩
  have hSt := state_to_be_masked_spec o _ (word_okm_s0 + 8 * (blkIdx - 1)) (word_okm_s1 + 8 * (blkIdx - 1)) 78 _ s.callStack
    (by unfold word_okm_s0; omega) (by unfold word_okm_s1; omega)
    (Or.inl (by unfold word_okm_s0 word_okm_s1; omega))
    (Or.inl (by unfold word_okm_s0 word_state_s1; omega))
    (by rw [hdm5]; exact hdataOut) hpc5 hh5 hf5 hcs5 (by decide)
    (by rw [hls5]; exact hls_sub 309 410 (by decide) (by decide)) hx12_5 hx13_5 (by rw [hdm5]; exact hstOut)
  dsimp only at hSt
  rcases hSt with ⟨hpcSt, hhSt, hfSt, hcsSt, hlsSt, _hxorSt, hbytesSt, hdmSt, hgSt⟩
  -- 78..82 (5 insns): advance `x26, x27, x24, x25`, branch `bne x25, x0, 41`
  rcases (⟨runN hkdfProg o 83 (runN hkdfProg o 3 sOut), rfl⟩ : ∃ x, runN hkdfProg o 83 (runN hkdfProg o 3 sOut) = x) with ⟨sSt, hsSt⟩
  rw [hsSt] at hpcSt hhSt hfSt hcsSt hlsSt hbytesSt hdmSt hgSt
  have h78 :
      let sE := runN hkdfProg o 5 sSt
      sE.pc = (if remBlocks > 1 then 41 else 83) ∧ sE.halted = false ∧ sE.faulted = false ∧
      sE.callStack = s.callStack ∧ sE.loopStack = s.loopStack ∧ sE.dmem = sSt.dmem ∧
      sE.gprs 24 = BitVec.ofNat 32 (blkIdx + 1) ∧
      sE.gprs 25 = BitVec.ofNat 32 (remBlocks - 1) ∧
      sE.gprs 26 = BitVec.ofNat 32 (4 * (word_okm_s0 + 8 * blkIdx)) ∧
      sE.gprs 27 = BitVec.ofNat 32 (4 * (word_okm_s1 + 8 * blkIdx)) := by
    dsimp only
    have hlsSt' : LoopEndOutside sSt.loopStack 33 648 := by rw [hlsSt, hls5]; exact hls
    have hx24_st : sSt.gprs 24 = BitVec.ofNat 32 blkIdx := by
      rw [hgSt 24 (by decide) (by decide) (by decide), hg5 24 (by decide), hx24]
    have hx25_st : sSt.gprs 25 = BitVec.ofNat 32 remBlocks := by
      rw [hgSt 25 (by decide) (by decide) (by decide), hg5 25 (by decide), hx25]
    have hx26_st : sSt.gprs 26 = BitVec.ofNat 32 (4 * (word_okm_s0 + 8 * (blkIdx - 1))) := by
      rw [hgSt 26 (by decide) (by decide) (by decide), hg5 26 (by decide), hx26]
    have hx27_st : sSt.gprs 27 = BitVec.ofNat 32 (4 * (word_okm_s1 + 8 * (blkIdx - 1))) := by
      rw [hgSt 27 (by decide) (by decide) (by decide), hg5 27 (by decide), hx27]
    rw [runN_succ, step_addi_reg hhSt hfSt (by rw [hpcSt]; exact hkdfProg_78)
          (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hlsSt' (by rw [hpcSt]; decide) (by rw [hpcSt]; decide))]
    dsimp only [advanceMai]; rw [hpcSt]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_79)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsSt' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_80)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsSt' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_81)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsSt' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bne_zero (hp := hkdfProg_82)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsSt' (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    have hx25' : BitVec.ofNat 32 remBlocks + 0xffffffff#32 = BitVec.ofNat 32 (remBlocks - 1) :=
      bv32_ofNat_sub1_pos remBlocks hrem
    have hadd1 : BitVec.ofNat 32 blkIdx + 1#32 = BitVec.ofNat 32 (blkIdx + 1) := by
      rw [show (1#32 : Word32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]
    have h26' : BitVec.ofNat 32 (4 * (word_okm_s0 + 8 * (blkIdx - 1))) + 32#32 = BitVec.ofNat 32 (4 * (word_okm_s0 + 8 * blkIdx)) := by
      rw [bv32_add_32]; exact congrArg (BitVec.ofNat 32) (by omega)
    have h27' : BitVec.ofNat 32 (4 * (word_okm_s1 + 8 * (blkIdx - 1))) + 32#32 = BitVec.ofNat 32 (4 * (word_okm_s1 + 8 * blkIdx)) := by
      rw [bv32_add_32]; exact congrArg (BitVec.ofNat 32) (by omega)
    refine ⟨?_, rfl, rfl, hcsSt, by rw [hlsSt, hls5], rfl,
            by simp [setX, hx24_st, hadd1], by simp [setX, hx25_st, hx25'],
            by simp [setX, hx26_st, h26'], by simp [setX, hx27_st, h27']⟩
    simp [setX, hx25_st, hx25']
    by_cases hgt : remBlocks > 1
    · simp [hgt]; intro h; have hv := congrArg BitVec.toNat h; simp at hv; omega
    · have heq : remBlocks - 1 = 0 := by omega
      simp [hgt, heq]
  dsimp only at h78
  rcases h78 with ⟨hpcE, hhE, hfE, hcsE, hlsE, hdmE, hx24E, hx25E, hx26E, hx27E⟩
  -- Compose!
  refine ⟨nP + 3 + 43 + 1 + nIn + 3 + 43 + 1 + nOut + 3 + 83 + 5, ?_⟩
  dsimp only
  rw [runN_add (a := nP + 3 + 43 + 1 + nIn + 3 + 43 + 1 + nOut + 3 + 83),
      runN_add (a := nP + 3 + 43 + 1 + nIn + 3 + 43 + 1 + nOut + 3),
      runN_add (a := nP + 3 + 43 + 1 + nIn + 3 + 43 + 1 + nOut),
      runN_add (a := nP + 3 + 43 + 1 + nIn + 3 + 43 + 1),
      runN_add (a := nP + 3 + 43 + 1 + nIn + 3 + 43),
      runN_add (a := nP + 3 + 43 + 1 + nIn + 3),
      runN_add (a := nP + 3 + 43 + 1 + nIn),
      runN_add (a := nP + 3 + 43 + 1),
      runN_add (a := nP + 3 + 43),
      runN_add (a := nP + 3),
      runN_add (a := nP),
      hsP, hsPI, hs2, hsIn, hsPO, hs4, hsOut, hsSt]
  refine ⟨hpcE, hhE, hfE, hcsE, hlsE, ?_, ?_, ?_, hx24E, hx25E, hx26E, hx27E⟩
  · intro i hi
    rw [hdmE, hdmSt i (Or.inl (by unfold word_okm_s0; omega)) (Or.inl (by unfold word_okm_s1; omega)), hdm5]
    exact hdataOut i hi
  · rw [hdmE, hbytesSt]
    cases hblk : blkIdx with
    | zero => omega
    | succ m =>
      simp only [hkdfExpandBlock, Nat.add_sub_cancel]
      exact sha256_outer_eq_hmac prk
        (hkdfExpandBlock prk info m ++ info ++ [BitVec.ofNat 8 (m + 1)]) (Or.inr hprk_len)
  · intro w hw0 hw1 hw2 hw3
    rw [hdmE, hdmSt w (by omega) (by omega), hdm5,
        hdmOut w (by omega), hdm4, hdmPO w (by omega) (by omega), hdm3,
        hdmIn w (by omega), hdm2, hdmPI w (by omega) (by omega), hdm1, hdmP_out w hw3]

/-- Induction over `remBlocks` remaining Expand blocks (pc 41..83). -/
private theorem expand_loop_spec (o : Oracles) (prk info : List Byte) (infoLen : Nat)
    (hprk_len : prk.length = 32) (hilen : infoLen ≤ 86) :
    ∀ (remBlocks : Nat), 1 ≤ remBlocks →
    ∀ (blkIdx : Nat), 1 ≤ blkIdx → blkIdx + remBlocks - 1 ≤ 8 →
    ∀ (s : State),
    DataIntact s.dmem →
    s.pc = 41 → s.halted = false → s.faulted = false →
    LoopEndOutside s.loopStack 33 648 →
    dmemUnmaskedBytes s.dmem word_prk_s0 word_prk_s1 32 = prk →
    dmemReadBytes s.dmem (4 * word_info) infoLen = info →
    s.dmem word_info_len = BitVec.ofNat 32 infoLen →
    (∀ j, 1 ≤ j → j < blkIdx →
      dmemUnmaskedBytes s.dmem (word_okm_s0 + 8 * (j - 1)) (word_okm_s1 + 8 * (j - 1)) 32 =
        hkdfExpandBlock prk info j) →
    s.gprs 24 = BitVec.ofNat 32 blkIdx →
    s.gprs 25 = BitVec.ofNat 32 remBlocks →
    s.gprs 26 = BitVec.ofNat 32 (4 * (word_okm_s0 + 8 * (blkIdx - 1))) →
    s.gprs 27 = BitVec.ofNat 32 (4 * (word_okm_s1 + 8 * (blkIdx - 1))) →
    ∃ n : Nat,
      let s' := runN hkdfProg o n s
      s'.pc = 83 ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
      DataIntact s'.dmem ∧
      dmemUnmaskedBytes s'.dmem word_prk_s0 word_prk_s1 32 = prk ∧
      (∀ j, 1 ≤ j → j ≤ blkIdx + remBlocks - 1 →
        dmemUnmaskedBytes s'.dmem (word_okm_s0 + 8 * (j - 1)) (word_okm_s1 + 8 * (j - 1)) 32 =
          hkdfExpandBlock prk info j) := by
  intro remBlocks
  induction remBlocks with
  | zero => intro h; omega
  | succ m ih =>
    intro _ blkIdx hblk_lo hblk_hi s hdata hpc hh hf hls hprk hinfo hilen_dm hdone hx24 hx25 hx26 hx27
    have h1 := expand_one_block o s prk info infoLen blkIdx (m + 1) hprk_len hilen hblk_lo (by omega)
      (by omega) hblk_hi hdata hpc hh hf hls hprk hinfo hilen_dm
      (fun hgt => hdone (blkIdx - 1) (by omega) (by omega)) hx24 hx25 hx26 hx27
    rcases h1 with ⟨n1, hpc1, hh1, hf1, hcs1, hls1, hdata1, hcur1, hdm1_out, hx24_1, hx25_1, hx26_1, hx27_1⟩
    let s1 := runN hkdfProg o n1 s
    have hprk1 : dmemUnmaskedBytes s1.dmem word_prk_s0 word_prk_s1 32 = prk := by
      rw [← hprk]; unfold dmemUnmaskedBytes; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
      rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word,
          hdm1_out _ (Or.inl (by unfold word_prk_s0 word_okm_s0; omega)) (Or.inl (by unfold word_prk_s0 word_okm_s1; omega))
            (Or.inl (by unfold word_prk_s0; omega)) (Or.inl (by unfold word_prk_s0; omega)),
          hdm1_out _ (Or.inl (by unfold word_prk_s1 word_okm_s0; omega)) (Or.inl (by unfold word_prk_s1 word_okm_s1; omega))
            (Or.inl (by unfold word_prk_s1; omega)) (Or.inl (by unfold word_prk_s1; omega))]
    have hdone1 : ∀ j, 1 ≤ j → j < blkIdx + 1 →
        dmemUnmaskedBytes s1.dmem (word_okm_s0 + 8 * (j - 1)) (word_okm_s1 + 8 * (j - 1)) 32 =
          hkdfExpandBlock prk info j := by
      intro j hj1 hj2
      by_cases hjeq : j = blkIdx
      · subst hjeq; exact hcur1
      · rw [← hdone j hj1 (by omega)]
        unfold dmemUnmaskedBytes; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
        rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word,
            hdm1_out _ (Or.inl (by omega)) (Or.inl (by unfold word_okm_s0 word_okm_s1; omega))
              (Or.inl (by unfold word_okm_s0; omega)) (Or.inl (by unfold word_okm_s0; omega)),
            hdm1_out _ (Or.inr (by unfold word_okm_s0 word_okm_s1; omega)) (Or.inl (by omega))
              (Or.inl (by unfold word_okm_s1; omega)) (Or.inl (by unfold word_okm_s1; omega))]
    cases m with
    | zero =>
      refine ⟨n1, ?_⟩
      refine ⟨by simpa using hpc1, hh1, hf1, hcs1, hls1, hdata1, hprk1, ?_⟩
      intro j hj1 hj2
      exact hdone1 j hj1 (by omega)
    | succ m' =>
      have hgt : m' + 1 + 1 > 1 := by omega
      simp only [hgt, ite_true] at hpc1
      have hinfo1 : dmemReadBytes s1.dmem (4 * word_info) infoLen = info := by
        rw [← hinfo]; unfold dmemReadBytes; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
        rw [dmemGetByte_word, dmemGetByte_word,
            hdm1_out _ (Or.inl (by unfold word_info word_okm_s0; omega)) (Or.inl (by unfold word_info word_okm_s1; omega))
              (Or.inl (by unfold word_info; omega)) (Or.inl (by unfold word_info; omega))]
      have hilen1 : s1.dmem word_info_len = BitVec.ofNat 32 infoLen := by
        rw [hdm1_out word_info_len (Or.inr (by unfold word_info_len word_okm_s0; omega))
              (Or.inr (by unfold word_info_len word_okm_s1; omega))
              (Or.inr (by decide)) (Or.inl (by decide)), hilen_dm]
      have hrec := ih (by omega) (blkIdx + 1) (by omega) (by omega) s1
        hdata1 hpc1 hh1 hf1 (by rw [hls1]; exact hls) hprk1 hinfo1 hilen1 hdone1
        hx24_1 (by simpa using hx25_1) (by simpa using hx26_1) (by simpa using hx27_1)
      rcases hrec with ⟨n2, hpc2, hh2, hf2, hcs2, hls2, hdata2, hprk2, hdone2⟩
      refine ⟨n1 + n2, ?_⟩
      dsimp only; rw [runN_add]
      refine ⟨hpc2, hh2, hf2, by rw [hcs2, hcs1], by rw [hls2, hls1], hdata2, hprk2, ?_⟩
      intro j hj1 hj2
      exact hdone2 j hj1 (by omega)

theorem okm_blocks_concat (dm : Dmem) (prk info : List Byte) (_hprk : prk.length = 32) :
    ∀ (N : Nat),
    (∀ j, 1 ≤ j → j ≤ N →
      dmemUnmaskedBytes dm (word_okm_s0 + 8 * (j - 1)) (word_okm_s1 + 8 * (j - 1)) 32 =
        hkdfExpandBlock prk info j) →
    dmemUnmaskedBytes dm word_okm_s0 word_okm_s1 (32 * N) = hkdfExpandBlocks prk info N := by
  intro N
  induction N with
  | zero => intro _; rfl
  | succ m ih =>
    intro hall
    have hprev := ih (fun j h1 h2 => hall j h1 (by omega))
    have hlast := hall (m + 1) (by omega) (Nat.le_refl _)
    have hlen_blocks : (hkdfExpandBlocks prk info m).length = 32 * m := by
      rw [← hprev]; exact dmemUnmaskedBytes_length _ _ _ _
    have hlen_last : (hkdfExpandBlock prk info (m + 1)).length = 32 := by
      rw [← hlast]; exact dmemUnmaskedBytes_length _ _ _ _
    apply list_eq_of_getD 0#8
    · simp [dmemUnmaskedBytes_length, hkdfExpandBlocks, hlen_blocks, hlen_last]; omega
    intro i hi
    rw [dmemUnmaskedBytes_length] at hi
    rw [dmemUnmaskedBytes_getD _ _ _ _ i hi]
    unfold hkdfExpandBlocks
    have hget_app : ∀ (a b : List Byte) (idx : Nat),
        (a ++ b).getD idx 0#8 = if idx < a.length then a.getD idx 0#8 else b.getD (idx - a.length) 0#8 := by
      intro a b idx; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
    rw [hget_app, hlen_blocks]
    by_cases hlt : i < 32 * m
    · simp only [hlt, ite_true]
      rw [← hprev, dmemUnmaskedBytes_getD _ _ _ _ i hlt]
    · simp only [hlt, ite_false]
      rw [← hlast, dmemUnmaskedBytes_getD _ _ _ _ (i - 32 * m) (by omega)]
      rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word]
      have ha : word_okm_s0 + i / 4 = word_okm_s0 + 8 * (m + 1 - 1) + (i - 32 * m) / 4 := by omega
      have hb : word_okm_s1 + i / 4 = word_okm_s1 + 8 * (m + 1 - 1) + (i - 32 * m) / 4 := by omega
      have hc : i % 4 = (i - 32 * m) % 4 := by omega
      rw [ha, hb, hc]

theorem hkdf_expand_sha256_masked_spec (o : Oracles) (s : State)
    (prk info : List Byte) (infoLen numBlocks retPc : Nat) (cs : List Nat)
    (hprk_len : prk.length = 32)
    (hilen : infoLen ≤ 86) (hnum_lo : 1 ≤ numBlocks) (hnum_hi : numBlocks ≤ 8)
    (hdata : DataIntact s.dmem)
    (hpc : s.pc = pc_hkdf_expand_sha256_masked)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 33 648)
    (hprk : dmemUnmaskedBytes s.dmem word_prk_s0 word_prk_s1 32 = prk)
    (hinfo : dmemReadBytes s.dmem (4 * word_info) infoLen = info)
    (hinfo_len : s.dmem word_info_len = BitVec.ofNat 32 infoLen)
    (hnum : s.dmem word_num_okm_blocks = BitVec.ofNat 32 numBlocks) :
    ∃ n : Nat,
      let s' := runN hkdfProg o n s
      s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
      DataIntact s'.dmem ∧
      dmemUnmaskedBytes s'.dmem word_prk_s0 word_prk_s1 32 = prk ∧
      dmemUnmaskedBytes s'.dmem word_okm_s0 word_okm_s1 (32 * numBlocks) =
        hkdfExpandBlocks prk info numBlocks := by
  change s.pc = 33 at hpc
  -- 33..40 (8 insns)
  have h1 :
      let s1 := runN hkdfProg o 8 s
      s1.pc = 41 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.gprs 24 = BitVec.ofNat 32 1 ∧
      s1.gprs 25 = BitVec.ofNat 32 numBlocks ∧
      s1.gprs 26 = BitVec.ofNat 32 (4 * (word_okm_s0 + 8 * 0)) ∧
      s1.gprs 27 = BitVec.ofNat 32 (4 * (word_okm_s1 + 8 * 0)) := by
    dsimp only
    rw [runN_succ, step_addi_reg hhalt hfault (by rw [hpc]; exact hkdfProg_33)
          (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_34)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_35)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdfProg_36)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_37)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_38)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdfProg_39)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdfProg_40)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    have ha_nb : addrOffset 0x708#32 0 / 4 = word_num_okm_blocks := by decide
    exact ⟨rfl, rfl, rfl, hcs, rfl, rfl,
           by simp [setX], by simp [setX, ha_nb, hnum],
           by simp [setX]; decide, by simp [setX]; decide⟩
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hx24_1, hx25_1, hx26_1, hx27_1⟩
  have hL := expand_loop_spec o prk info infoLen hprk_len hilen numBlocks hnum_lo 1 (by omega) (by omega)
    (runN hkdfProg o 8 s) (by rw [hdm1]; exact hdata) hpc1 hh1 hf1 (by rw [hls1]; exact hls)
    (by rw [hdm1]; exact hprk) (by rw [hdm1]; exact hinfo) (by rw [hdm1]; exact hinfo_len)
    (fun j h1 h2 => by omega) hx24_1 hx25_1 hx26_1 hx27_1
  rcases hL with ⟨nL, hpc2, hh2, hf2, hcs2, hls2, hdata2, hprk2, hdone2⟩
  refine ⟨8 + nL + 1, ?_⟩
  dsimp only; rw [runN_add (a := 8 + nL), runN_add (a := 8)]
  have hls2' : LoopEndOutside (runN hkdfProg o nL (runN hkdfProg o 8 s)).loopStack 33 648 := by
    rw [hls2, hls1]; exact hls
  rw [runN_succ, step_ret hh2 hf2 (by rw [hpc2]; exact hkdfProg_83) (by rw [hcs2, hcs1]) hret
        (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
  rw [runN_zero]; dsimp only [advanceMai]
  refine ⟨rfl, rfl, rfl, rfl, by rw [hls2, hls1], hdata2, hprk2, ?_⟩
  exact okm_blocks_concat _ prk info hprk_len numBlocks (fun j hj1 hj2 => hdone2 j hj1 (by omega))

-- ============================================================================
-- 3. `hkdf_sha256_masked` (pc 2..4) and Top-Level `main_hkdf_sha256_correct` (pc 0..1)
-- ============================================================================

theorem hkdf_sha256_masked_spec (o : Oracles) (s : State)
    (ikmLen infoLen numBlocks retPc : Nat) (cs : List Nat)
    (hikm : ikmLen ≤ 96) (hilen : infoLen ≤ 86) (hnum_lo : 1 ≤ numBlocks) (hnum_hi : numBlocks ≤ 8)
    (hdata : DataIntact s.dmem)
    (hpc : s.pc = pc_hkdf_sha256_masked)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 2 648)
    (hikm_len : s.dmem word_ikm_len = BitVec.ofNat 32 ikmLen)
    (hinfo_len : s.dmem word_info_len = BitVec.ofNat 32 infoLen)
    (hnum : s.dmem word_num_okm_blocks = BitVec.ofNat 32 numBlocks) :
    ∃ n : Nat,
      let s' := runN hkdfProg o n s
      let salt := dmemReadBytes s.dmem (4 * word_salt) 64
      let ikm := dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen
      let info := dmemReadBytes s.dmem (4 * word_info) infoLen
      let prk := hkdfExtract salt ikm
      s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
      dmemUnmaskedBytes s'.dmem word_prk_s0 word_prk_s1 32 = prk ∧
      dmemUnmaskedBytes s'.dmem word_okm_s0 word_okm_s1 (32 * numBlocks) =
        hkdfExpandBlocks prk info numBlocks := by
  change s.pc = 2 at hpc
  have hls_sub : ∀ a b, 2 ≤ a → b ≤ 648 → LoopEndOutside s.loopStack a b := by
    intro a b ha hb
    cases h : s.loopStack with
    | nil => trivial
    | cons f _ => simp only [LoopEndOutside, h] at hls ⊢; omega
  -- pc 2: jal x1, hkdf_extract_sha256_masked
  have h1 :
      let s1 := runN hkdfProg o 1 s
      s1.pc = pc_hkdf_extract_sha256_masked ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 3 :: retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem := by
    dsimp only
    rw [runN_succ, step_jal_call hhalt hfault (by rw [hpc]; exact hkdfProg_2) (by rw [hpc]; decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, by rw [hpc, hcs], rfl, rfl⟩
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1⟩
  have hExt := hkdf_extract_sha256_masked_spec o (runN hkdfProg o 1 s) ikmLen 3 (retPc :: cs) hikm
    (by rw [hdm1]; exact hdata) hpc1 hh1 hf1 hcs1 (by decide)
    (by rw [hls1]; exact hls_sub 5 648 (by decide) (by decide)) (by rw [hdm1]; exact hikm_len)
  rcases hExt with ⟨nExt, hpc2, hh2, hf2, hcs2, hls2, hdata2, hprk2, hdm2_out⟩
  rw [hdm1] at hprk2
  let s2 := runN hkdfProg o nExt (runN hkdfProg o 1 s)
  -- pc 3: jal x1, hkdf_expand_sha256_masked
  have h3 :
      let s3 := runN hkdfProg o 1 s2
      s3.pc = pc_hkdf_expand_sha256_masked ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = 4 :: retPc :: cs ∧ s3.loopStack = s.loopStack ∧ s3.dmem = s2.dmem := by
    dsimp only
    have hls2' : LoopEndOutside s2.loopStack 2 648 := by rw [hls2, hls1]; exact hls
    rw [runN_succ, step_jal_call hh2 hf2 (by rw [hpc2]; exact hkdfProg_3) (by rw [hpc2]; decide)
          (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, by rw [hpc2, hcs2], by rw [hls2, hls1], rfl⟩
  dsimp only at h3
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3⟩
  let salt := dmemReadBytes s.dmem (4 * word_salt) 64
  let ikm := dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen
  let info := dmemReadBytes s.dmem (4 * word_info) infoLen
  let prk := hkdfExtract salt ikm
  have hprk_len : prk.length = 32 := by dsimp only [prk, salt, ikm]; rw [← hprk2]; exact dmemUnmaskedBytes_length _ _ _ _
  have hinfo3 : dmemReadBytes (runN hkdfProg o 1 s2).dmem (4 * word_info) infoLen = info := by
    unfold dmemReadBytes info; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    rw [dmemGetByte_word, dmemGetByte_word, hdm3,
        hdm2_out _ (Or.inl (by unfold word_info; omega)) (Or.inl (by unfold word_info; omega)) (Or.inl (by unfold word_info; omega)), hdm1]
  have hilen3 : (runN hkdfProg o 1 s2).dmem word_info_len = BitVec.ofNat 32 infoLen := by
    rw [hdm3, hdm2_out word_info_len (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)), hdm1, hinfo_len]
  have hnum3 : (runN hkdfProg o 1 s2).dmem word_num_okm_blocks = BitVec.ofNat 32 numBlocks := by
    rw [hdm3, hdm2_out word_num_okm_blocks (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)), hdm1, hnum]
  have hExp := hkdf_expand_sha256_masked_spec o (runN hkdfProg o 1 s2) prk info infoLen numBlocks 4 (retPc :: cs)
    hprk_len hilen hnum_lo hnum_hi (by rw [hdm3]; exact hdata2) hpc3 hh3 hf3 hcs3 (by decide)
    (by rw [hls3]; exact hls_sub 33 648 (by decide) (by decide))
    (by rw [hdm3]; exact hprk2) hinfo3 hilen3 hnum3
  rcases hExp with ⟨nExp, hpc4, hh4, hf4, hcs4, hls4, _hdata4, hprk4, hokm4⟩
  -- pc 4: ret
  refine ⟨1 + nExt + 1 + nExp + 1, ?_⟩
  dsimp only
  rw [runN_add (a := 1 + nExt + 1 + nExp), runN_add (a := 1 + nExt + 1),
      runN_add (a := 1 + nExt), runN_add (a := 1)]
  have hls4' : LoopEndOutside (runN hkdfProg o nExp (runN hkdfProg o 1 s2)).loopStack 2 648 := by
    rw [hls4, hls3]; exact hls
  rw [runN_succ, step_ret hh4 hf4 (by rw [hpc4]; exact hkdfProg_4) hcs4 hret
        (loopEndNe_of_outside hls4' (by rw [hpc4]; decide) (by rw [hpc4]; decide))]
  rw [runN_zero]; dsimp only [advanceMai]
  exact ⟨rfl, rfl, rfl, rfl, by rw [hls4, hls3], hprk4, hokm4⟩

/-- **Top-Level End-to-End Correctness Theorem** for OpenTitan's masked HKDF-SHA256 OTBN app.
    Starting from any valid initial DMEM (with `.data` loaded via `loadInitData` or satisfying
    `DataIntact`, arbitrary 64B `salt`, arbitrary shared `ikm_s0/ikm_s1` of length `0 ≤ ikmLen ≤ 96`,
    arbitrary `info` of length `0 ≤ infoLen ≤ 86`, and `1 ≤ numBlocks ≤ 8`) and ANY URND / MAI
    randomness oracles `o : Oracles`, running `hkdfProg` from `pc_main = 0` terminates cleanly at
    `ecall` (`halted = true`, `faulted = false`) and writes boolean shares whose unmasked values
    exactly equal RFC 5869 `hkdfExtract` and `hkdfExpandBlocks`. -/
theorem main_hkdf_sha256_correct (o : Oracles) (dm0 : Dmem)
    (ikmLen infoLen numBlocks : Nat)
    (hikm : ikmLen ≤ 96) (hilen : infoLen ≤ 86) (hnum_lo : 1 ≤ numBlocks) (hnum_hi : numBlocks ≤ 8)
    (hdata : DataIntact dm0)
    (hikm_len : dm0 word_ikm_len = BitVec.ofNat 32 ikmLen)
    (hinfo_len : dm0 word_info_len = BitVec.ofNat 32 infoLen)
    (hnum : dm0 word_num_okm_blocks = BitVec.ofNat 32 numBlocks) :
    let initState : State := { dmem := dm0, pc := pc_main }
    let salt := dmemReadBytes dm0 (4 * word_salt) 64
    let ikm := dmemUnmaskedBytes dm0 word_ikm_s0 word_ikm_s1 ikmLen
    let info := dmemReadBytes dm0 (4 * word_info) infoLen
    let prk := hkdfExtract salt ikm
    ∃ n : Nat,
      let s' := runN hkdfProg o n initState
      s'.halted = true ∧
      s'.faulted = false ∧
      dmemUnmaskedBytes s'.dmem word_prk_s0 word_prk_s1 32 = prk ∧
      dmemUnmaskedBytes s'.dmem word_okm_s0 word_okm_s1 (32 * numBlocks) =
        hkdfExpandBlocks prk info numBlocks := by
  dsimp only
  let s0 : State := { dmem := dm0, pc := pc_main }
  -- pc 0: jal x1, hkdf_sha256_masked
  have h0 :
      let s1 := runN hkdfProg o 1 s0
      s1.pc = pc_hkdf_sha256_masked ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = [1] ∧ s1.loopStack = [] ∧ s1.dmem = dm0 := by
    dsimp only
    rw [runN_succ, step_jal_call (s := s0) rfl rfl hkdfProg_0 (by simp [s0, pc_main]) (by simp [s0, LoopEndNe])]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at h0
  rcases h0 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1⟩
  have hMain := hkdf_sha256_masked_spec o (runN hkdfProg o 1 s0) ikmLen infoLen numBlocks 1 []
    hikm hilen hnum_lo hnum_hi (by rw [hdm1]; exact hdata) hpc1 hh1 hf1 hcs1 (by decide)
    (by rw [hls1]; trivial) (by rw [hdm1]; exact hikm_len) (by rw [hdm1]; exact hinfo_len)
    (by rw [hdm1]; exact hnum)
  rcases hMain with ⟨nMain, hpc2, hh2, hf2, _hcs2, _hls2, hprk2, hokm2⟩
  rw [hdm1] at hprk2 hokm2
  -- pc 1: ecall -> halted = true, faulted = false!
  refine ⟨1 + nMain + 1, ?_⟩
  rw [runN_add (a := 1 + nMain), runN_add (a := 1)]
  rw [runN_succ, step_ecall hh2 hf2 (by rw [hpc2]; exact hkdfProg_1)]
  rw [runN_zero]; dsimp only [advanceMai]
  exact ⟨rfl, rfl, hprk2, hokm2⟩

end OtbnHkdf.HkdfProof
