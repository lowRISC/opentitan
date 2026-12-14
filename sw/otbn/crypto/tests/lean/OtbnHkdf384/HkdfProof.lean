-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  End-to-end machine-checked correctness proof of OpenTitan's masked
  HKDF-SHA384 OTBN application (`run_hkdf_sha384.s` + `hkdf_sha384_masked.s`
  + `sha384_masked.s`) against FIPS 180-4 / RFC 2104 / RFC 5869 (`OtbnHkdf384.Spec`).

  Top-level theorem: `main_hkdf_sha384_correct`
    For ALL 128-byte salts, ALL boolean-shared IKM (`0 ≤ ikmLen ≤ 128`),
    ALL unmasked info (`0 ≤ infoLen ≤ 86`), ALL `1 ≤ numBlocks ≤ 6`, and
    ALL arbitrary URND and MAI randomness oracle streams `o : Oracles`,
    running `hkdf384Prog` from `pc_main = 0` terminates cleanly at `ecall`
    (`halted = true`, `faulted = false` — passing both `w8 == w9` and `INSN_CNT`
    FI checks on every SHA-384 invocation) with:
      1. `dmemUnmaskedBytes s'.dmem word_prk_s0 word_prk_s1 48 = hkdfExtract384 salt ikm`
      2. `dmemUnmaskedBytes s'.dmem word_okm_s0 word_okm_s1 (48 * numBlocks) = hkdfExpandBlocks384 (hkdfExtract384 salt ikm) info numBlocks`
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
import OtbnHkdf384.HmacProof

namespace OtbnHkdf384.HkdfProof
open OtbnHkdf.ISA
open OtbnHkdf.Spec hiding Word32
open OtbnHkdf.Lemmas
open OtbnHkdf.SymExec
open OtbnHkdf.SymExec.StepRules
open OtbnHkdf.Sha256BlockProof (getLane32_dmemReadWdr)
open OtbnHkdf.HkdfSubroutines hiding runN_zero
open OtbnHkdf.HmacProof
open OtbnHkdf384.Spec
open OtbnHkdf384.Program
open OtbnHkdf384.Lemmas
open OtbnHkdf384.Sha384Subroutines
open OtbnHkdf384.Sha384BlockProof
open OtbnHkdf384.HkdfSubroutines
open OtbnHkdf384.HmacProof

-- ============================================================================
-- 0. Key-block & RFC 2104 / RFC 5869 algebraic helpers (SHA-384, B = 128, L = 48)
-- ============================================================================

theorem padKey128_of_len128 (k : List Byte) (hk : k.length = 128) :
    padKey128 k = k := by
  unfold padKey128
  simp [hk]

theorem padKey128_of_len48 (k : List Byte) (hk : k.length = 48) :
    padKey128 k = k ++ List.replicate 80 0x00#8 := by
  unfold padKey128
  simp [hk]

private theorem xorByteList384_length (a : List Byte) (b : Byte) :
    (xorByteList a b).length = a.length := by
  simp [xorByteList]

private theorem xorByteList384_getD (a : List Byte) (b : Byte) (i : Nat) (hi : i < a.length) :
    (xorByteList a b).getD i 0#8 = a.getD i 0#8 ^^^ b := by
  simp [xorByteList, List.getD_eq_getElem?_getD, hi]

private theorem ipad_lane32 (k : Nat) (hk : k < 8) :
    getLane32 (packLanes32 0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32
                           0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32) k = 0x36363636#32 := by
  have hall : ∀ j : Fin 8,
      getLane32 (packLanes32 0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32
                             0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32) j.val = 0x36363636#32 := by decide
  exact hall ⟨k, hk⟩

private theorem opad_lane32 (k : Nat) (hk : k < 8) :
    getLane32 (packLanes32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32
                           0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32) k = 0x5c5c5c5c#32 := by
  have hall : ∀ j : Fin 8,
      getLane32 (packLanes32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32
                             0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32) j.val = 0x5c5c5c5c#32 := by decide
  exact hall ⟨k, hk⟩

theorem salt384_keyBlock_ipad (dm dm0 : Dmem) (hdata : DataIntact384 dm0)
    (hall : ∀ j, j < 4 →
      dmemReadWdr dm (word_msg_s0 + 8 * j) ^^^ dmemReadWdr dm (word_msg_s1 + 8 * j) =
        dmemReadWdr dm0 (word_salt + 8 * j) ^^^ dmemReadWdr dm0 word_ipad_const) :
    ∀ i, i < 128 →
      dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
        (xorByteList (padKey128 (dmemReadBytes dm0 (4 * word_salt) 128)) 0x36#8).getD i 0#8 := by
  intro i hi
  have hlen : (dmemReadBytes dm0 (4 * word_salt) 128).length = 128 := dmemReadBytes_length _ _ _
  rw [padKey128_of_len128 _ hlen, xorByteList384_getD _ _ i (by omega), dmemReadBytes_getD _ _ _ i hi]
  let j := i / 32
  let r := i % 32
  have hj : j < 4 := by dsimp only [j]; omega
  have hr : r < 32 := by dsimp only [r]; omega
  have hshift : dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
      dmemUnmaskedByte dm (word_msg_s0 + 8 * j) (word_msg_s1 + 8 * j) r := by
    unfold dmemUnmaskedByte
    rw [show 4 * word_msg_s0 + i = 4 * (word_msg_s0 + 8 * j) + r by dsimp only [j, r]; omega,
        show 4 * word_msg_s1 + i = 4 * (word_msg_s1 + 8 * j) + r by dsimp only [j, r]; omega]
  rw [hshift, dmemUnmaskedByte_of_wdr _ _ _ _ hr, hall j hj, dataIntact384_ipad_const hdata,
      getLane32_xor, getLane32_dmemReadWdr dm0 (word_salt + 8 * j) (r / 4) (by omega),
      ipad_lane32 (r / 4) (by omega), byte_xor_ipad_const _ (r % 4) (by omega), dmemGetByte_word]
  have hw : word_salt + 8 * j + r / 4 = word_salt + i / 4 := by dsimp only [j, r]; omega
  have hm : r % 4 = i % 4 := by dsimp only [r]; omega
  rw [hw, hm]

theorem salt384_keyBlock_opad (dm dm0 : Dmem) (hdata : DataIntact384 dm0)
    (hall : ∀ j, j < 4 →
      dmemReadWdr dm (word_msg_s0 + 8 * j) ^^^ dmemReadWdr dm (word_msg_s1 + 8 * j) =
        dmemReadWdr dm0 (word_salt + 8 * j) ^^^ dmemReadWdr dm0 word_opad_const) :
    ∀ i, i < 128 →
      dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
        (xorByteList (padKey128 (dmemReadBytes dm0 (4 * word_salt) 128)) 0x5c#8).getD i 0#8 := by
  intro i hi
  have hlen : (dmemReadBytes dm0 (4 * word_salt) 128).length = 128 := dmemReadBytes_length _ _ _
  rw [padKey128_of_len128 _ hlen, xorByteList384_getD _ _ i (by omega), dmemReadBytes_getD _ _ _ i hi]
  let j := i / 32
  let r := i % 32
  have hj : j < 4 := by dsimp only [j]; omega
  have hr : r < 32 := by dsimp only [r]; omega
  have hshift : dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
      dmemUnmaskedByte dm (word_msg_s0 + 8 * j) (word_msg_s1 + 8 * j) r := by
    unfold dmemUnmaskedByte
    rw [show 4 * word_msg_s0 + i = 4 * (word_msg_s0 + 8 * j) + r by dsimp only [j, r]; omega,
        show 4 * word_msg_s1 + i = 4 * (word_msg_s1 + 8 * j) + r by dsimp only [j, r]; omega]
  rw [hshift, dmemUnmaskedByte_of_wdr _ _ _ _ hr, hall j hj, dataIntact384_opad_const hdata,
      getLane32_xor, getLane32_dmemReadWdr dm0 (word_salt + 8 * j) (r / 4) (by omega),
      opad_lane32 (r / 4) (by omega), byte_xor_opad_const _ (r % 4) (by omega), dmemGetByte_word]
  have hw : word_salt + 8 * j + r / 4 = word_salt + i / 4 := by dsimp only [j, r]; omega
  have hm : r % 4 = i % 4 := by dsimp only [r]; omega
  rw [hw, hm]

theorem prk384_keyBlock_ipad (dm dm0 : Dmem) (hdata : DataIntact384 dm0)
    (hprk_zero : ∀ i, 48 ≤ i → i < 64 → dmemUnmaskedByte dm0 word_prk_s0 word_prk_s1 i = 0#8)
    (h0 : dmemReadWdr dm word_msg_s0 ^^^ dmemReadWdr dm word_msg_s1 =
          dmemReadWdr dm0 word_prk_s0 ^^^ dmemReadWdr dm0 word_prk_s1 ^^^ dmemReadWdr dm0 word_ipad_const)
    (h1 : dmemReadWdr dm (word_msg_s0 + 8) ^^^ dmemReadWdr dm (word_msg_s1 + 8) =
          dmemReadWdr dm0 (word_prk_s0 + 8) ^^^ dmemReadWdr dm0 (word_prk_s1 + 8) ^^^ dmemReadWdr dm0 word_ipad_const)
    (h2 : dmemReadWdr dm (word_msg_s0 + 16) ^^^ dmemReadWdr dm (word_msg_s1 + 16) =
          dmemReadWdr dm0 word_ipad_const)
    (h3 : dmemReadWdr dm (word_msg_s0 + 24) ^^^ dmemReadWdr dm (word_msg_s1 + 24) =
          dmemReadWdr dm0 word_ipad_const) :
    ∀ i, i < 128 →
      dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
        (xorByteList (padKey128 (dmemUnmaskedBytes dm0 word_prk_s0 word_prk_s1 48)) 0x36#8).getD i 0#8 := by
  intro i hi
  have hlen : (dmemUnmaskedBytes dm0 word_prk_s0 word_prk_s1 48).length = 48 := dmemUnmaskedBytes_length _ _ _ _
  rw [padKey128_of_len48 _ hlen, xorByteList384_getD _ _ i (by simp [hlen]; omega)]
  rw [dataIntact384_ipad_const hdata] at h0 h1 h2 h3
  have hget_app : ∀ (a b : List Byte) (idx : Nat),
      (a ++ b).getD idx 0#8 = if idx < a.length then a.getD idx 0#8 else b.getD (idx - a.length) 0#8 := by
    intro a b idx; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
  rw [hget_app, hlen]
  by_cases c0 : i < 32
  · have c48 : i < 48 := by omega
    simp only [c48, ite_true]
    rw [dmemUnmaskedBytes_getD _ _ _ _ _ c48, dmemUnmaskedByte_of_wdr dm word_msg_s0 word_msg_s1 i c0, h0,
        dmemUnmaskedByte_of_wdr dm0 word_prk_s0 word_prk_s1 i c0, getLane32_xor,
        ipad_lane32 (i / 4) (by omega), byte_xor_ipad_const _ (i % 4) (by omega)]
  · by_cases c1 : i < 64
    · have hshift : dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
          dmemUnmaskedByte dm (word_msg_s0 + 8) (word_msg_s1 + 8) (i - 32) := by
        unfold dmemUnmaskedByte
        rw [show 4 * word_msg_s0 + i = 4 * (word_msg_s0 + 8) + (i - 32) by omega,
            show 4 * word_msg_s1 + i = 4 * (word_msg_s1 + 8) + (i - 32) by omega]
      have hshiftP : dmemUnmaskedByte dm0 word_prk_s0 word_prk_s1 i =
          dmemUnmaskedByte dm0 (word_prk_s0 + 8) (word_prk_s1 + 8) (i - 32) := by
        unfold dmemUnmaskedByte
        rw [show 4 * word_prk_s0 + i = 4 * (word_prk_s0 + 8) + (i - 32) by omega,
            show 4 * word_prk_s1 + i = 4 * (word_prk_s1 + 8) + (i - 32) by omega]
      rw [hshift, dmemUnmaskedByte_of_wdr _ _ _ _ (by omega), h1, getLane32_xor,
          ipad_lane32 ((i - 32) / 4) (by omega), byte_xor_ipad_const _ ((i - 32) % 4) (by omega),
          ← dmemUnmaskedByte_of_wdr dm0 (word_prk_s0 + 8) (word_prk_s1 + 8) (i - 32) (by omega), ← hshiftP]
      by_cases c48 : i < 48
      · simp only [c48, ite_true, dmemUnmaskedBytes_getD _ _ _ _ _ c48]
      · simp only [c48, ite_false, hprk_zero i (by omega) c1]
        have hrep : (List.replicate 80 0x00#8).getD (i - 48) 0#8 = 0#8 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
              Option.getD_some, List.getElem_replicate]
        rw [hrep]
    · have c48 : ¬(i < 48) := by omega
      simp only [c48, ite_false]
      have hrep : (List.replicate 80 0x00#8).getD (i - 48) 0#8 = 0#8 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
            Option.getD_some, List.getElem_replicate]
      rw [hrep, BitVec.zero_xor]
      by_cases c2 : i < 96
      · have hshift : dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
            dmemUnmaskedByte dm (word_msg_s0 + 16) (word_msg_s1 + 16) (i - 64) := by
          unfold dmemUnmaskedByte
          rw [show 4 * word_msg_s0 + i = 4 * (word_msg_s0 + 16) + (i - 64) by omega,
              show 4 * word_msg_s1 + i = 4 * (word_msg_s1 + 16) + (i - 64) by omega]
        rw [hshift, dmemUnmaskedByte_of_wdr _ _ _ _ (by omega), h2,
            ipad_lane32 ((i - 64) / 4) (by omega), byte_of_ipad_const ((i - 64) % 4) (by omega)]
      · have hshift : dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
            dmemUnmaskedByte dm (word_msg_s0 + 24) (word_msg_s1 + 24) (i - 96) := by
          unfold dmemUnmaskedByte
          rw [show 4 * word_msg_s0 + i = 4 * (word_msg_s0 + 24) + (i - 96) by omega,
              show 4 * word_msg_s1 + i = 4 * (word_msg_s1 + 24) + (i - 96) by omega]
        rw [hshift, dmemUnmaskedByte_of_wdr _ _ _ _ (by omega), h3,
            ipad_lane32 ((i - 96) / 4) (by omega), byte_of_ipad_const ((i - 96) % 4) (by omega)]

theorem prk384_keyBlock_opad (dm dm0 : Dmem) (hdata : DataIntact384 dm0)
    (hprk_zero : ∀ i, 48 ≤ i → i < 64 → dmemUnmaskedByte dm0 word_prk_s0 word_prk_s1 i = 0#8)
    (h0 : dmemReadWdr dm word_msg_s0 ^^^ dmemReadWdr dm word_msg_s1 =
          dmemReadWdr dm0 word_prk_s0 ^^^ dmemReadWdr dm0 word_prk_s1 ^^^ dmemReadWdr dm0 word_opad_const)
    (h1 : dmemReadWdr dm (word_msg_s0 + 8) ^^^ dmemReadWdr dm (word_msg_s1 + 8) =
          dmemReadWdr dm0 (word_prk_s0 + 8) ^^^ dmemReadWdr dm0 (word_prk_s1 + 8) ^^^ dmemReadWdr dm0 word_opad_const)
    (h2 : dmemReadWdr dm (word_msg_s0 + 16) ^^^ dmemReadWdr dm (word_msg_s1 + 16) =
          dmemReadWdr dm0 word_opad_const)
    (h3 : dmemReadWdr dm (word_msg_s0 + 24) ^^^ dmemReadWdr dm (word_msg_s1 + 24) =
          dmemReadWdr dm0 word_opad_const) :
    ∀ i, i < 128 →
      dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
        (xorByteList (padKey128 (dmemUnmaskedBytes dm0 word_prk_s0 word_prk_s1 48)) 0x5c#8).getD i 0#8 := by
  intro i hi
  have hlen : (dmemUnmaskedBytes dm0 word_prk_s0 word_prk_s1 48).length = 48 := dmemUnmaskedBytes_length _ _ _ _
  rw [padKey128_of_len48 _ hlen, xorByteList384_getD _ _ i (by simp [hlen]; omega)]
  rw [dataIntact384_opad_const hdata] at h0 h1 h2 h3
  have hget_app : ∀ (a b : List Byte) (idx : Nat),
      (a ++ b).getD idx 0#8 = if idx < a.length then a.getD idx 0#8 else b.getD (idx - a.length) 0#8 := by
    intro a b idx; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
  rw [hget_app, hlen]
  by_cases c0 : i < 32
  · have c48 : i < 48 := by omega
    simp only [c48, ite_true]
    rw [dmemUnmaskedBytes_getD _ _ _ _ _ c48, dmemUnmaskedByte_of_wdr dm word_msg_s0 word_msg_s1 i c0, h0,
        dmemUnmaskedByte_of_wdr dm0 word_prk_s0 word_prk_s1 i c0, getLane32_xor,
        opad_lane32 (i / 4) (by omega), byte_xor_opad_const _ (i % 4) (by omega)]
  · by_cases c1 : i < 64
    · have hshift : dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
          dmemUnmaskedByte dm (word_msg_s0 + 8) (word_msg_s1 + 8) (i - 32) := by
        unfold dmemUnmaskedByte
        rw [show 4 * word_msg_s0 + i = 4 * (word_msg_s0 + 8) + (i - 32) by omega,
            show 4 * word_msg_s1 + i = 4 * (word_msg_s1 + 8) + (i - 32) by omega]
      have hshiftP : dmemUnmaskedByte dm0 word_prk_s0 word_prk_s1 i =
          dmemUnmaskedByte dm0 (word_prk_s0 + 8) (word_prk_s1 + 8) (i - 32) := by
        unfold dmemUnmaskedByte
        rw [show 4 * word_prk_s0 + i = 4 * (word_prk_s0 + 8) + (i - 32) by omega,
            show 4 * word_prk_s1 + i = 4 * (word_prk_s1 + 8) + (i - 32) by omega]
      rw [hshift, dmemUnmaskedByte_of_wdr _ _ _ _ (by omega), h1, getLane32_xor,
          opad_lane32 ((i - 32) / 4) (by omega), byte_xor_opad_const _ ((i - 32) % 4) (by omega),
          ← dmemUnmaskedByte_of_wdr dm0 (word_prk_s0 + 8) (word_prk_s1 + 8) (i - 32) (by omega), ← hshiftP]
      by_cases c48 : i < 48
      · simp only [c48, ite_true, dmemUnmaskedBytes_getD _ _ _ _ _ c48]
      · simp only [c48, ite_false, hprk_zero i (by omega) c1]
        have hrep : (List.replicate 80 0x00#8).getD (i - 48) 0#8 = 0#8 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
              Option.getD_some, List.getElem_replicate]
        rw [hrep]
    · have c48 : ¬(i < 48) := by omega
      simp only [c48, ite_false]
      have hrep : (List.replicate 80 0x00#8).getD (i - 48) 0#8 = 0#8 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
            Option.getD_some, List.getElem_replicate]
      rw [hrep, BitVec.zero_xor]
      by_cases c2 : i < 96
      · have hshift : dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
            dmemUnmaskedByte dm (word_msg_s0 + 16) (word_msg_s1 + 16) (i - 64) := by
          unfold dmemUnmaskedByte
          rw [show 4 * word_msg_s0 + i = 4 * (word_msg_s0 + 16) + (i - 64) by omega,
              show 4 * word_msg_s1 + i = 4 * (word_msg_s1 + 16) + (i - 64) by omega]
        rw [hshift, dmemUnmaskedByte_of_wdr _ _ _ _ (by omega), h2,
            opad_lane32 ((i - 64) / 4) (by omega), byte_of_opad_const ((i - 64) % 4) (by omega)]
      · have hshift : dmemUnmaskedByte dm word_msg_s0 word_msg_s1 i =
            dmemUnmaskedByte dm (word_msg_s0 + 24) (word_msg_s1 + 24) (i - 96) := by
          unfold dmemUnmaskedByte
          rw [show 4 * word_msg_s0 + i = 4 * (word_msg_s0 + 24) + (i - 96) by omega,
              show 4 * word_msg_s1 + i = 4 * (word_msg_s1 + 24) + (i - 96) by omega]
        rw [hshift, dmemUnmaskedByte_of_wdr _ _ _ _ (by omega), h3,
            opad_lane32 ((i - 96) / 4) (by omega), byte_of_opad_const ((i - 96) % 4) (by omega)]

theorem sha384_outer_eq_hmac (key msg : List Byte) (hk : key.length = 128 ∨ key.length = 48) :
    let k0 := padKey128 key
    let innerPad := sha384Pad (xorByteList k0 0x36#8 ++ msg)
    let innerSt := sha384Blocks initSha384State innerPad (innerPad.length / 128)
    let outerPad := sha384Pad (xorByteList k0 0x5c#8 ++ sha384StateToBeBytes innerSt)
    sha384StateToBeBytes (sha384Blocks initSha384State outerPad 2) = hmacSha384 key msg := by
  unfold hmacSha384 sha384
  dsimp only
  have hpk : (padKey128 key).length = 128 := by
    rcases hk with h128 | h48
    · rw [padKey128_of_len128 _ h128, h128]
    · rw [padKey128_of_len48 _ h48]; simp [h48]
  have hopad : (xorByteList (padKey128 key) 0x5c#8).length = 128 := by
    rw [xorByteList384_length, hpk]
  have hst : (sha384StateToBeBytes
      (sha384Blocks initSha384State (sha384Pad (xorByteList (padKey128 key) 0x36#8 ++ msg))
        ((sha384Pad (xorByteList (padKey128 key) 0x36#8 ++ msg)).length / 128))).length = 48 := by
    unfold sha384StateToBeBytes; simp [word64ToBeBytes]
  have hlen := sha384Pad_key128_len (xorByteList (padKey128 key) 0x5c#8)
    (sha384StateToBeBytes (sha384Blocks initSha384State (sha384Pad (xorByteList (padKey128 key) 0x36#8 ++ msg))
      ((sha384Pad (xorByteList (padKey128 key) 0x36#8 ++ msg)).length / 128))) hopad (by omega)
  rw [hst] at hlen
  simp only [show (48 : Nat) < 112 by decide, ite_true] at hlen
  rw [hlen]

-- ============================================================================
-- 1. `hkdf_extract_sha384_masked` (pc 4..31)
-- ============================================================================

private theorem extract384_remask_step (o : Oracles) (s : State) (k idx : Nat) (rest : List LoopFrame)
    (hk : 1 ≤ k) (hidx : idx < 4)
    (hpc : s.pc = 14) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 14, endPc := 15, itersLeft := k } :: rest)
    (hw22 : s.wregs 22 = 0#256)
    (hx8 : s.gprs 8 = BitVec.ofNat 32 (4 * (word_ikm_s0 + 8 * idx)))
    (hx9 : s.gprs 9 = BitVec.ofNat 32 (4 * (word_ikm_s1 + 8 * idx)))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * idx)))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + 8 * idx))) :
    let s' := runN hkdf384Prog o 18 s
    s'.pc = (if k > 1 then 14 else 16) ∧
    s'.loopStack = (if k > 1 then { startPc := 14, endPc := 15, itersLeft := k - 1 } :: rest else rest) ∧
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
      let s1 := runN hkdf384Prog o 1 s
      s1.pc = pc_remask_shared_wdr_384 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 15 :: s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.wregs = s.wregs ∧ s1.gprs = s.gprs := by
    dsimp only
    rw [runN_succ, step_jal_call hh hf (by rw [hpc]; exact hkdf384Prog_14) (by rw [hpc]; decide)
          (by rw [hls, hpc]; simp [LoopEndNe])]
    rw [runN_zero]; dsimp only [advanceMai]; rw [hpc]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at h1
  rcases (⟨runN hkdf384Prog o 1 s, rfl⟩ : ∃ x, runN hkdf384Prog o 1 s = x) with ⟨s1, hs1⟩
  rw [hs1] at h1 ⊢
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hw1, hg1⟩
  have h2 := remask_shared_wdr_384_spec o s1 (word_ikm_s0 + 8 * idx) (word_ikm_s1 + 8 * idx)
    (word_hmac_msg_s0 + 8 * idx) (word_hmac_msg_s1 + 8 * idx) 15 s.callStack
    (by unfold word_ikm_s0; omega) (by unfold word_ikm_s1; omega)
    (by unfold word_hmac_msg_s0; omega) (by unfold word_hmac_msg_s1; omega)
    (Or.inr (by unfold word_ikm_s1 word_hmac_msg_s0; omega))
    (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega))
    hpc1 hh1 hf1 hcs1 (by decide) (by rw [hls1, hls]; dsimp only [LoopEndOutside]; exact Or.inl (by omega))
    (by rw [hg1, hx8]) (by rw [hg1, hx9]) (by rw [hg1, hx10]) (by rw [hg1, hx11])
  dsimp only at h2
  rcases (⟨runN hkdf384Prog o 16 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 16 s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at h2 ⊢
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hw22_2, hxor2, hdm2, hx8_2, hx9_2, hx10_2, hx11_2, _hg2⟩
  have hls2' : s2.loopStack = { startPc := 14, endPc := 15, itersLeft := k } :: rest := hls2.trans (hls1.trans hls)
  by_cases hgt : k > 1
  · rw [runN_succ, step_nop_loopEnd_gt1 hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_15) hls2' hpc2 hgt]
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [hgt], by simp [hgt], rfl, rfl, hcs2, by rw [hw22_2, hw1, hw22], ?_,
            fun w hw0 hw1 => by rw [hdm2 w hw0 hw1, hdm1],
            by rw [hx8_2, show word_ikm_s0 + 8 * idx + 8 = word_ikm_s0 + 8 * (idx + 1) by omega],
            by rw [hx9_2, show word_ikm_s1 + 8 * idx + 8 = word_ikm_s1 + 8 * (idx + 1) by omega],
            by rw [hx10_2, show word_hmac_msg_s0 + 8 * idx + 8 = word_hmac_msg_s0 + 8 * (idx + 1) by omega],
            by rw [hx11_2, show word_hmac_msg_s1 + 8 * idx + 8 = word_hmac_msg_s1 + 8 * (idx + 1) by omega]⟩
    rw [hxor2, hdm1, hw1, hw22, BitVec.xor_zero]
  · have heq : k = 1 := by omega
    rw [runN_succ, step_nop_loopEnd_eq1 hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_15) hls2' hpc2 heq]
    rw [runN_zero]; dsimp only [advanceMai]; rw [hpc2]
    refine ⟨by simp [hgt], by simp [hgt], rfl, rfl, hcs2, by rw [hw22_2, hw1, hw22], ?_,
            fun w hw0 hw1 => by rw [hdm2 w hw0 hw1, hdm1],
            by rw [hx8_2, show word_ikm_s0 + 8 * idx + 8 = word_ikm_s0 + 8 * (idx + 1) by omega],
            by rw [hx9_2, show word_ikm_s1 + 8 * idx + 8 = word_ikm_s1 + 8 * (idx + 1) by omega],
            by rw [hx10_2, show word_hmac_msg_s0 + 8 * idx + 8 = word_hmac_msg_s0 + 8 * (idx + 1) by omega],
            by rw [hx11_2, show word_hmac_msg_s1 + 8 * idx + 8 = word_hmac_msg_s1 + 8 * (idx + 1) by omega]⟩
    rw [hxor2, hdm1, hw1, hw22, BitVec.xor_zero]

theorem hkdf_extract_sha384_masked_spec (o : Oracles) (s : State)
    (ikmLen retPc : Nat) (cs : List Nat)
    (hikm : ikmLen ≤ 128)
    (hdata : DataIntact384 s.dmem)
    (hpc : s.pc = pc_hkdf_extract_sha384_masked)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 4 850)
    (hikm_len : s.dmem word_ikm_len = BitVec.ofNat 32 ikmLen) :
    ∃ n : Nat,
      let s' := runN hkdf384Prog o n s
      let salt := dmemReadBytes s.dmem (4 * word_salt) 128
      let ikm := dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen
      s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
      DataIntact384 s'.dmem ∧
      dmemUnmaskedBytes s'.dmem word_prk_s0 word_prk_s1 48 = hkdfExtract384 salt ikm ∧
      (∀ i, 48 ≤ i → i < 64 → dmemUnmaskedByte s'.dmem word_prk_s0 word_prk_s1 i = 0#8) ∧
      (∀ w, (w < word_prk_s0 ∨ word_prk_s1 + 16 ≤ w) →
            (w < word_msg_s0 ∨ 752 ≤ w) →
            (w < word_hmac_msg_s0 ∨ word_hmac_msg_s1 + 32 ≤ w) →
            s'.dmem w = s.dmem w) := by
  change s.pc = 4 at hpc
  -- 4..13 (10 insns)
  have hp0 :
      let s0 := runN hkdf384Prog o 10 s
      s0.pc = 14 ∧ s0.halted = false ∧ s0.faulted = false ∧
      s0.callStack = retPc :: cs ∧
      s0.loopStack = { startPc := 14, endPc := 15, itersLeft := 4 } :: s.loopStack ∧
      s0.dmem = s.dmem ∧ s0.wregs 22 = 0#256 ∧
      s0.gprs 8 = BitVec.ofNat 32 (4 * (word_ikm_s0 + 8 * 0)) ∧
      s0.gprs 9 = BitVec.ofNat 32 (4 * (word_ikm_s1 + 8 * 0)) ∧
      s0.gprs 10 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * 0)) ∧
      s0.gprs 11 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + 8 * 0)) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdf384Prog_4)
          (by decide) (by decide) (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_5)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_6)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_7)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_8)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_9)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_10)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_11)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnXor (hp := hkdf384Prog_12)]
    rotate_left; rfl; rfl; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; simp only [Nat.reduceAdd, BitVec.shiftLeft_zero]
    rw [runN_succ, step_loopi (hp := hkdf384Prog_13)]
    rotate_left; rfl; rfl; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)); decide
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, hcs, rfl, rfl, by simp [setW],
           by simp [setX]; decide, by simp [setX]; decide, by simp [setX]; decide, by simp [setX]; decide⟩
  dsimp only at hp0
  rcases (⟨runN hkdf384Prog o 10 s, rfl⟩ : ∃ x, runN hkdf384Prog o 10 s = x) with ⟨s0, hs0⟩
  rw [hs0] at hp0
  rcases hp0 with ⟨hpc0, hh0, hf0, hcs0, hls0, hdm0, hw22_0, hx8_0, hx9_0, hx10_0, hx11_0⟩
  -- 4 iterations of remask loop (72 insns)
  have hr1 := extract384_remask_step o s0 4 0 s.loopStack (by omega) (by omega) hpc0 hh0 hf0 hls0 hw22_0 hx8_0 hx9_0 hx10_0 hx11_0
  dsimp only at hr1
  rcases (⟨runN hkdf384Prog o 18 s0, rfl⟩ : ∃ x, runN hkdf384Prog o 18 s0 = x) with ⟨sR1, hsR1⟩
  rw [hsR1] at hr1
  rcases hr1 with ⟨hpcR1, hlsR1, hhR1, hfR1, hcsR1, hw22_R1, hxorR1, hdmR1, hx8_R1, hx9_R1, hx10_R1, hx11_R1⟩
  have hr2 := extract384_remask_step o sR1 3 1 s.loopStack (by omega) (by omega) (by simpa using hpcR1) hhR1 hfR1 (by simpa using hlsR1) hw22_R1 hx8_R1 hx9_R1 hx10_R1 hx11_R1
  dsimp only at hr2
  rcases (⟨runN hkdf384Prog o 18 sR1, rfl⟩ : ∃ x, runN hkdf384Prog o 18 sR1 = x) with ⟨sR2, hsR2⟩
  rw [hsR2] at hr2
  rcases hr2 with ⟨hpcR2, hlsR2, hhR2, hfR2, hcsR2, hw22_R2, hxorR2, hdmR2, hx8_R2, hx9_R2, hx10_R2, hx11_R2⟩
  have hr3 := extract384_remask_step o sR2 2 2 s.loopStack (by omega) (by omega) (by simpa using hpcR2) hhR2 hfR2 (by simpa using hlsR2) hw22_R2 hx8_R2 hx9_R2 hx10_R2 hx11_R2
  dsimp only at hr3
  rcases (⟨runN hkdf384Prog o 18 sR2, rfl⟩ : ∃ x, runN hkdf384Prog o 18 sR2 = x) with ⟨sR3, hsR3⟩
  rw [hsR3] at hr3
  rcases hr3 with ⟨hpcR3, hlsR3, hhR3, hfR3, hcsR3, hw22_R3, hxorR3, hdmR3, hx8_R3, hx9_R3, hx10_R3, hx11_R3⟩
  have hr4 := extract384_remask_step o sR3 1 3 s.loopStack (by omega) (by omega) (by simpa using hpcR3) hhR3 hfR3 (by simpa using hlsR3) hw22_R3 hx8_R3 hx9_R3 hx10_R3 hx11_R3
  dsimp only at hr4
  rcases (⟨runN hkdf384Prog o 18 sR3, rfl⟩ : ∃ x, runN hkdf384Prog o 18 sR3 = x) with ⟨sR4, hsR4⟩
  rw [hsR4] at hr4
  rcases hr4 with ⟨hpcR4, hlsR4, hhR4, hfR4, hcsR4, _hw22_R4, hxorR4, hdmR4, _hx8_R4, _hx9_R4, _hx10_R4, _hx11_R4⟩
  have hpcR4' : sR4.pc = 16 := by simpa using hpcR4
  have hlsR4' : sR4.loopStack = s.loopStack := by simpa using hlsR4
  have hdmR4_out : ∀ w, (w < word_hmac_msg_s0 ∨ word_hmac_msg_s0 + 32 ≤ w) →
      (w < word_hmac_msg_s1 ∨ word_hmac_msg_s1 + 32 ≤ w) → sR4.dmem w = s.dmem w := fun w hw0 hw1 => by
    rw [hdmR4 w (by omega) (by omega), hdmR3 w (by omega) (by omega),
        hdmR2 w (by omega) (by omega), hdmR1 w (by omega) (by omega), hdm0]
  -- Unmasked hmac_msg[0..ikmLen-1] = ikm!
  have hikm_eq : dmemUnmaskedBytes sR4.dmem word_hmac_msg_s0 word_hmac_msg_s1 ikmLen =
      dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen := by
    unfold dmemUnmaskedBytes
    apply List.map_congr_left
    intro i hi; rw [List.mem_range] at hi
    let j := i / 32
    let r := i % 32
    have hj : j < 4 := by dsimp only [j]; omega
    have hr : r < 32 := by dsimp only [r]; omega
    have hshiftH : dmemUnmaskedByte sR4.dmem word_hmac_msg_s0 word_hmac_msg_s1 i =
        dmemUnmaskedByte sR4.dmem (word_hmac_msg_s0 + 8 * j) (word_hmac_msg_s1 + 8 * j) r := by
      unfold dmemUnmaskedByte
      rw [show 4 * word_hmac_msg_s0 + i = 4 * (word_hmac_msg_s0 + 8 * j) + r by dsimp only [j, r]; omega,
          show 4 * word_hmac_msg_s1 + i = 4 * (word_hmac_msg_s1 + 8 * j) + r by dsimp only [j, r]; omega]
    have hshiftI : dmemUnmaskedByte s.dmem word_ikm_s0 word_ikm_s1 i =
        dmemUnmaskedByte s.dmem (word_ikm_s0 + 8 * j) (word_ikm_s1 + 8 * j) r := by
      unfold dmemUnmaskedByte
      rw [show 4 * word_ikm_s0 + i = 4 * (word_ikm_s0 + 8 * j) + r by dsimp only [j, r]; omega,
          show 4 * word_ikm_s1 + i = 4 * (word_ikm_s1 + 8 * j) + r by dsimp only [j, r]; omega]
    rw [hshiftH, hshiftI, dmemUnmaskedByte_of_wdr _ _ _ _ hr, dmemUnmaskedByte_of_wdr _ _ _ _ hr]
    have hwdr : dmemReadWdr sR4.dmem (word_hmac_msg_s0 + 8 * j) ^^^ dmemReadWdr sR4.dmem (word_hmac_msg_s1 + 8 * j) =
        dmemReadWdr s.dmem (word_ikm_s0 + 8 * j) ^^^ dmemReadWdr s.dmem (word_ikm_s1 + 8 * j) := by
      match hjm : j with
      | 0 =>
        have p0 : dmemReadWdr sR4.dmem (word_hmac_msg_s0 + 8 * 0) = dmemReadWdr sR1.dmem (word_hmac_msg_s0 + 8 * 0) :=
          dmemReadWdr_congr _ (fun k hk => by
            rw [hdmR4 _ (Or.inl (by unfold word_hmac_msg_s0; omega)) (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)),
                hdmR3 _ (Or.inl (by unfold word_hmac_msg_s0; omega)) (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)),
                hdmR2 _ (Or.inl (by unfold word_hmac_msg_s0; omega)) (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega))])
        have p1 : dmemReadWdr sR4.dmem (word_hmac_msg_s1 + 8 * 0) = dmemReadWdr sR1.dmem (word_hmac_msg_s1 + 8 * 0) :=
          dmemReadWdr_congr _ (fun k hk => by
            rw [hdmR4 _ (Or.inr (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)) (Or.inl (by unfold word_hmac_msg_s1; omega)),
                hdmR3 _ (Or.inr (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)) (Or.inl (by unfold word_hmac_msg_s1; omega)),
                hdmR2 _ (Or.inr (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)) (Or.inl (by unfold word_hmac_msg_s1; omega))])
        rw [p0, p1, hxorR1, hdm0]
      | 1 =>
        have p0 : dmemReadWdr sR4.dmem (word_hmac_msg_s0 + 8 * 1) = dmemReadWdr sR2.dmem (word_hmac_msg_s0 + 8 * 1) :=
          dmemReadWdr_congr _ (fun k hk => by
            rw [hdmR4 _ (Or.inl (by unfold word_hmac_msg_s0; omega)) (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)),
                hdmR3 _ (Or.inl (by unfold word_hmac_msg_s0; omega)) (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega))])
        have p1 : dmemReadWdr sR4.dmem (word_hmac_msg_s1 + 8 * 1) = dmemReadWdr sR2.dmem (word_hmac_msg_s1 + 8 * 1) :=
          dmemReadWdr_congr _ (fun k hk => by
            rw [hdmR4 _ (Or.inr (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)) (Or.inl (by unfold word_hmac_msg_s1; omega)),
                hdmR3 _ (Or.inr (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)) (Or.inl (by unfold word_hmac_msg_s1; omega))])
        have q0 : dmemReadWdr sR1.dmem (word_ikm_s0 + 8 * 1) = dmemReadWdr s.dmem (word_ikm_s0 + 8 * 1) :=
          dmemReadWdr_congr _ (fun k hk => by rw [hdmR1 _ (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s1; omega)), hdm0])
        have q1 : dmemReadWdr sR1.dmem (word_ikm_s1 + 8 * 1) = dmemReadWdr s.dmem (word_ikm_s1 + 8 * 1) :=
          dmemReadWdr_congr _ (fun k hk => by rw [hdmR1 _ (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s1; omega)), hdm0])
        rw [p0, p1, hxorR2, q0, q1]
      | 2 =>
        have p0 : dmemReadWdr sR4.dmem (word_hmac_msg_s0 + 8 * 2) = dmemReadWdr sR3.dmem (word_hmac_msg_s0 + 8 * 2) :=
          dmemReadWdr_congr _ (fun k hk => by
            rw [hdmR4 _ (Or.inl (by unfold word_hmac_msg_s0; omega)) (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega))])
        have p1 : dmemReadWdr sR4.dmem (word_hmac_msg_s1 + 8 * 2) = dmemReadWdr sR3.dmem (word_hmac_msg_s1 + 8 * 2) :=
          dmemReadWdr_congr _ (fun k hk => by
            rw [hdmR4 _ (Or.inr (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)) (Or.inl (by unfold word_hmac_msg_s1; omega))])
        have q0 : dmemReadWdr sR2.dmem (word_ikm_s0 + 8 * 2) = dmemReadWdr s.dmem (word_ikm_s0 + 8 * 2) :=
          dmemReadWdr_congr _ (fun k hk => by
            rw [hdmR2 _ (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s1; omega)),
                hdmR1 _ (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s1; omega)), hdm0])
        have q1 : dmemReadWdr sR2.dmem (word_ikm_s1 + 8 * 2) = dmemReadWdr s.dmem (word_ikm_s1 + 8 * 2) :=
          dmemReadWdr_congr _ (fun k hk => by
            rw [hdmR2 _ (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s1; omega)),
                hdmR1 _ (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s1; omega)), hdm0])
        rw [p0, p1, hxorR3, q0, q1]
      | 3 =>
        have q0 : dmemReadWdr sR3.dmem (word_ikm_s0 + 8 * 3) = dmemReadWdr s.dmem (word_ikm_s0 + 8 * 3) :=
          dmemReadWdr_congr _ (fun k hk => by
            rw [hdmR3 _ (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s1; omega)),
                hdmR2 _ (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s1; omega)),
                hdmR1 _ (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s0 word_hmac_msg_s1; omega)), hdm0])
        have q1 : dmemReadWdr sR3.dmem (word_ikm_s1 + 8 * 3) = dmemReadWdr s.dmem (word_ikm_s1 + 8 * 3) :=
          dmemReadWdr_congr _ (fun k hk => by
            rw [hdmR3 _ (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s1; omega)),
                hdmR2 _ (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s1; omega)),
                hdmR1 _ (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ikm_s1 word_hmac_msg_s1; omega)), hdm0])
        rw [hxorR4, q0, q1]
      | _ + 4 => omega
    rw [hwdr]
  -- 16..18 (3 insns): prepare_salt_key_block_384(ipad_const)
  have hlsR4_o : LoopEndOutside sR4.loopStack 4 850 := hlsR4' ▸ hls
  have h16 :
      let s1 := runN hkdf384Prog o 3 sR4
      s1.pc = pc_prepare_salt_key_block_384 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 19 :: retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = sR4.dmem ∧
      s1.gprs 12 = BitVec.ofNat 32 (4 * word_ipad_const) := by
    dsimp only
    rw [runN_succ, step_lui hhR4 hfR4 (by rw [hpcR4']; exact hkdf384Prog_16)
          (by decide) (by decide) (loopEndNe_of_outside hlsR4_o (by rw [hpcR4']; decide) (by rw [hpcR4']; decide))]
    dsimp only [advanceMai]; rw [hpcR4']; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_17)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsR4_o (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_18)]
    · rw [runN_zero]; dsimp only [advanceMai]
      exact ⟨rfl, rfl, rfl, by rw [hcsR4, hcsR3, hcsR2, hcsR1, hcs0], hlsR4', rfl, by simp [setX]; decide⟩
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hlsR4_o (by decide) (by decide)
  dsimp only at h16
  rcases (⟨runN hkdf384Prog o 3 sR4, rfl⟩ : ∃ x, runN hkdf384Prog o 3 sR4 = x) with ⟨s16, hs16⟩
  rw [hs16] at h16
  rcases h16 with ⟨hpc16, hh16, hf16, hcs16, hls16, hdm16, hx12_16⟩
  -- Call prepare_salt_key_block_384(ipad) (72 insns)
  have hSI := prepare_salt_key_block_384_spec o s16 word_ipad_const 19 (retPc :: cs) (by decide)
    hpc16 hh16 hf16 hcs16 (by decide) (by rw [hls16]; exact loopEndOutside_mono hls (by decide) (by decide)) hx12_16
  dsimp only at hSI
  rcases (⟨runN hkdf384Prog o 72 s16, rfl⟩ : ∃ x, runN hkdf384Prog o 72 s16 = x) with ⟨sSI, hsSI⟩
  rw [hsSI] at hSI
  rcases hSI with ⟨hpcSI, hhSI, hfSI, hcsSI, hlsSI, hxorSI, hdmSI, _hgSI⟩
  -- 19..22 (4 insns): load ikm_len into x14, call hmac_sha384_inner
  have hlsSI' : LoopEndOutside sSI.loopStack 4 850 := by rw [hlsSI, hls16]; exact hls
  have h19 :
      let s1 := runN hkdf384Prog o 4 sSI
      s1.pc = pc_hmac_sha384_inner ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 23 :: retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = sSI.dmem ∧
      s1.gprs 14 = BitVec.ofNat 32 ikmLen := by
    dsimp only
    rw [runN_succ, step_lui hhSI hfSI (by rw [hpcSI]; exact hkdf384Prog_19)
          (by decide) (by decide) (loopEndNe_of_outside hlsSI' (by rw [hpcSI]; decide) (by rw [hpcSI]; decide))]
    dsimp only [advanceMai]; rw [hpcSI]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_20)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsSI' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdf384Prog_21)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsSI' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_22)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have ha_il : addrOffset 0xbc0#32 0 / 4 = word_ikm_len := by decide
      have hdm_il : sSI.dmem word_ikm_len = BitVec.ofNat 32 ikmLen := by
        rw [hdmSI word_ikm_len (Or.inr (by decide)) (Or.inr (by decide)), hdm16,
            hdmR4_out word_ikm_len (Or.inl (by decide)) (Or.inl (by decide)), hikm_len]
      refine ⟨rfl, rfl, rfl, by rw [hcsSI], by rw [hlsSI, hls16], rfl, ?_⟩
      simp [setX, ha_il, hdm_il]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hlsSI' (by decide) (by decide)
  dsimp only at h19
  rcases (⟨runN hkdf384Prog o 4 sSI, rfl⟩ : ∃ x, runN hkdf384Prog o 4 sSI = x) with ⟨s19, hs19⟩
  rw [hs19] at h19
  rcases h19 with ⟨hpc19, hh19, hf19, hcs19, hls19, hdm19, hx14_19⟩
  -- Call hmac_sha384_inner
  let salt := dmemReadBytes s.dmem (4 * word_salt) 128
  let ipadKB := xorByteList (padKey128 salt) 0x36#8
  have hsalt_len : salt.length = 128 := dmemReadBytes_length _ _ _
  have hipadKB_len : ipadKB.length = 128 := by simp [ipadKB, xorByteList384_length, padKey128_of_len128 _ hsalt_len, hsalt_len]
  have hdata19 : DataIntact384 s19.dmem := fun i hi => by
    rw [hdm19, hdmSI i (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)),
        hdm16, hdmR4_out i (Or.inl (by unfold word_hmac_msg_s0; omega)) (Or.inl (by unfold word_hmac_msg_s1; omega))]
    exact hdata i hi
  have hkbI : ∀ i, i < 128 → dmemUnmaskedByte s19.dmem word_msg_s0 word_msg_s1 i = ipadKB.getD i 0#8 :=
    salt384_keyBlock_ipad s19.dmem s.dmem hdata (fun j hj => by
      rw [hdm19, hxorSI j hj, hdm16]
      have hs_eq : dmemReadWdr sR4.dmem (word_salt + 8 * j) = dmemReadWdr s.dmem (word_salt + 8 * j) :=
        dmemReadWdr_congr _ (fun k hk => hdmR4_out _ (Or.inl (by unfold word_salt word_hmac_msg_s0; omega)) (Or.inl (by unfold word_salt word_hmac_msg_s1; omega)))
      have hp_eq : dmemReadWdr sR4.dmem word_ipad_const = dmemReadWdr s.dmem word_ipad_const :=
        dmemReadWdr_congr _ (fun k hk => hdmR4_out _ (Or.inl (by unfold word_ipad_const word_hmac_msg_s0; omega)) (Or.inl (by unfold word_ipad_const word_hmac_msg_s1; omega)))
      rw [hs_eq, hp_eq])
  have hIn := hmac_sha384_inner_spec o s19 ipadKB ikmLen 23 (retPc :: cs) hipadKB_len (by omega)
    hdata19 hpc19 hh19 hf19 hcs19 (by decide)
    (by rw [hls19]; exact loopEndOutside_mono hls (by decide) (by decide)) hx14_19 hkbI
  rcases hIn with ⟨nIn, hIn⟩
  dsimp only at hIn
  rcases (⟨runN hkdf384Prog o nIn s19, rfl⟩ : ∃ x, runN hkdf384Prog o nIn s19 = x) with ⟨sIn, hsIn⟩
  rw [hsIn] at hIn
  rcases hIn with ⟨hpcIn, hhIn, hfIn, hcsIn, hlsIn, hdataIn, hefghIn, habcdIn, hdmIn, _hgIn⟩
  have hmsg19_eq : dmemUnmaskedBytes s19.dmem word_hmac_msg_s0 word_hmac_msg_s1 ikmLen =
      dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen := by
    rw [← hikm_eq]; unfold dmemUnmaskedBytes; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word, hdm19,
        hdmSI _ (Or.inr (by unfold word_msg_s0 word_hmac_msg_s0; omega)) (Or.inr (by unfold word_msg_s1 word_hmac_msg_s0; omega)),
        hdmSI _ (Or.inr (by unfold word_msg_s0 word_hmac_msg_s1; omega)) (Or.inr (by unfold word_msg_s1 word_hmac_msg_s1; omega)), hdm16]
  rw [hmsg19_eq] at hefghIn habcdIn
  -- 23..25 (3 insns): prepare_salt_key_block_384(opad_const)
  have hlsIn' : LoopEndOutside sIn.loopStack 4 850 := by rw [hlsIn, hls19]; exact hls
  have h23 :
      let s1 := runN hkdf384Prog o 3 sIn
      s1.pc = pc_prepare_salt_key_block_384 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 26 :: retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = sIn.dmem ∧
      s1.gprs 12 = BitVec.ofNat 32 (4 * word_opad_const) := by
    dsimp only
    rw [runN_succ, step_lui hhIn hfIn (by rw [hpcIn]; exact hkdf384Prog_23)
          (by decide) (by decide) (loopEndNe_of_outside hlsIn' (by rw [hpcIn]; decide) (by rw [hpcIn]; decide))]
    dsimp only [advanceMai]; rw [hpcIn]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_24)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsIn' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_25)]
    · rw [runN_zero]; dsimp only [advanceMai]
      exact ⟨rfl, rfl, rfl, by rw [hcsIn], by rw [hlsIn, hls19], rfl, by simp [setX]; decide⟩
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hlsIn' (by decide) (by decide)
  dsimp only at h23
  rcases (⟨runN hkdf384Prog o 3 sIn, rfl⟩ : ∃ x, runN hkdf384Prog o 3 sIn = x) with ⟨s23, hs23⟩
  rw [hs23] at h23
  rcases h23 with ⟨hpc23, hh23, hf23, hcs23, hls23, hdm23, hx12_23⟩
  -- Call prepare_salt_key_block_384(opad) (72 insns)
  have hSO := prepare_salt_key_block_384_spec o s23 word_opad_const 26 (retPc :: cs) (by decide)
    hpc23 hh23 hf23 hcs23 (by decide) (by rw [hls23]; exact loopEndOutside_mono hls (by decide) (by decide)) hx12_23
  dsimp only at hSO
  rcases (⟨runN hkdf384Prog o 72 s23, rfl⟩ : ∃ x, runN hkdf384Prog o 72 s23 = x) with ⟨sSO, hsSO⟩
  rw [hsSO] at hSO
  rcases hSO with ⟨hpcSO, hhSO, hfSO, hcsSO, hlsSO, hxorSO, hdmSO, _hgSO⟩
  -- 26 (1 insn): jal x1, hmac_sha384_outer
  have h26 :
      let s1 := runN hkdf384Prog o 1 sSO
      s1.pc = pc_hmac_sha384_outer ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 27 :: retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = sSO.dmem := by
    dsimp only
    rw [runN_succ, step_jal_call hhSO hfSO (by rw [hpcSO]; exact hkdf384Prog_26) (by rw [hpcSO]; decide)
          (loopEndNe_of_outside (by rw [hlsSO, hls23]; exact hls) (by rw [hpcSO]; decide) (by rw [hpcSO]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]; rw [hpcSO, hcsSO]
    exact ⟨rfl, rfl, rfl, rfl, by rw [hlsSO, hls23], rfl⟩
  dsimp only at h26
  rcases (⟨runN hkdf384Prog o 1 sSO, rfl⟩ : ∃ x, runN hkdf384Prog o 1 sSO = x) with ⟨s26, hs26⟩
  rw [hs26] at h26
  rcases h26 with ⟨hpc26, hh26, hf26, hcs26, hls26, hdm26⟩
  -- Call hmac_sha384_outer
  let opadKB := xorByteList (padKey128 salt) 0x5c#8
  have hopadKB_len : opadKB.length = 128 := by simp [opadKB, xorByteList384_length, padKey128_of_len128 _ hsalt_len, hsalt_len]
  have hdata26 : DataIntact384 s26.dmem := fun i hi => by
    rw [hdm26, hdmSO i (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm23]
    exact hdataIn i hi
  have hkbO : ∀ i, i < 128 → dmemUnmaskedByte s26.dmem word_msg_s0 word_msg_s1 i = opadKB.getD i 0#8 :=
    salt384_keyBlock_opad s26.dmem s.dmem hdata (fun j hj => by
      rw [hdm26, hxorSO j hj, hdm23]
      have hs_eq : dmemReadWdr sIn.dmem (word_salt + 8 * j) = dmemReadWdr s.dmem (word_salt + 8 * j) :=
        dmemReadWdr_congr _ (fun k hk => by
          rw [hdmIn _ (Or.inl (by unfold word_salt; omega)), hdm19,
              hdmSI _ (Or.inl (by unfold word_salt word_msg_s0; omega)) (Or.inl (by unfold word_salt word_msg_s1; omega)),
              hdm16, hdmR4_out _ (Or.inl (by unfold word_salt word_hmac_msg_s0; omega)) (Or.inl (by unfold word_salt word_hmac_msg_s1; omega))])
      have hp_eq : dmemReadWdr sIn.dmem word_opad_const = dmemReadWdr s.dmem word_opad_const :=
        dmemReadWdr_congr _ (fun k hk => by
          rw [hdmIn _ (Or.inl (by unfold word_opad_const; omega)), hdm19,
              hdmSI _ (Or.inl (by unfold word_opad_const word_msg_s0; omega)) (Or.inl (by unfold word_opad_const word_msg_s1; omega)),
              hdm16, hdmR4_out _ (Or.inl (by unfold word_opad_const word_hmac_msg_s0; omega)) (Or.inl (by unfold word_opad_const word_hmac_msg_s1; omega))])
      rw [hs_eq, hp_eq])
  let innerSt := sha384Blocks initSha384State
    (sha384Pad (ipadKB ++ dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen))
    ((sha384Pad (ipadKB ++ dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen)).length / 128)
  have hefgh26 : dmemReadWdr s26.dmem word_state_s0 ^^^ dmemReadWdr s26.dmem word_state_s1 = packSha384Efgh innerSt := by
    have p0 : dmemReadWdr s26.dmem word_state_s0 = dmemReadWdr sIn.dmem word_state_s0 :=
      dmemReadWdr_congr _ (fun k hk => by rw [hdm26, hdmSO _ (Or.inr (by unfold word_state_s0 word_msg_s0; omega)) (Or.inr (by unfold word_state_s0 word_msg_s1; omega)), hdm23])
    have p1 : dmemReadWdr s26.dmem word_state_s1 = dmemReadWdr sIn.dmem word_state_s1 :=
      dmemReadWdr_congr _ (fun k hk => by rw [hdm26, hdmSO _ (Or.inr (by unfold word_state_s1 word_msg_s0; omega)) (Or.inr (by unfold word_state_s1 word_msg_s1; omega)), hdm23])
    rw [p0, p1]; exact hefghIn
  have habcd26 : dmemReadWdr s26.dmem (word_state_s0 + 8) ^^^ dmemReadWdr s26.dmem (word_state_s1 + 8) = packSha384Abcd innerSt := by
    have p0 : dmemReadWdr s26.dmem (word_state_s0 + 8) = dmemReadWdr sIn.dmem (word_state_s0 + 8) :=
      dmemReadWdr_congr _ (fun k hk => by rw [hdm26, hdmSO _ (Or.inr (by unfold word_state_s0 word_msg_s0; omega)) (Or.inr (by unfold word_state_s0 word_msg_s1; omega)), hdm23])
    have p1 : dmemReadWdr s26.dmem (word_state_s1 + 8) = dmemReadWdr sIn.dmem (word_state_s1 + 8) :=
      dmemReadWdr_congr _ (fun k hk => by rw [hdm26, hdmSO _ (Or.inr (by unfold word_state_s1 word_msg_s0; omega)) (Or.inr (by unfold word_state_s1 word_msg_s1; omega)), hdm23])
    rw [p0, p1]; exact habcdIn
  have hOut := hmac_sha384_outer_spec o s26 opadKB innerSt 27 (retPc :: cs) hopadKB_len hdata26
    hpc26 hh26 hf26 hcs26 (by decide) (by rw [hls26]; exact loopEndOutside_mono hls (by decide) (by decide))
    hkbO hefgh26 habcd26
  rcases hOut with ⟨nOut, hOut⟩
  dsimp only at hOut
  rcases (⟨runN hkdf384Prog o nOut s26, rfl⟩ : ∃ x, runN hkdf384Prog o nOut s26 = x) with ⟨sOut, hsOut⟩
  rw [hsOut] at hOut
  rcases hOut with ⟨hpcOut, hhOut, hfOut, hcsOut, hlsOut, hdataOut, hefghOut, habcdOut, hdmOut, _hgOut⟩
  -- 27..31 (5 insns): set x12 = prk_s0, x13 = prk_s1, tail-call `state_to_be_masked_sha384` (170 insns)
  have hlsOut' : LoopEndOutside sOut.loopStack 4 850 := by rw [hlsOut, hls26]; exact hls
  have h27 :
      let s1 := runN hkdf384Prog o 5 sOut
      s1.pc = pc_state_to_be_masked_sha384 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = sOut.dmem ∧
      s1.gprs 12 = BitVec.ofNat 32 (4 * word_prk_s0) ∧
      s1.gprs 13 = BitVec.ofNat 32 (4 * word_prk_s1) := by
    dsimp only
    rw [runN_succ, step_lui hhOut hfOut (by rw [hpcOut]; exact hkdf384Prog_27)
          (by decide) (by decide) (loopEndNe_of_outside hlsOut' (by rw [hpcOut]; decide) (by rw [hpcOut]; decide))]
    dsimp only [advanceMai]; rw [hpcOut]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_28)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsOut' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_29)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsOut' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_30)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsOut' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_jump (hp := hkdf384Prog_31)]
    rotate_left; rfl; rfl; (dsimp only; exact loopEndNe_of_outside hlsOut' (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, hcsOut, by rw [hlsOut, hls26], rfl, by simp [setX]; decide, by simp [setX]; decide⟩
  dsimp only at h27
  rcases (⟨runN hkdf384Prog o 5 sOut, rfl⟩ : ∃ x, runN hkdf384Prog o 5 sOut = x) with ⟨s27, hs27⟩
  rw [hs27] at h27
  rcases h27 with ⟨hpc27, hh27, hf27, hcs27, hls27, hdm27, hx12_27, hx13_27⟩
  let outerSt := sha384Blocks initSha384State (sha384Pad (opadKB ++ sha384StateToBeBytes innerSt)) 2
  have hBE := state_to_be_masked_sha384_spec o s27 word_prk_s0 word_prk_s1 retPc cs outerSt
    (by decide) (by decide) (Or.inl (by decide)) hpc27 hh27 hf27 hcs27 hret
    (by rw [hls27]; exact loopEndOutside_mono hls (by decide) (by decide))
    (hdm27 ▸ hdataOut) hx12_27 hx13_27 (hdm27 ▸ hefghOut) (hdm27 ▸ habcdOut)
  dsimp only at hBE
  rcases (⟨runN hkdf384Prog o 170 s27, rfl⟩ : ∃ x, runN hkdf384Prog o 170 s27 = x) with ⟨sF, hsF⟩
  rw [hsF] at hBE
  rcases hBE with ⟨hpcF, hhF, hfF, hcsF, hlsF, hbe0_F, hbe1_F, hdmF_out, _hgF⟩
  have hbytesF := dmemUnmaskedBytes_of_state_to_be_384 sF.dmem word_prk_s0 word_prk_s1 outerSt hbe0_F hbe1_F
  refine ⟨10 + 18 + 18 + 18 + 18 + 3 + 72 + 4 + nIn + 3 + 72 + 1 + nOut + 5 + 170, ?_⟩
  dsimp only
  rw [runN_add (a := 10 + 18 + 18 + 18 + 18 + 3 + 72 + 4 + nIn + 3 + 72 + 1 + nOut + 5),
      runN_add (a := 10 + 18 + 18 + 18 + 18 + 3 + 72 + 4 + nIn + 3 + 72 + 1 + nOut),
      runN_add (a := 10 + 18 + 18 + 18 + 18 + 3 + 72 + 4 + nIn + 3 + 72 + 1),
      runN_add (a := 10 + 18 + 18 + 18 + 18 + 3 + 72 + 4 + nIn + 3 + 72),
      runN_add (a := 10 + 18 + 18 + 18 + 18 + 3 + 72 + 4 + nIn + 3),
      runN_add (a := 10 + 18 + 18 + 18 + 18 + 3 + 72 + 4 + nIn),
      runN_add (a := 10 + 18 + 18 + 18 + 18 + 3 + 72 + 4),
      runN_add (a := 10 + 18 + 18 + 18 + 18 + 3 + 72),
      runN_add (a := 10 + 18 + 18 + 18 + 18 + 3),
      runN_add (a := 10 + 18 + 18 + 18 + 18),
      runN_add (a := 10 + 18 + 18 + 18),
      runN_add (a := 10 + 18 + 18),
      runN_add (a := 10 + 18),
      runN_add (a := 10),
      hs0, hsR1, hsR2, hsR3, hsR4, hs16, hsSI, hs19, hsIn, hs23, hsSO, hs26, hsOut, hs27, hsF]
  refine ⟨hpcF, hhF, hfF, hcsF, by rw [hlsF, hls27], ?_, ?_, hbytesF.2, ?_⟩
  · exact fun i hi => by
      rw [hdmF_out i (Or.inl (by unfold word_prk_s0; omega)) (Or.inl (by unfold word_prk_s1; omega)), hdm27]
      exact hdataOut i hi
  · rw [hbytesF.1]
    exact sha384_outer_eq_hmac salt (dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen) (Or.inl hsalt_len)
  · intro w hprk_o hmsg_o hhmac_o
    rw [hdmF_out w (by unfold word_prk_s0 word_prk_s1 at *; omega) (by unfold word_prk_s0 word_prk_s1 at *; omega),
        hdm27, hdmOut w (by unfold word_msg_s0 at *; omega), hdm26,
        hdmSO w (by unfold word_msg_s0 at *; omega) (by unfold word_msg_s0 word_msg_s1 at *; omega),
        hdm23, hdmIn w (by unfold word_msg_s0 at *; omega), hdm19,
        hdmSI w (by unfold word_msg_s0 at *; omega) (by unfold word_msg_s0 word_msg_s1 at *; omega),
        hdm16, hdmR4_out w (by unfold word_hmac_msg_s0 word_hmac_msg_s1 at *; omega) (by unfold word_hmac_msg_s0 word_hmac_msg_s1 at *; omega)]

-- ============================================================================
-- 2. `hkdf_expand_sha384_masked` (pc 32..131)
-- ============================================================================

private theorem expand384_zero_step (o : Oracles) (s : State) (k idx : Nat) (rest : List LoopFrame)
    (hk : 1 ≤ k) (hidx : idx < 5)
    (hpc : s.pc = 45) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 45, endPc := 46, itersLeft := k } :: rest)
    (hw31 : s.wregs 31 = 0#256) (hx3 : s.gprs 3 = 31#32)
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * idx))) :
    let s' := runN hkdf384Prog o 2 s
    s'.pc = (if k > 1 then 45 else 47) ∧
    s'.loopStack = (if k > 1 then { startPc := 45, endPc := 46, itersLeft := k - 1 } :: rest else rest) ∧
    s'.halted = false ∧ s'.faulted = false ∧ s'.callStack = s.callStack ∧
    s'.wregs 31 = 0#256 ∧
    (∀ t, t < 8 → s'.dmem (word_hmac_msg_s0 + 8 * idx + t) = 0#32) ∧
    (∀ w, (w < word_hmac_msg_s0 + 8 * idx ∨ word_hmac_msg_s0 + 8 * idx + 8 ≤ w) → s'.dmem w = s.dmem w) ∧
    s'.gprs 12 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * (idx + 1))) ∧
    (∀ r : RegIdx, r ≠ 12 → s'.gprs r = s.gprs r) := by
  dsimp only
  have hne45 : LoopEndNe s.loopStack s.pc := by rw [hls, hpc]; simp [LoopEndNe]
  rw [runN_succ, step_bnSid_incS1 hh hf (by rw [hpc]; exact hkdf384Prog_45)
        (by decide) (by decide) (by decide) (by decide) hne45]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  have ha : addrOffset (BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * idx))) 0 / 4 = word_hmac_msg_s0 + 8 * idx :=
    addrOffset_word_zero _ (by unfold word_hmac_msg_s0; omega)
  have hzero8 : ∀ t, t < 8 → getLane32 0#256 t = 0#32 := by
    intro t ht; have hall : ∀ j : Fin 8, getLane32 0#256 j.val = 0#32 := by decide
    exact hall ⟨t, ht⟩
  by_cases hgt : k > 1
  · rw [runN_succ, step_nop_loopEnd_gt1 (f := { startPc := 45, endPc := 46, itersLeft := k }) (rest := rest) (hp := hkdf384Prog_46)]
    rotate_left; rfl; rfl; exact hls; rfl; exact hgt
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [hgt], by simp [hgt], rfl, rfl, rfl, hw31, ?_, ?_,
            by simp [setX, hx12, bv32_add_32]; congr 1,
            fun r hr => by simp [setX, hr]⟩
    · intro t ht
      simp only [hx3, hx12, ha, show (⟨(31#32).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 31 by decide, hw31]
      rw [dmemWriteWdr_in_range _ (word_hmac_msg_s0 + 8 * idx) _ _ (by omega) (by omega),
          show word_hmac_msg_s0 + 8 * idx + t - (word_hmac_msg_s0 + 8 * idx) = t by omega, hzero8 t ht]
    · intro w hw; simp [hx3, hx12, ha, dmemWriteWdr_out_range _ _ w _ hw]
  · have heq : k = 1 := by omega
    rw [runN_succ, step_nop_loopEnd_eq1 (f := { startPc := 45, endPc := 46, itersLeft := k }) (rest := rest) (hp := hkdf384Prog_46)]
    rotate_left; rfl; rfl; exact hls; rfl; exact heq
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [hgt], by simp [hgt], rfl, rfl, rfl, hw31, ?_, ?_,
            by simp [setX, hx12, bv32_add_32]; congr 1,
            fun r hr => by simp [setX, hr]⟩
    · intro t ht
      simp only [hx3, hx12, ha, show (⟨(31#32).toNat % 32, Nat.mod_lt _ (by decide)⟩ : RegIdx) = 31 by decide, hw31]
      rw [dmemWriteWdr_in_range _ (word_hmac_msg_s0 + 8 * idx) _ _ (by omega) (by omega),
          show word_hmac_msg_s0 + 8 * idx + t - (word_hmac_msg_s0 + 8 * idx) = t by omega, hzero8 t ht]
    · intro w hw; simp [hx3, hx12, ha, dmemWriteWdr_out_range _ _ w _ hw]

private theorem expand384_zero_loop5 (o : Oracles) (s : State) (rest : List LoopFrame)
    (hpc : s.pc = 45) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 45, endPc := 46, itersLeft := 5 } :: rest)
    (hw31 : s.wregs 31 = 0#256) (hx3 : s.gprs 3 = 31#32)
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * 0))) :
    let s' := runN hkdf384Prog o 10 s
    s'.pc = 47 ∧ s'.loopStack = rest ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    (∀ t, t < 40 → s'.dmem (word_hmac_msg_s0 + t) = 0#32) ∧
    (∀ w, (w < word_hmac_msg_s0 ∨ word_hmac_msg_s0 + 40 ≤ w) → s'.dmem w = s.dmem w) ∧
    (∀ r : RegIdx, r ≠ 12 → s'.gprs r = s.gprs r) := by
  have hgen : ∀ k, k ≤ 5 →
      let sk := runN hkdf384Prog o (2 * k) s
      sk.pc = (if k < 5 then 45 else 47) ∧
      sk.loopStack = (if k < 5 then { startPc := 45, endPc := 46, itersLeft := 5 - k } :: rest else rest) ∧
      sk.halted = false ∧ sk.faulted = false ∧ sk.callStack = s.callStack ∧ sk.wregs 31 = 0#256 ∧
      (∀ t, t < 8 * k → sk.dmem (word_hmac_msg_s0 + t) = 0#32) ∧
      (∀ w, (w < word_hmac_msg_s0 ∨ word_hmac_msg_s0 + 8 * k ≤ w) → sk.dmem w = s.dmem w) ∧
      sk.gprs 12 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * k)) ∧
      (∀ r : RegIdx, r ≠ 12 → sk.gprs r = s.gprs r) := by
    intro k
    induction k with
    | zero =>
      intro _; dsimp only; rw [Nat.mul_zero, runN_zero]
      exact ⟨hpc, hls, hh, hf, rfl, hw31, fun _ ht => by omega, fun _ _ => rfl, hx12, fun _ _ => rfl⟩
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hk5 : k < 5 := by omega
      simp only [hk5, ite_true] at hprev
      dsimp only
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, runN_add (a := 2 * k)]
      rcases (⟨runN hkdf384Prog o (2 * k) s, rfl⟩ : ∃ x, runN hkdf384Prog o (2 * k) s = x) with ⟨sA, hsA⟩
      rw [hsA] at hprev ⊢
      rcases hprev with ⟨pcA, lsA, hhA, hfA, csA, w31A, hzA, hdA, x12A, gpA⟩
      have hstep := expand384_zero_step o sA (5 - k) k rest (by omega) hk5
        pcA hhA hfA lsA w31A (by rw [gpA 3 (by decide), hx3]) x12A
      dsimp only at hstep
      rcases (⟨runN hkdf384Prog o 2 sA, rfl⟩ : ∃ x, runN hkdf384Prog o 2 sA = x) with ⟨sB, hsB⟩
      rw [hsB] at hstep ⊢
      rcases hstep with ⟨pcB, lsB, hhB, hfB, csB, w31B, hzB, hdB, x12B, gpB⟩
      have hiff : (5 - k > 1) ↔ (k + 1 < 5) := by omega
      refine ⟨?_, ?_, hhB, hfB, csB.trans csA, w31B, ?_, ?_, x12B, fun r hr => by rw [gpB r hr, gpA r hr]⟩
      · by_cases h1 : k + 1 < 5
        · rw [pcB, show (if 5 - k > 1 then 45 else 47) = 45 by simp [hiff.mpr h1], show (if k + 1 < 5 then 45 else 47) = 45 by simp [h1]]
        · rw [pcB, show (if 5 - k > 1 then 45 else 47) = 47 by simp [mt hiff.mp h1], show (if k + 1 < 5 then 45 else 47) = 47 by simp [h1]]
      · by_cases h1 : k + 1 < 5
        · rw [lsB, show (if 5 - k > 1 then { startPc := 45, endPc := 46, itersLeft := 5 - k - 1 } :: rest else rest) =
                { startPc := 45, endPc := 46, itersLeft := 5 - k - 1 } :: rest by simp [hiff.mpr h1],
              show (if k + 1 < 5 then { startPc := 45, endPc := 46, itersLeft := 5 - (k + 1) } :: rest else rest) =
                { startPc := 45, endPc := 46, itersLeft := 5 - (k + 1) } :: rest by simp [h1],
              show 5 - k - 1 = 5 - (k + 1) by omega]
        · rw [lsB, show (if 5 - k > 1 then { startPc := 45, endPc := 46, itersLeft := 5 - k - 1 } :: rest else rest) = rest by simp [mt hiff.mp h1],
              show (if k + 1 < 5 then { startPc := 45, endPc := 46, itersLeft := 5 - (k + 1) } :: rest else rest) = rest by simp [h1]]
      · intro t ht
        by_cases hlt : t < 8 * k
        · rw [hdB _ (Or.inl (by omega))]; exact hzA t hlt
        · have h := hzB (t - 8 * k) (by omega)
          rw [show word_hmac_msg_s0 + 8 * k + (t - 8 * k) = word_hmac_msg_s0 + t by omega] at h; exact h
      · intro w hw; rw [hdB w (by omega), hdA w (by omega)]
  have h5 := hgen 5 (Nat.le_refl _)
  simp only [Nat.reduceMul, show ¬(5 < 5) by omega, ite_false] at h5
  rcases h5 with ⟨pc5, ls5, hh5, hf5, cs5, _, hz5, hd5, _, gp5⟩
  exact ⟨pc5, ls5, hh5, hf5, cs5, hz5, hd5, gp5⟩

private theorem expand384_mask_step (o : Oracles) (s : State) (k idx : Nat) (rest : List LoopFrame)
    (hk : 1 ≤ k) (hidx : idx < 5)
    (hpc : s.pc = 69) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 69, endPc := 70, itersLeft := k } :: rest)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * idx)))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * idx)))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + 8 * idx))) :
    let s' := runN hkdf384Prog o 16 s
    s'.pc = (if k > 1 then 69 else 71) ∧
    s'.loopStack = (if k > 1 then { startPc := 69, endPc := 70, itersLeft := k - 1 } :: rest else rest) ∧
    s'.halted = false ∧ s'.faulted = false ∧ s'.callStack = s.callStack ∧
    dmemReadWdr s'.dmem (word_hmac_msg_s0 + 8 * idx) ^^^ dmemReadWdr s'.dmem (word_hmac_msg_s1 + 8 * idx) =
      dmemReadWdr s.dmem (word_hmac_msg_s0 + 8 * idx) ∧
    (∀ w, (w < word_hmac_msg_s0 + 8 * idx ∨ word_hmac_msg_s0 + 8 * idx + 8 ≤ w) →
          (w < word_hmac_msg_s1 + 8 * idx ∨ word_hmac_msg_s1 + 8 * idx + 8 ≤ w) → s'.dmem w = s.dmem w) ∧
    s'.gprs 2 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * (idx + 1))) ∧
    s'.gprs 10 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * (idx + 1))) ∧
    s'.gprs 11 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + 8 * (idx + 1))) ∧
    (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  dsimp only
  rw [show (16 : Nat) = 1 + 14 + 1 from rfl, runN_add (a := 1 + 14), runN_add (a := 1)]
  have h1 :
      let s1 := runN hkdf384Prog o 1 s
      s1.pc = pc_mask_unmasked_wdr_384 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 70 :: s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.gprs = s.gprs := by
    dsimp only
    rw [runN_succ, step_jal_call hh hf (by rw [hpc]; exact hkdf384Prog_69) (by rw [hpc]; decide)
          (by rw [hls, hpc]; simp [LoopEndNe])]
    rw [runN_zero]; dsimp only [advanceMai]; rw [hpc]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at h1
  rcases (⟨runN hkdf384Prog o 1 s, rfl⟩ : ∃ x, runN hkdf384Prog o 1 s = x) with ⟨s1, hs1⟩
  rw [hs1] at h1 ⊢
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hg1⟩
  have h2 := mask_unmasked_wdr_384_spec o s1
    (word_hmac_msg_s0 + 8 * idx) (word_hmac_msg_s0 + 8 * idx) (word_hmac_msg_s1 + 8 * idx) 70 s.callStack
    (by unfold word_hmac_msg_s0; omega) (by unfold word_hmac_msg_s0; omega) (by unfold word_hmac_msg_s1; omega)
    (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega))
    hpc1 hh1 hf1 hcs1 (by decide) (by rw [hls1, hls]; dsimp only [LoopEndOutside]; exact Or.inl (by omega))
    (by rw [hg1, hx2]) (by rw [hg1, hx10]) (by rw [hg1, hx11])
  dsimp only at h2
  rcases (⟨runN hkdf384Prog o 14 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 14 s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at h2 ⊢
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hxor2, hdm2, hx2_2, hx10_2, hx11_2, hg2⟩
  have hls2' : s2.loopStack = { startPc := 69, endPc := 70, itersLeft := k } :: rest := hls2.trans (hls1.trans hls)
  have hg_pres : ∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s2.gprs r = s.gprs r := by
    intro r hr
    have hne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 10 ∧ r ≠ 11 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    rw [hg2 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2, hg1]
  by_cases hgt : k > 1
  · rw [runN_succ, step_nop_loopEnd_gt1 hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_70) hls2' hpc2 hgt]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨by simp [hgt], by simp [hgt], rfl, rfl, hcs2, by rw [hxor2, hdm1],
           fun w hw0 hw1 => by rw [hdm2 w hw0 hw1, hdm1],
           by rw [hx2_2, show word_hmac_msg_s0 + 8 * idx + 8 = word_hmac_msg_s0 + 8 * (idx + 1) by omega],
           by rw [hx10_2, show word_hmac_msg_s0 + 8 * idx + 8 = word_hmac_msg_s0 + 8 * (idx + 1) by omega],
           by rw [hx11_2, show word_hmac_msg_s1 + 8 * idx + 8 = word_hmac_msg_s1 + 8 * (idx + 1) by omega],
           hg_pres⟩
  · have heq : k = 1 := by omega
    rw [runN_succ, step_nop_loopEnd_eq1 hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_70) hls2' hpc2 heq]
    rw [runN_zero]; dsimp only [advanceMai]; rw [hpc2]
    exact ⟨by simp [hgt], by simp [hgt], rfl, rfl, hcs2, by rw [hxor2, hdm1],
           fun w hw0 hw1 => by rw [hdm2 w hw0 hw1, hdm1],
           by rw [hx2_2, show word_hmac_msg_s0 + 8 * idx + 8 = word_hmac_msg_s0 + 8 * (idx + 1) by omega],
           by rw [hx10_2, show word_hmac_msg_s0 + 8 * idx + 8 = word_hmac_msg_s0 + 8 * (idx + 1) by omega],
           by rw [hx11_2, show word_hmac_msg_s1 + 8 * idx + 8 = word_hmac_msg_s1 + 8 * (idx + 1) by omega],
           hg_pres⟩

private theorem expand384_mask_loop5 (o : Oracles) (s : State) (rest : List LoopFrame)
    (hpc : s.pc = 69) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 69, endPc := 70, itersLeft := 5 } :: rest)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * 0)))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * 0)))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + 8 * 0))) :
    let s' := runN hkdf384Prog o 80 s
    s'.pc = 71 ∧ s'.loopStack = rest ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧
    (∀ i, i < 160 → dmemUnmaskedByte s'.dmem word_hmac_msg_s0 word_hmac_msg_s1 i =
                      dmemGetByte s.dmem (4 * word_hmac_msg_s0 + i)) ∧
    (∀ w, (w < word_hmac_msg_s0 ∨ word_hmac_msg_s0 + 40 ≤ w) →
          (w < word_hmac_msg_s1 ∨ word_hmac_msg_s1 + 40 ≤ w) → s'.dmem w = s.dmem w) ∧
    (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  have hgen : ∀ k, k ≤ 5 →
      let sk := runN hkdf384Prog o (16 * k) s
      sk.pc = (if k < 5 then 69 else 71) ∧
      sk.loopStack = (if k < 5 then { startPc := 69, endPc := 70, itersLeft := 5 - k } :: rest else rest) ∧
      sk.halted = false ∧ sk.faulted = false ∧ sk.callStack = s.callStack ∧
      (∀ j, j < k →
        dmemReadWdr sk.dmem (word_hmac_msg_s0 + 8 * j) ^^^ dmemReadWdr sk.dmem (word_hmac_msg_s1 + 8 * j) =
          dmemReadWdr s.dmem (word_hmac_msg_s0 + 8 * j)) ∧
      (∀ w, (w < word_hmac_msg_s0 ∨ word_hmac_msg_s0 + 8 * k ≤ w) →
            (w < word_hmac_msg_s1 ∨ word_hmac_msg_s1 + 8 * k ≤ w) → sk.dmem w = s.dmem w) ∧
      sk.gprs 2 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * k)) ∧
      sk.gprs 10 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * k)) ∧
      sk.gprs 11 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + 8 * k)) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → sk.gprs r = s.gprs r) := by
    intro k
    induction k with
    | zero =>
      intro _; dsimp only; rw [Nat.mul_zero, runN_zero]
      exact ⟨hpc, hls, hh, hf, rfl, fun _ hj => by omega, fun _ _ _ => rfl, hx2, hx10, hx11, fun _ _ => rfl⟩
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hk5 : k < 5 := by omega
      simp only [hk5, ite_true] at hprev
      dsimp only
      rw [show 16 * (k + 1) = 16 * k + 16 by omega, runN_add (a := 16 * k)]
      rcases (⟨runN hkdf384Prog o (16 * k) s, rfl⟩ : ∃ x, runN hkdf384Prog o (16 * k) s = x) with ⟨sA, hsA⟩
      rw [hsA] at hprev ⊢
      rcases hprev with ⟨pcA, lsA, hhA, hfA, csA, hxorA, hdA, x2A, x10A, x11A, gpA⟩
      have hstep := expand384_mask_step o sA (5 - k) k rest (by omega) hk5 pcA hhA hfA lsA x2A x10A x11A
      dsimp only at hstep
      rcases (⟨runN hkdf384Prog o 16 sA, rfl⟩ : ∃ x, runN hkdf384Prog o 16 sA = x) with ⟨sB, hsB⟩
      rw [hsB] at hstep ⊢
      rcases hstep with ⟨pcB, lsB, hhB, hfB, csB, hxorB, hdB, x2B, x10B, x11B, gpB⟩
      have hiff : (5 - k > 1) ↔ (k + 1 < 5) := by omega
      refine ⟨?_, ?_, hhB, hfB, csB.trans csA, ?_, ?_, x2B, x10B, x11B, fun r hr => by rw [gpB r hr, gpA r hr]⟩
      · by_cases h1 : k + 1 < 5
        · rw [pcB, show (if 5 - k > 1 then 69 else 71) = 69 by simp [hiff.mpr h1], show (if k + 1 < 5 then 69 else 71) = 69 by simp [h1]]
        · rw [pcB, show (if 5 - k > 1 then 69 else 71) = 71 by simp [mt hiff.mp h1], show (if k + 1 < 5 then 69 else 71) = 71 by simp [h1]]
      · by_cases h1 : k + 1 < 5
        · rw [lsB, show (if 5 - k > 1 then { startPc := 69, endPc := 70, itersLeft := 5 - k - 1 } :: rest else rest) =
                { startPc := 69, endPc := 70, itersLeft := 5 - k - 1 } :: rest by simp [hiff.mpr h1],
              show (if k + 1 < 5 then { startPc := 69, endPc := 70, itersLeft := 5 - (k + 1) } :: rest else rest) =
                { startPc := 69, endPc := 70, itersLeft := 5 - (k + 1) } :: rest by simp [h1],
              show 5 - k - 1 = 5 - (k + 1) by omega]
        · rw [lsB, show (if 5 - k > 1 then { startPc := 69, endPc := 70, itersLeft := 5 - k - 1 } :: rest else rest) = rest by simp [mt hiff.mp h1],
              show (if k + 1 < 5 then { startPc := 69, endPc := 70, itersLeft := 5 - (k + 1) } :: rest else rest) = rest by simp [h1]]
      · intro j hj
        by_cases hlt : j < k
        · have p0 : dmemReadWdr sB.dmem (word_hmac_msg_s0 + 8 * j) = dmemReadWdr sA.dmem (word_hmac_msg_s0 + 8 * j) :=
            dmemReadWdr_congr _ (fun t ht => hdB _ (Or.inl (by omega)) (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)))
          have p1 : dmemReadWdr sB.dmem (word_hmac_msg_s1 + 8 * j) = dmemReadWdr sA.dmem (word_hmac_msg_s1 + 8 * j) :=
            dmemReadWdr_congr _ (fun t ht => hdB _ (Or.inr (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)) (Or.inl (by omega)))
          rw [p0, p1]; exact hxorA j hlt
        · have hjk : j = k := by omega
          subst hjk
          have hsA0 : dmemReadWdr sA.dmem (word_hmac_msg_s0 + 8 * j) = dmemReadWdr s.dmem (word_hmac_msg_s0 + 8 * j) :=
            dmemReadWdr_congr _ (fun t ht => hdA _ (Or.inr (by omega)) (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)))
          rw [hxorB, hsA0]
      · intro w hw0 hw1; rw [hdB w (by omega) (by omega), hdA w (by omega) (by omega)]
  have h5 := hgen 5 (Nat.le_refl _)
  simp only [Nat.reduceMul, show ¬(5 < 5) by omega, ite_false] at h5
  rcases h5 with ⟨pc5, ls5, hh5, hf5, cs5, hxor5, hd5, _, _, _, gp5⟩
  refine ⟨pc5, ls5, hh5, hf5, cs5, ?_, hd5, gp5⟩
  intro i hi
  let j := i / 32
  let r := i % 32
  have hj : j < 5 := by dsimp only [j]; omega
  have hr : r < 32 := by dsimp only [r]; omega
  have hshift : dmemUnmaskedByte (runN hkdf384Prog o 80 s).dmem word_hmac_msg_s0 word_hmac_msg_s1 i =
      dmemUnmaskedByte (runN hkdf384Prog o 80 s).dmem (word_hmac_msg_s0 + 8 * j) (word_hmac_msg_s1 + 8 * j) r := by
    unfold dmemUnmaskedByte
    rw [show 4 * word_hmac_msg_s0 + i = 4 * (word_hmac_msg_s0 + 8 * j) + r by dsimp only [j, r]; omega,
        show 4 * word_hmac_msg_s1 + i = 4 * (word_hmac_msg_s1 + 8 * j) + r by dsimp only [j, r]; omega]
  rw [hshift, dmemUnmaskedByte_of_wdr _ _ _ _ hr, hxor5 j hj,
      getLane32_dmemReadWdr s.dmem (word_hmac_msg_s0 + 8 * j) (r / 4) (by omega), dmemGetByte_word]
  have hw : word_hmac_msg_s0 + 8 * j + r / 4 = word_hmac_msg_s0 + i / 4 := by dsimp only [j, r]; omega
  have hm : r % 4 = i % 4 := by dsimp only [r]; omega
  rw [hw, hm]

/-- One iteration of the 12-word `T(i-1)` XOR loop (pc 80..97, 18 insns). -/
private theorem expand384_xor_prev_step (o : Oracles) (s : State) (src0 src1 dst0 dst1 rem : Nat)
    (hs0 : src0 < 528) (hs1 : src1 < 528) (hd0 : 760 ≤ dst0 ∧ dst0 < 800) (hd1 : 800 ≤ dst1 ∧ dst1 < 840)
    (hrem : 1 ≤ rem) (hrem_hi : rem ≤ 12)
    (hpc : s.pc = 80) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 32 850)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * src0))
    (hx7 : s.gprs 7 = BitVec.ofNat 32 (4 * src1))
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * dst0))
    (hx16 : s.gprs 16 = BitVec.ofNat 32 (4 * dst1))
    (hx21 : s.gprs 21 = BitVec.ofNat 32 rem) :
    let s' := runN hkdf384Prog o 18 s
    s'.pc = (if rem > 1 then 80 else 98) ∧
    s'.halted = false ∧ s'.faulted = false ∧ s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem dst0 = s.dmem src0 ^^^ s.dmem dst0 ∧
    s'.dmem dst1 = s.dmem src1 ^^^ s.dmem dst1 ∧
    (∀ w, w ≠ dst0 → w ≠ dst1 → s'.dmem w = s.dmem w) ∧
    s'.gprs 2 = BitVec.ofNat 32 (4 * (src0 + 1)) ∧
    s'.gprs 7 = BitVec.ofNat 32 (4 * (src1 + 1)) ∧
    s'.gprs 12 = BitVec.ofNat 32 (4 * (dst0 + 1)) ∧
    s'.gprs 16 = BitVec.ofNat 32 (4 * (dst1 + 1)) ∧
    s'.gprs 21 = BitVec.ofNat 32 (rem - 1) ∧
    (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  dsimp only
  have ha_s0 : addrOffset (BitVec.ofNat 32 (4 * src0)) 0 / 4 = src0 := addrOffset_word_zero src0 (by omega)
  have ha_s1 : addrOffset (BitVec.ofNat 32 (4 * src1)) 0 / 4 = src1 := addrOffset_word_zero src1 (by omega)
  have ha_d0 : addrOffset (BitVec.ofNat 32 (4 * dst0)) 0 / 4 = dst0 := addrOffset_word_zero dst0 (by omega)
  have ha_d1 : addrOffset (BitVec.ofNat 32 (4 * dst1)) 0 / 4 = dst1 := addrOffset_word_zero dst1 (by omega)
  rw [show (18 : Nat) = 6 + 6 + 6 from rfl, runN_add (a := 6 + 6), runN_add (a := 6)]
  -- 80..85 (6 insns): share 0
  have h1 :
      let s1 := runN hkdf384Prog o 6 s
      s1.pc = 86 ∧ s1.halted = false ∧ s1.faulted = false ∧ s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = dmemWriteWord s.dmem dst0 (s.dmem src0 ^^^ s.dmem dst0) ∧
      (∀ r : RegIdx, r ≠ 5 → r ≠ 18 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lw hh hf (by rw [hpc]; exact hkdf384Prog_80) (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdf384Prog_81)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_xor (hp := hkdf384Prog_82)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_sw (hp := hkdf384Prog_83)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_84)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_85)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [setX, hx2, hx12, ha_s0, ha_d0], fun r h5 h18 => by simp [setX, h5, h18]⟩
  dsimp only at h1
  rcases (⟨runN hkdf384Prog o 6 s, rfl⟩ : ∃ x, runN hkdf384Prog o 6 s = x) with ⟨s1, hs1⟩
  rw [hs1] at h1 ⊢
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hg1⟩
  -- 86..91 (6 insns): share 1
  have hls1' : LoopEndOutside s1.loopStack 32 850 := hls1 ▸ hls
  have h2 :
      let s2 := runN hkdf384Prog o 6 s1
      s2.pc = 92 ∧ s2.halted = false ∧ s2.faulted = false ∧ s2.callStack = s.callStack ∧ s2.loopStack = s.loopStack ∧
      s2.dmem = dmemWriteWord s1.dmem dst1 (s.dmem src1 ^^^ s.dmem dst1) ∧
      (∀ r : RegIdx, r ≠ 6 → r ≠ 19 → s2.gprs r = s1.gprs r) := by
    dsimp only
    rw [runN_succ, step_lw hh1 hf1 (by rw [hpc1]; exact hkdf384Prog_86) (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
    dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdf384Prog_87)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_xor (hp := hkdf384Prog_88)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_sw (hp := hkdf384Prog_89)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_90)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_91)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨rfl, rfl, rfl, hcs1, hls1, ?_, fun r h6 h19 => by simp [setX, h6, h19]⟩
    simp [setX, hg1 7 (by decide) (by decide), hx7, hg1 16 (by decide) (by decide), hx16, ha_s1, ha_d1,
          hdm1, dmemWriteWord_ne _ dst0 src1 _ (by omega), dmemWriteWord_ne _ dst0 dst1 _ (by omega)]
  dsimp only at h2
  rcases (⟨runN hkdf384Prog o 6 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 6 s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at h2 ⊢
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hg2⟩
  -- 92..97 (6 insns): increment pointers, decrement x21, branch
  have hls2' : LoopEndOutside s2.loopStack 32 850 := hls2 ▸ hls
  rw [runN_succ, step_addi_reg hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_92) (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
  dsimp only [advanceMai]; rw [hpc2]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_93)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_94)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_95)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_96)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bne_zero (hp := hkdf384Prog_97)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  have hx21_2 : s2.gprs 21 = BitVec.ofNat 32 rem := by rw [hg2 21 (by decide) (by decide), hg1 21 (by decide) (by decide), hx21]
  have hx21' : BitVec.ofNat 32 rem + 0xffffffff#32 = BitVec.ofNat 32 (rem - 1) := bv32_ofNat_sub1_pos rem hrem
  refine ⟨?_, rfl, rfl, hcs2, hls2, ?_, ?_, ?_,
          by simp [setX, hg2 2 (by decide) (by decide), hg1 2 (by decide) (by decide), hx2, bv32_add_4],
          by simp [setX, hg2 7 (by decide) (by decide), hg1 7 (by decide) (by decide), hx7, bv32_add_4],
          by simp [setX, hg2 12 (by decide) (by decide), hg1 12 (by decide) (by decide), hx12, bv32_add_4],
          by simp [setX, hg2 16 (by decide) (by decide), hg1 16 (by decide) (by decide), hx16, bv32_add_4],
          by simp [setX, hx21_2, hx21'], ?_⟩
  · simp [setX, hx21_2, hx21']
    by_cases hgt : rem > 1
    · simp [hgt]; intro h; have hv := congrArg BitVec.toNat h; simp at hv; omega
    · simp [hgt, show rem - 1 = 0 by omega]
  · rw [hdm2, dmemWriteWord_ne _ dst1 dst0 _ (by omega), hdm1, dmemWriteWord]; simp
  · rw [hdm2, dmemWriteWord]; simp
  · intro w hw0 hw1; rw [hdm2, dmemWriteWord_ne _ dst1 w _ hw1, hdm1, dmemWriteWord_ne _ dst0 w _ hw0]
  · intro r hr
    have hne : r ≠ 2 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 12 ∧ r ≠ 16 ∧ r ≠ 18 ∧ r ≠ 19 ∧ r ≠ 21 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    simp [setX, hne.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2]
    rw [hg2 r hne.2.2.1 hne.2.2.2.2.2.2.2.1, hg1 r hne.2.1 hne.2.2.2.2.2.2.1]

private theorem expand384_xor_prev_loop12 (o : Oracles) (s : State) (okm0 okm1 : Nat)
    (ho0 : okm0 + 12 ≤ 528) (ho1 : okm1 + 12 ≤ 528)
    (hpc : s.pc = 80) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 32 850)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * okm0))
    (hx7 : s.gprs 7 = BitVec.ofNat 32 (4 * okm1))
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * word_hmac_msg_s0))
    (hx16 : s.gprs 16 = BitVec.ofNat 32 (4 * word_hmac_msg_s1))
    (hx21 : s.gprs 21 = BitVec.ofNat 32 12) :
    let s' := runN hkdf384Prog o 216 s
    s'.pc = 98 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    (∀ k, k < 12 → s'.dmem (word_hmac_msg_s0 + k) = s.dmem (okm0 + k) ^^^ s.dmem (word_hmac_msg_s0 + k) ∧
                   s'.dmem (word_hmac_msg_s1 + k) = s.dmem (okm1 + k) ^^^ s.dmem (word_hmac_msg_s1 + k)) ∧
    (∀ w, (w < word_hmac_msg_s0 ∨ word_hmac_msg_s0 + 12 ≤ w) →
          (w < word_hmac_msg_s1 ∨ word_hmac_msg_s1 + 12 ≤ w) → s'.dmem w = s.dmem w) ∧
    (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s'.gprs r = s.gprs r) := by
  have hgen : ∀ k, k ≤ 12 →
      let sk := runN hkdf384Prog o (18 * k) s
      sk.pc = (if k < 12 then 80 else 98) ∧
      sk.halted = false ∧ sk.faulted = false ∧ sk.callStack = s.callStack ∧ sk.loopStack = s.loopStack ∧
      (∀ t, t < k → sk.dmem (word_hmac_msg_s0 + t) = s.dmem (okm0 + t) ^^^ s.dmem (word_hmac_msg_s0 + t) ∧
                    sk.dmem (word_hmac_msg_s1 + t) = s.dmem (okm1 + t) ^^^ s.dmem (word_hmac_msg_s1 + t)) ∧
      (∀ w, (w < word_hmac_msg_s0 ∨ word_hmac_msg_s0 + k ≤ w) →
            (w < word_hmac_msg_s1 ∨ word_hmac_msg_s1 + k ≤ w) → sk.dmem w = s.dmem w) ∧
      sk.gprs 2 = BitVec.ofNat 32 (4 * (okm0 + k)) ∧
      sk.gprs 7 = BitVec.ofNat 32 (4 * (okm1 + k)) ∧
      sk.gprs 12 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + k)) ∧
      sk.gprs 16 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + k)) ∧
      sk.gprs 21 = BitVec.ofNat 32 (12 - k) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → sk.gprs r = s.gprs r) := by
    intro k
    induction k with
    | zero =>
      intro _; dsimp only; rw [Nat.mul_zero, runN_zero]
      exact ⟨hpc, hh, hf, rfl, rfl, fun _ ht => by omega, fun _ _ _ => rfl,
             by simpa using hx2, by simpa using hx7, by simpa using hx12, by simpa using hx16, hx21, fun _ _ => rfl⟩
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hk12 : k < 12 := by omega
      simp only [hk12, ite_true] at hprev
      dsimp only
      rw [show 18 * (k + 1) = 18 * k + 18 by omega, runN_add (a := 18 * k)]
      rcases (⟨runN hkdf384Prog o (18 * k) s, rfl⟩ : ∃ x, runN hkdf384Prog o (18 * k) s = x) with ⟨sA, hsA⟩
      rw [hsA] at hprev ⊢
      rcases hprev with ⟨pcA, hhA, hfA, csA, lsA, hdoneA, hdA, x2A, x7A, x12A, x16A, x21A, gpA⟩
      have hstep := expand384_xor_prev_step o sA (okm0 + k) (okm1 + k) (word_hmac_msg_s0 + k) (word_hmac_msg_s1 + k) (12 - k)
        (by omega) (by omega) (by unfold word_hmac_msg_s0; omega) (by unfold word_hmac_msg_s1; omega)
        (by omega) (by omega) pcA hhA hfA (lsA ▸ hls) x2A x7A x12A x16A x21A
      dsimp only at hstep
      rcases (⟨runN hkdf384Prog o 18 sA, rfl⟩ : ∃ x, runN hkdf384Prog o 18 sA = x) with ⟨sB, hsB⟩
      rw [hsB] at hstep ⊢
      rcases hstep with ⟨pcB, hhB, hfB, csB, lsB, hd0B, hd1B, hdB, x2B, x7B, x12B, x16B, x21B, gpB⟩
      have hiff : (12 - k > 1) ↔ (k + 1 < 12) := by omega
      refine ⟨?_, hhB, hfB, csB.trans csA, lsB.trans lsA, ?_, ?_,
              by rw [x2B, show okm0 + k + 1 = okm0 + (k + 1) by omega],
              by rw [x7B, show okm1 + k + 1 = okm1 + (k + 1) by omega],
              by rw [x12B, show word_hmac_msg_s0 + k + 1 = word_hmac_msg_s0 + (k + 1) by omega],
              by rw [x16B, show word_hmac_msg_s1 + k + 1 = word_hmac_msg_s1 + (k + 1) by omega],
              by rw [x21B, show 12 - k - 1 = 12 - (k + 1) by omega],
              fun r hr => by rw [gpB r hr, gpA r hr]⟩
      · by_cases h1 : k + 1 < 12
        · rw [pcB, show (if 12 - k > 1 then 80 else 98) = 80 by simp [hiff.mpr h1], show (if k + 1 < 12 then 80 else 98) = 80 by simp [h1]]
        · rw [pcB, show (if 12 - k > 1 then 80 else 98) = 98 by simp [mt hiff.mp h1], show (if k + 1 < 12 then 80 else 98) = 98 by simp [h1]]
      · intro t ht
        by_cases hlt : t < k
        · rw [hdB _ (by omega) (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega),
              hdB _ (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega) (by omega)]
          exact hdoneA t hlt
        · have htk : t = k := by omega
          subst htk
          rw [hd0B, hd1B,
              hdA (okm0 + t) (Or.inl (by unfold word_hmac_msg_s0; omega)) (Or.inl (by unfold word_hmac_msg_s1; omega)),
              hdA (okm1 + t) (Or.inl (by unfold word_hmac_msg_s0; omega)) (Or.inl (by unfold word_hmac_msg_s1; omega)),
              hdA (word_hmac_msg_s0 + t) (Or.inr (by omega)) (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)),
              hdA (word_hmac_msg_s1 + t) (Or.inr (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)) (Or.inr (by omega))]
          exact ⟨rfl, rfl⟩
      · intro w hw0 hw1; rw [hdB w (by omega) (by omega), hdA w (by omega) (by omega)]
  have h12 := hgen 12 (Nat.le_refl _)
  simp only [Nat.reduceMul, show ¬(12 < 12) by omega, ite_false] at h12
  rcases h12 with ⟨pc12, hh12, hf12, cs12, ls12, hdone12, hd12, _, _, _, _, _, gp12⟩
  exact ⟨pc12, hh12, hf12, cs12, ls12, hdone12, hd12, gp12⟩

private theorem bv32_sub48 (w : Nat) (hw : 12 ≤ w) :
    BitVec.ofNat 32 (4 * w) + 0xffffffd0#32 = BitVec.ofNat 32 (4 * (w - 12)) := by
  have h1 : BitVec.ofNat 32 (4 * w) = BitVec.ofNat 32 (4 * (w - 12)) + 48#32 := by
    rw [show (48#32 : Word32) = BitVec.ofNat 32 48 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  rw [h1, BitVec.add_assoc, show (48#32 : Word32) + 0xffffffd0#32 = 0#32 by decide, BitVec.add_zero]

/-- Prepare `hmac_msg` for Expand block `blkIdx` (`1 ≤ blkIdx ≤ 6`): pc 40..97 -> pc 98. -/
private theorem expand384_prep_msg (o : Oracles) (s : State)
    (prk info : List Byte) (infoLen blkIdx remBlocks : Nat)
    (_hprk_len : prk.length = 48)
    (hilen : infoLen ≤ 86) (hblk_lo : 1 ≤ blkIdx) (hblk_hi : blkIdx ≤ 6) (_hrem : 1 ≤ remBlocks)
    (hpc : s.pc = 40) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 32 850)
    (hinfo_eq : dmemReadBytes s.dmem (4 * word_info) infoLen = info)
    (hinfo_len : s.dmem word_info_len = BitVec.ofNat 32 infoLen)
    (hprev : blkIdx > 1 →
      dmemUnmaskedBytes s.dmem (word_okm_s0 + 12 * (blkIdx - 2)) (word_okm_s1 + 12 * (blkIdx - 2)) 48 =
        hkdfExpandBlock384 prk info (blkIdx - 1))
    (hx24 : s.gprs 24 = BitVec.ofNat 32 blkIdx)
    (hx25 : s.gprs 25 = BitVec.ofNat 32 remBlocks)
    (hx26 : s.gprs 26 = BitVec.ofNat 32 (4 * (word_okm_s0 + 12 * (blkIdx - 1))))
    (hx27 : s.gprs 27 = BitVec.ofNat 32 (4 * (word_okm_s1 + 12 * (blkIdx - 1)))) :
    ∃ n : Nat,
      let s' := runN hkdf384Prog o n s
      let prev := hkdfExpandBlock384 prk info (blkIdx - 1)
      let msgLen := (if blkIdx = 1 then 0 else 48) + infoLen + 1
      s'.pc = 98 ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
      (∀ w, (w < word_hmac_msg_s0 ∨ word_hmac_msg_s1 + 40 ≤ w) → s'.dmem w = s.dmem w) ∧
      dmemUnmaskedBytes s'.dmem word_hmac_msg_s0 word_hmac_msg_s1 msgLen =
        prev ++ info ++ [BitVec.ofNat 8 blkIdx] ∧
      s'.gprs 14 = BitVec.ofNat 32 msgLen ∧
      s'.gprs 24 = BitVec.ofNat 32 blkIdx ∧
      s'.gprs 25 = BitVec.ofNat 32 remBlocks ∧
      s'.gprs 26 = BitVec.ofNat 32 (4 * (word_okm_s0 + 12 * (blkIdx - 1))) ∧
      s'.gprs 27 = BitVec.ofNat 32 (4 * (word_okm_s1 + 12 * (blkIdx - 1))) := by
  -- 40..44 (5 insns) + loop5 zero (10 insns) + 47..51 (5 insns)
  have h1 :
      let s1 := runN hkdf384Prog o 5 s
      s1.pc = 45 ∧ s1.halted = false ∧ s1.faulted = false ∧ s1.callStack = s.callStack ∧
      s1.loopStack = { startPc := 45, endPc := 46, itersLeft := 5 } :: s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.wregs 31 = 0#256 ∧ s1.gprs 3 = 31#32 ∧
      s1.gprs 12 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * 0)) ∧
      (∀ r : RegIdx, r ∈ [24, 25, 26, 27] → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hh hf (by rw [hpc]; exact hkdf384Prog_40) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_41)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnXor (hp := hkdf384Prog_42)]
    rotate_left; rfl; rfl; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; simp only [Nat.reduceAdd, BitVec.shiftLeft_zero]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_43)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_loopi (hp := hkdf384Prog_44)]
    rotate_left; rfl; rfl; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)); decide
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [setW], by simp [setX], by simp [setX]; decide, ?_⟩
    intro r hr; have hne : r ≠ 3 ∧ r ≠ 12 := by refine ⟨?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    simp [setX, hne.1, hne.2]
  dsimp only at h1
  rcases (⟨runN hkdf384Prog o 5 s, rfl⟩ : ∃ x, runN hkdf384Prog o 5 s = x) with ⟨s1, hs1⟩
  rw [hs1] at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hw31_1, hx3_1, hx12_1, hg1⟩
  have h2 := expand384_zero_loop5 o s1 s.loopStack hpc1 hh1 hf1 hls1 hw31_1 hx3_1 hx12_1
  dsimp only at h2
  rcases (⟨runN hkdf384Prog o 10 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 10 s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at h2
  rcases h2 with ⟨hpc2, hls2, hh2, hf2, hcs2, hzero2, hdm2_out, hg2⟩
  -- 47..51 (5 insns): load info_len, branch on x24 != 1
  have hls2' : LoopEndOutside s2.loopStack 32 850 := hls2 ▸ hls
  have h3 :
      let s3 := runN hkdf384Prog o 5 s2
      s3.pc = (if blkIdx = 1 then 52 else 57) ∧
      s3.halted = false ∧ s3.faulted = false ∧ s3.callStack = s.callStack ∧ s3.loopStack = s.loopStack ∧
      s3.dmem = s2.dmem ∧ s3.gprs 14 = BitVec.ofNat 32 infoLen ∧
      (∀ r : RegIdx, r ∈ [24, 25, 26, 27] → s3.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_47) (by decide) (by decide)
          (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    dsimp only [advanceMai]; rw [hpc2]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_48)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdf384Prog_49)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_50)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bne_reg (hp := hkdf384Prog_51)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    have ha_il : addrOffset 0xbc4#32 0 / 4 = word_info_len := by decide
    have hdm_il : s2.dmem word_info_len = BitVec.ofNat 32 infoLen := by
      rw [hdm2_out word_info_len (Or.inl (by decide)), hdm1, hinfo_len]
    have hx24_2 : s2.gprs 24 = BitVec.ofNat 32 blkIdx := by rw [hg2 24 (by decide), hg1 24 (by decide), hx24]
    refine ⟨?_, rfl, rfl, hcs2.trans hcs1, hls2, rfl, by simp [setX, ha_il, hdm_il], ?_⟩
    · simp [setX, hx24_2]
      by_cases hb1 : blkIdx = 1
      · subst hb1; decide
      · have hne : BitVec.ofNat 32 blkIdx ≠ 1#32 := by
          intro h; have hv := congrArg BitVec.toNat h; simp at hv; omega
        simp [hb1, hne]
    · intro r hr
      have hne : r ≠ 2 ∧ r ≠ 12 ∧ r ≠ 14 := by refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
      simp [setX, hne.1, hne.2.2]; rw [hg2 r hne.2.1, hg1 r hr]
  dsimp only at h3
  rcases (⟨runN hkdf384Prog o 5 s2, rfl⟩ : ∃ x, runN hkdf384Prog o 5 s2 = x) with ⟨s3, hs3⟩
  rw [hs3] at h3
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hx14_3, hg3⟩
  -- Branch 52..61 -> 62 (calls `write_info_and_counter_384`)
  let msgLen := (if blkIdx = 1 then 0 else 48) + infoLen + 1
  let dstOff := if blkIdx = 1 then 0 else 12
  have h4 :
      ∃ n4 : Nat,
        let s4 := runN hkdf384Prog o n4 s3
        s4.pc = 62 ∧ s4.halted = false ∧ s4.faulted = false ∧
        s4.callStack = s.callStack ∧ s4.loopStack = s.loopStack ∧
        (∀ w, (w < word_hmac_msg_s0 ∨ word_hmac_msg_s0 + 40 ≤ w) → s4.dmem w = s.dmem w) ∧
        (∀ i, i < 160 →
          dmemGetByte s4.dmem (4 * word_hmac_msg_s0 + i) =
            if i < 4 * dstOff then 0#8
            else if i < 4 * dstOff + infoLen then dmemGetByte s.dmem (4 * word_info + (i - 4 * dstOff))
            else if i = 4 * dstOff + infoLen then BitVec.ofNat 8 blkIdx
            else 0#8) ∧
        s4.gprs 14 = BitVec.ofNat 32 msgLen ∧
        (∀ r : RegIdx, r ∈ [24, 25, 26, 27] → s4.gprs r = s.gprs r) := by
    have hls3' : LoopEndOutside s3.loopStack 32 850 := hls3 ▸ hls
    have hdm3_il : s3.dmem word_info_len = BitVec.ofNat 32 infoLen := by
      rw [hdm3, hdm2_out word_info_len (Or.inl (by decide)), hdm1, hinfo_len]
    by_cases hb1 : blkIdx = 1
    · simp only [hb1, ite_true] at hpc3
      -- 52..55 (4 insns) -> write_info_and_counter_384 -> 56: jal x0, 62
      have ha :
          let sA := runN hkdf384Prog o 4 s3
          sA.pc = pc_write_info_and_counter_384 ∧ sA.halted = false ∧ sA.faulted = false ∧
          sA.callStack = 56 :: s.callStack ∧ sA.loopStack = s.loopStack ∧ sA.dmem = s3.dmem ∧
          sA.gprs 12 = BitVec.ofNat 32 (4 * word_hmac_msg_s0) ∧
          sA.gprs 14 = BitVec.ofNat 32 (infoLen + 1) ∧
          (∀ r : RegIdx, r ∈ [24, 25, 26, 27] → sA.gprs r = s.gprs r) := by
        dsimp only
        rw [runN_succ, step_addi_reg hh3 hf3 (by rw [hpc3]; exact hkdf384Prog_52) (by decide) (by decide) (by decide)
              (loopEndNe_of_outside hls3' (by rw [hpc3]; decide) (by rw [hpc3]; decide))]
        dsimp only [advanceMai]; rw [hpc3]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_lui (hp := hkdf384Prog_53)]
        rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls3' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_addi_reg (hp := hkdf384Prog_54)]
        rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls3' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_jal_call (hp := hkdf384Prog_55)]
        · rw [runN_zero]; dsimp only [advanceMai]
          refine ⟨rfl, rfl, rfl, by rw [hcs3], hls3, rfl, by simp [setX]; decide, ?_, ?_⟩
          · simp [setX, hx14_3, ← BitVec.ofNat_add]
          · intro r hr
            have hne : r ≠ 12 ∧ r ≠ 14 := by refine ⟨?_, ?_⟩ <;> (intro h; subst h; simp at hr)
            simp [setX, hne.1, hne.2]; exact hg3 r hr
        · rfl
        · rfl
        · dsimp only; decide
        · dsimp only; exact loopEndNe_of_outside hls3' (by decide) (by decide)
      dsimp only at ha
      rcases (⟨runN hkdf384Prog o 4 s3, rfl⟩ : ∃ x, runN hkdf384Prog o 4 s3 = x) with ⟨sA, hsA⟩
      rw [hsA] at ha
      rcases ha with ⟨hpcA, hhA, hfA, hcsA, hlsA, hdmA, hx12A, hx14A, hgA⟩
      have hW := write_info_and_counter_384_spec o sA word_hmac_msg_s0 infoLen blkIdx 56 s.callStack
        (by decide) (Or.inr (by decide)) hilen (by omega) hpcA hhA hfA hcsA (by decide)
        (by rw [hlsA]; exact loopEndOutside_mono hls (by decide) (by decide))
        (hdmA ▸ hdm3_il) hx12A (by rw [hgA 24 (by decide), hx24])
        (fun t ht => by rw [hdmA, hdm3]; exact hzero2 t (by omega))
      rcases hW with ⟨nW, hW⟩
      dsimp only at hW
      rcases (⟨runN hkdf384Prog o nW sA, rfl⟩ : ∃ x, runN hkdf384Prog o nW sA = x) with ⟨sW, hsW⟩
      rw [hsW] at hW
      rcases hW with ⟨hpcW, hhW, hfW, hcsW, hlsW, hdmW_out, hdmW_in, hgW⟩
      refine ⟨4 + nW + 1, ?_⟩
      dsimp only
      rw [runN_add (a := 4 + nW), runN_add (a := 4), hsA, hsW]
      rw [runN_succ, step_jal_jump hhW hfW (by rw [hpcW]; exact hkdf384Prog_56)
            (loopEndNe_of_outside (by rw [hlsW, hlsA]; exact hls) (by rw [hpcW]; decide) (by rw [hpcW]; decide))]
      rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, hcsW, by rw [hlsW, hlsA], ?_, ?_,
              by rw [hgW 14 (by decide), hx14A]; dsimp only [msgLen]; simp [hb1],
              fun r hr => by rw [hgW r (by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> simp), hgA r hr]⟩
      · intro w hw; rw [hdmW_out w (by omega), hdmA, hdm3, hdm2_out w hw, hdm1]
      · intro i hi
        dsimp only [dstOff]; simp only [hb1, ite_true, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.not_lt_zero, ite_false]
        by_cases h88 : i < 88
        · rw [hdmW_in i h88, dmemGetByte_word, dmemGetByte_word, hdmA, hdm3,
              hdm2_out (word_info + i / 4) (Or.inl (by unfold word_info word_hmac_msg_s0; omega)), hdm1, hb1]
        · rw [dmemGetByte_word, hdmW_out (word_hmac_msg_s0 + i / 4) (Or.inr (by omega)), hdmA, hdm3,
              hzero2 (i / 4) (by omega)]
          have h1 : ¬(i < infoLen) := by omega
          have h2 : ¬(i = infoLen) := by omega
          simp only [h1, h2, ite_false]
          have hz : ∀ k : Fin 4, ((0#32 : Word32) >>> (k.val * 8)).truncate 8 = 0#8 := by decide
          exact hz ⟨i % 4, by omega⟩
    · simp only [hb1, ite_false] at hpc3
      -- 57..61 (5 insns) -> write_info_and_counter_384 at word_hmac_msg_s0 + 12 (retPc = 62)
      have ha :
          let sA := runN hkdf384Prog o 5 s3
          sA.pc = pc_write_info_and_counter_384 ∧ sA.halted = false ∧ sA.faulted = false ∧
          sA.callStack = 62 :: s.callStack ∧ sA.loopStack = s.loopStack ∧ sA.dmem = s3.dmem ∧
          sA.gprs 12 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 12)) ∧
          sA.gprs 14 = BitVec.ofNat 32 (48 + infoLen + 1) ∧
          (∀ r : RegIdx, r ∈ [24, 25, 26, 27] → sA.gprs r = s.gprs r) := by
        dsimp only
        rw [runN_succ, step_addi_reg hh3 hf3 (by rw [hpc3]; exact hkdf384Prog_57) (by decide) (by decide) (by decide)
              (loopEndNe_of_outside hls3' (by rw [hpc3]; decide) (by rw [hpc3]; decide))]
        dsimp only [advanceMai]; rw [hpc3]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_lui (hp := hkdf384Prog_58)]
        rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls3' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_addi_reg (hp := hkdf384Prog_59)]
        rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls3' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_addi_reg (hp := hkdf384Prog_60)]
        rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls3' (by decide) (by decide))
        dsimp only [advanceMai]; simp only [Nat.reduceAdd]
        rw [runN_succ, step_jal_call (hp := hkdf384Prog_61)]
        · rw [runN_zero]; dsimp only [advanceMai]
          refine ⟨rfl, rfl, rfl, by rw [hcs3], hls3, rfl, by simp [setX]; decide, ?_, ?_⟩
          · simp [setX, hx14_3, ← BitVec.ofNat_add]
            congr 1; omega
          · intro r hr
            have hne : r ≠ 12 ∧ r ≠ 14 := by refine ⟨?_, ?_⟩ <;> (intro h; subst h; simp at hr)
            simp [setX, hne.1, hne.2]; exact hg3 r hr
        · rfl
        · rfl
        · dsimp only; decide
        · dsimp only; exact loopEndNe_of_outside hls3' (by decide) (by decide)
      dsimp only at ha
      rcases (⟨runN hkdf384Prog o 5 s3, rfl⟩ : ∃ x, runN hkdf384Prog o 5 s3 = x) with ⟨sA, hsA⟩
      rw [hsA] at ha
      rcases ha with ⟨hpcA, hhA, hfA, hcsA, hlsA, hdmA, hx12A, hx14A, hgA⟩
      have hW := write_info_and_counter_384_spec o sA (word_hmac_msg_s0 + 12) infoLen blkIdx 62 s.callStack
        (by decide) (Or.inr (by decide)) hilen (by omega) hpcA hhA hfA hcsA (by decide)
        (by rw [hlsA]; exact loopEndOutside_mono hls (by decide) (by decide))
        (hdmA ▸ hdm3_il) hx12A (by rw [hgA 24 (by decide), hx24])
        (fun t ht => by rw [hdmA, hdm3, show word_hmac_msg_s0 + 12 + t = word_hmac_msg_s0 + (12 + t) by omega]; exact hzero2 (12 + t) (by omega))
      rcases hW with ⟨nW, hW⟩
      dsimp only at hW
      rcases (⟨runN hkdf384Prog o nW sA, rfl⟩ : ∃ x, runN hkdf384Prog o nW sA = x) with ⟨sW, hsW⟩
      rw [hsW] at hW
      rcases hW with ⟨hpcW, hhW, hfW, hcsW, hlsW, hdmW_out, hdmW_in, hgW⟩
      refine ⟨5 + nW, ?_⟩
      dsimp only
      rw [runN_add (a := 5), hsA, hsW]
      refine ⟨hpcW, hhW, hfW, hcsW, by rw [hlsW, hlsA], ?_, ?_,
              by rw [hgW 14 (by decide), hx14A]; dsimp only [msgLen]; simp [hb1],
              fun r hr => by rw [hgW r (by simp at hr ⊢; rcases hr with rfl | rfl | rfl | rfl <;> simp), hgA r hr]⟩
      · intro w hw; rw [hdmW_out w (by omega), hdmA, hdm3, hdm2_out w hw, hdm1]
      · intro i hi
        dsimp only [dstOff]; simp only [hb1, ite_false]
        by_cases h48 : i < 48
        · simp only [show i < 4 * 12 by omega, ite_true]
          rw [dmemGetByte_word, hdmW_out (word_hmac_msg_s0 + i / 4) (Or.inl (by omega)), hdmA, hdm3, hzero2 (i / 4) (by omega)]
          have hz : ∀ k : Fin 4, ((0#32 : Word32) >>> (k.val * 8)).truncate 8 = 0#8 := by decide
          exact hz ⟨i % 4, by omega⟩
        · simp only [show ¬(i < 4 * 12) by omega, ite_false]
          by_cases h136 : i < 136
          · have hshift : dmemGetByte sW.dmem (4 * word_hmac_msg_s0 + i) =
                dmemGetByte sW.dmem (4 * (word_hmac_msg_s0 + 12) + (i - 48)) := by congr 1; omega
            rw [hshift, hdmW_in (i - 48) (by omega), dmemGetByte_word, dmemGetByte_word, hdmA, hdm3,
                hdm2_out (word_info + (i - 48) / 4) (Or.inl (by unfold word_info word_hmac_msg_s0; omega)), hdm1]
            have hc1 : (i - 48 < infoLen) ↔ (i < 4 * 12 + infoLen) := by omega
            have hc2 : (i - 48 = infoLen) ↔ (i = 4 * 12 + infoLen) := by omega
            simp only [hc1, hc2, show 4 * 12 = 48 by decide]
          · rw [dmemGetByte_word, hdmW_out (word_hmac_msg_s0 + i / 4) (Or.inr (by omega)), hdmA, hdm3, hzero2 (i / 4) (by omega)]
            have h1 : ¬(i < 4 * 12 + infoLen) := by omega
            have h2 : ¬(i = 4 * 12 + infoLen) := by omega
            simp only [h1, h2, ite_false]
            have hz : ∀ k : Fin 4, ((0#32 : Word32) >>> (k.val * 8)).truncate 8 = 0#8 := by decide
            exact hz ⟨i % 4, by omega⟩
  rcases h4 with ⟨n4, h4⟩
  dsimp only at h4
  rcases (⟨runN hkdf384Prog o n4 s3, rfl⟩ : ∃ x, runN hkdf384Prog o n4 s3 = x) with ⟨s4, hs4⟩
  rw [hs4] at h4
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4_out, hdm4_in, hx14_4, hg4⟩
  -- 62..68 (7 insns) + mask_loop5 (80 insns) + 71..72 (2 insns)
  have hls4' : LoopEndOutside s4.loopStack 32 850 := hls4 ▸ hls
  have h5 :
      let s5 := runN hkdf384Prog o 7 s4
      s5.pc = 69 ∧ s5.halted = false ∧ s5.faulted = false ∧ s5.callStack = s.callStack ∧
      s5.loopStack = { startPc := 69, endPc := 70, itersLeft := 5 } :: s.loopStack ∧
      s5.dmem = s4.dmem ∧
      s5.gprs 2 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * 0)) ∧
      s5.gprs 10 = BitVec.ofNat 32 (4 * (word_hmac_msg_s0 + 8 * 0)) ∧
      s5.gprs 11 = BitVec.ofNat 32 (4 * (word_hmac_msg_s1 + 8 * 0)) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s5.gprs r = s4.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hh4 hf4 (by rw [hpc4]; exact hkdf384Prog_62) (by decide) (by decide)
          (loopEndNe_of_outside hls4' (by rw [hpc4]; decide) (by rw [hpc4]; decide))]
    dsimp only [advanceMai]; rw [hpc4]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_63)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_64)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_65)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_66)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_67)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_loopi (hp := hkdf384Prog_68)]
    rotate_left; rfl; rfl; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide)); decide
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨rfl, rfl, rfl, hcs4, by rw [hls4], rfl,
            by simp [setX]; decide, by simp [setX]; decide, by simp [setX]; decide, ?_⟩
    intro r hr; have hne : r ≠ 2 ∧ r ≠ 10 ∧ r ≠ 11 := by refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
    simp [setX, hne.1, hne.2.1, hne.2.2]
  dsimp only at h5
  rcases (⟨runN hkdf384Prog o 7 s4, rfl⟩ : ∃ x, runN hkdf384Prog o 7 s4 = x) with ⟨s5, hs5⟩
  rw [hs5] at h5
  rcases h5 with ⟨hpc5, hh5, hf5, hcs5, hls5, hdm5, hx2_5, hx10_5, hx11_5, hg5⟩
  have h6 := expand384_mask_loop5 o s5 s.loopStack hpc5 hh5 hf5 hls5 hx2_5 hx10_5 hx11_5
  dsimp only at h6
  rcases (⟨runN hkdf384Prog o 80 s5, rfl⟩ : ∃ x, runN hkdf384Prog o 80 s5 = x) with ⟨s6, hs6⟩
  rw [hs6] at h6
  rcases h6 with ⟨hpc6, hls6, hh6, hf6, hcs6, hbytes6, hdm6_out, hg6⟩
  -- 71..72 (2 insns): beq x24, 1, 98
  have hls6' : LoopEndOutside s6.loopStack 32 850 := hls6 ▸ hls
  have h7 :
      let s7 := runN hkdf384Prog o 2 s6
      s7.pc = (if blkIdx = 1 then 98 else 73) ∧
      s7.halted = false ∧ s7.faulted = false ∧ s7.callStack = s.callStack ∧ s7.loopStack = s.loopStack ∧
      s7.dmem = s6.dmem ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s7.gprs r = s4.gprs r) := by
    dsimp only
    rw [runN_succ, step_addi_reg hh6 hf6 (by rw [hpc6]; exact hkdf384Prog_71) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls6' (by rw [hpc6]; decide) (by rw [hpc6]; decide))]
    dsimp only [advanceMai]; rw [hpc6]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_beq_reg (hp := hkdf384Prog_72)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls6' (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    have hx24_6 : s6.gprs 24 = BitVec.ofNat 32 blkIdx := by rw [hg6 24 (by decide), hg5 24 (by decide), hg4 24 (by decide), hx24]
    refine ⟨?_, rfl, rfl, hcs6.trans hcs5, hls6, rfl, ?_⟩
    · simp [setX, hx24_6]
      by_cases hb1 : blkIdx = 1
      · subst hb1; decide
      · have hne : BitVec.ofNat 32 blkIdx ≠ 1#32 := by
          intro h; have hv := congrArg BitVec.toNat h; simp at hv; omega
        simp [hb1, hne]
    · intro r hr; have hne : r ≠ 2 := by intro h; subst h; simp at hr
      simp [setX, hne]; rw [hg6 r hr, hg5 r hr]
  dsimp only at h7
  rcases (⟨runN hkdf384Prog o 2 s6, rfl⟩ : ∃ x, runN hkdf384Prog o 2 s6 = x) with ⟨s7, hs7⟩
  rw [hs7] at h7
  rcases h7 with ⟨hpc7, hh7, hf7, hcs7, hls7, hdm7, hg7⟩
  -- Finish: if blkIdx = 1 we are already at pc 98; if blkIdx > 1 run 73..79 (7 insns) + xor_prev_loop12 (216 insns)
  have hinfo_len_eq : info.length = infoLen := by rw [← hinfo_eq]; exact dmemReadBytes_length _ _ _
  have hget_app : ∀ (a b : List Byte) (idx : Nat),
      (a ++ b).getD idx 0#8 = if idx < a.length then a.getD idx 0#8 else b.getD (idx - a.length) 0#8 := by
    intro a b idx; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
  by_cases hb1 : blkIdx = 1
  · simp only [hb1, ite_true] at hpc7
    refine ⟨5 + 10 + 5 + n4 + 7 + 80 + 2, ?_⟩
    dsimp only
    rw [runN_add (a := 5 + 10 + 5 + n4 + 7 + 80), runN_add (a := 5 + 10 + 5 + n4 + 7),
        runN_add (a := 5 + 10 + 5 + n4), runN_add (a := 5 + 10 + 5),
        runN_add (a := 5 + 10), runN_add (a := 5), hs1, hs2, hs3, hs4, hs5, hs6, hs7]
    refine ⟨hpc7, hh7, hf7, hcs7, hls7, ?_, ?_,
            by rw [hg7 14 (by decide), hx14_4],
            by rw [hg7 24 (by decide), hg4 24 (by decide), hx24],
            by rw [hg7 25 (by decide), hg4 25 (by decide), hx25],
            by rw [hg7 26 (by decide), hg4 26 (by decide), hx26],
            by rw [hg7 27 (by decide), hg4 27 (by decide), hx27]⟩
    · intro w hw
      rw [hdm7, hdm6_out w (by unfold word_hmac_msg_s0 word_hmac_msg_s1 at *; omega) (by unfold word_hmac_msg_s0 word_hmac_msg_s1 at *; omega),
          hdm5, hdm4_out w (by unfold word_hmac_msg_s0 word_hmac_msg_s1 at *; omega)]
    · have hprev_nil : hkdfExpandBlock384 prk info (blkIdx - 1) = [] := by simp [hb1, hkdfExpandBlock384]
      rw [hprev_nil, List.nil_append]
      apply list_eq_of_getD 0#8
      · simp [dmemUnmaskedBytes_length, hinfo_len_eq, hb1]
      · intro i hi
        rw [dmemUnmaskedBytes_length] at hi
        simp only [hb1, ite_true, Nat.zero_add] at hi ⊢
        rw [dmemUnmaskedBytes_getD _ _ _ _ i hi, hdm7, hbytes6 i (by omega), hdm5,
            hdm4_in i (by omega), hget_app, hinfo_len_eq]
        dsimp only [dstOff]; simp only [hb1, ite_true, Nat.mul_zero, Nat.zero_add, Nat.sub_zero, Nat.not_lt_zero, ite_false]
        by_cases hlt : i < infoLen
        · simp only [hlt, ite_true]; rw [← hinfo_eq, dmemReadBytes_getD _ _ _ i hlt]
        · have heq : i = infoLen := by omega
          simp [heq]
  · simp only [hb1, ite_false] at hpc7
    have hgt1 : blkIdx > 1 := by omega
    have hls7' : LoopEndOutside s7.loopStack 32 850 := hls7 ▸ hls
    have h8 :
        let s8 := runN hkdf384Prog o 7 s7
        s8.pc = 80 ∧ s8.halted = false ∧ s8.faulted = false ∧ s8.callStack = s.callStack ∧ s8.loopStack = s.loopStack ∧
        s8.dmem = s7.dmem ∧
        s8.gprs 2 = BitVec.ofNat 32 (4 * (word_okm_s0 + 12 * (blkIdx - 2))) ∧
        s8.gprs 7 = BitVec.ofNat 32 (4 * (word_okm_s1 + 12 * (blkIdx - 2))) ∧
        s8.gprs 12 = BitVec.ofNat 32 (4 * word_hmac_msg_s0) ∧
        s8.gprs 16 = BitVec.ofNat 32 (4 * word_hmac_msg_s1) ∧
        s8.gprs 21 = BitVec.ofNat 32 12 ∧
        (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s8.gprs r = s4.gprs r) := by
      dsimp only
      rw [runN_succ, step_addi_reg hh7 hf7 (by rw [hpc7]; exact hkdf384Prog_73) (by decide) (by decide) (by decide)
            (loopEndNe_of_outside hls7' (by rw [hpc7]; decide) (by rw [hpc7]; decide))]
      dsimp only [advanceMai]; rw [hpc7]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_addi_reg (hp := hkdf384Prog_74)]
      rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls7' (by decide) (by decide))
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_lui (hp := hkdf384Prog_75)]
      rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls7' (by decide) (by decide))
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_addi_reg (hp := hkdf384Prog_76)]
      rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls7' (by decide) (by decide))
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_lui (hp := hkdf384Prog_77)]
      rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls7' (by decide) (by decide))
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_addi_reg (hp := hkdf384Prog_78)]
      rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls7' (by decide) (by decide))
      dsimp only [advanceMai]; simp only [Nat.reduceAdd]
      rw [runN_succ, step_addi_reg (hp := hkdf384Prog_79)]
      rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls7' (by decide) (by decide))
      rw [runN_zero]; dsimp only [advanceMai]
      have hx26_7 : s7.gprs 26 = BitVec.ofNat 32 (4 * (word_okm_s0 + 12 * (blkIdx - 1))) := by
        rw [hg7 26 (by decide), hg4 26 (by decide), hx26]
      have hx27_7 : s7.gprs 27 = BitVec.ofNat 32 (4 * (word_okm_s1 + 12 * (blkIdx - 1))) := by
        rw [hg7 27 (by decide), hg4 27 (by decide), hx27]
      refine ⟨rfl, rfl, rfl, hcs7, hls7, rfl, ?_, ?_, by simp [setX]; decide, by simp [setX]; decide, by simp [setX], ?_⟩
      · simp [setX, hx26_7]
        rw [bv32_sub48 (word_okm_s0 + 12 * (blkIdx - 1)) (by omega),
            show word_okm_s0 + 12 * (blkIdx - 1) - 12 = word_okm_s0 + 12 * (blkIdx - 2) by omega]
      · simp [setX, hx27_7]
        rw [bv32_sub48 (word_okm_s1 + 12 * (blkIdx - 1)) (by omega),
            show word_okm_s1 + 12 * (blkIdx - 1) - 12 = word_okm_s1 + 12 * (blkIdx - 2) by omega]
      · intro r hr
        have hne : r ≠ 2 ∧ r ≠ 7 ∧ r ≠ 12 ∧ r ≠ 16 ∧ r ≠ 21 := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at hr)
        simp [setX, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]; exact hg7 r hr
    dsimp only at h8
    rcases (⟨runN hkdf384Prog o 7 s7, rfl⟩ : ∃ x, runN hkdf384Prog o 7 s7 = x) with ⟨s8, hs8⟩
    rw [hs8] at h8
    rcases h8 with ⟨hpc8, hh8, hf8, hcs8, hls8, hdm8, hx2_8, hx7_8, hx12_8, hx16_8, hx21_8, hg8⟩
    have h9 := expand384_xor_prev_loop12 o s8 (word_okm_s0 + 12 * (blkIdx - 2)) (word_okm_s1 + 12 * (blkIdx - 2))
      (by unfold word_okm_s0; omega) (by unfold word_okm_s1; omega)
      hpc8 hh8 hf8 (hls8 ▸ hls) hx2_8 hx7_8 hx12_8 hx16_8 hx21_8
    dsimp only at h9
    rcases (⟨runN hkdf384Prog o 216 s8, rfl⟩ : ∃ x, runN hkdf384Prog o 216 s8 = x) with ⟨s9, hs9⟩
    rw [hs9] at h9
    rcases h9 with ⟨hpc9, hh9, hf9, hcs9, hls9, hdone9, hdm9_out, hg9⟩
    refine ⟨5 + 10 + 5 + n4 + 7 + 80 + 2 + 7 + 216, ?_⟩
    dsimp only
    rw [runN_add (a := 5 + 10 + 5 + n4 + 7 + 80 + 2 + 7),
        runN_add (a := 5 + 10 + 5 + n4 + 7 + 80 + 2),
        runN_add (a := 5 + 10 + 5 + n4 + 7 + 80),
        runN_add (a := 5 + 10 + 5 + n4 + 7),
        runN_add (a := 5 + 10 + 5 + n4),
        runN_add (a := 5 + 10 + 5),
        runN_add (a := 5 + 10),
        runN_add (a := 5),
        hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9]
    refine ⟨hpc9, hh9, hf9, hcs9.trans hcs8, hls9.trans hls8, ?_, ?_,
            by rw [hg9 14 (by decide), hg8 14 (by decide), hx14_4],
            by rw [hg9 24 (by decide), hg8 24 (by decide), hg4 24 (by decide), hx24],
            by rw [hg9 25 (by decide), hg8 25 (by decide), hg4 25 (by decide), hx25],
            by rw [hg9 26 (by decide), hg8 26 (by decide), hg4 26 (by decide), hx26],
            by rw [hg9 27 (by decide), hg8 27 (by decide), hg4 27 (by decide), hx27]⟩
    · intro w hw
      rw [hdm9_out w (by unfold word_hmac_msg_s0 word_hmac_msg_s1 at *; omega) (by unfold word_hmac_msg_s0 word_hmac_msg_s1 at *; omega),
          hdm8, hdm7,
          hdm6_out w (by unfold word_hmac_msg_s0 word_hmac_msg_s1 at *; omega) (by unfold word_hmac_msg_s0 word_hmac_msg_s1 at *; omega),
          hdm5, hdm4_out w (by unfold word_hmac_msg_s0 word_hmac_msg_s1 at *; omega)]
    · have hprev_eq := hprev hgt1
      have hprev_len : (hkdfExpandBlock384 prk info (blkIdx - 1)).length = 48 := by
        rw [← hprev_eq]; exact dmemUnmaskedBytes_length _ _ _ _
      apply list_eq_of_getD 0#8
      · simp [dmemUnmaskedBytes_length, hprev_len, hinfo_len_eq, hb1]; omega
      · intro i hi
        rw [dmemUnmaskedBytes_length] at hi
        simp only [hb1, ite_false] at hi ⊢
        rw [dmemUnmaskedBytes_getD _ _ _ _ i hi, hget_app, hget_app]
        simp only [List.length_append, hprev_len, hinfo_len_eq]
        by_cases h48 : i < 48
        · have h48a : i < 48 + infoLen := by omega
          simp only [h48, h48a, ite_true]
          rw [← hprev_eq, dmemUnmaskedBytes_getD _ _ _ _ i h48, dmemUnmaskedByte_word, dmemUnmaskedByte_word]
          have hd_eq := hdone9 (i / 4) (by omega)
          rw [hd_eq.1, hd_eq.2, hdm8, hdm7]
          have hokm0 : s6.dmem (word_okm_s0 + 12 * (blkIdx - 2) + i / 4) = s.dmem (word_okm_s0 + 12 * (blkIdx - 2) + i / 4) := by
            rw [hdm6_out _ (Or.inl (by unfold word_okm_s0 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_okm_s0 word_hmac_msg_s1; omega)),
                hdm5, hdm4_out _ (Or.inl (by unfold word_okm_s0 word_hmac_msg_s0; omega))]
          have hokm1 : s6.dmem (word_okm_s1 + 12 * (blkIdx - 2) + i / 4) = s.dmem (word_okm_s1 + 12 * (blkIdx - 2) + i / 4) := by
            rw [hdm6_out _ (Or.inl (by unfold word_okm_s1 word_hmac_msg_s0; omega)) (Or.inl (by unfold word_okm_s1 word_hmac_msg_s1; omega)),
                hdm5, hdm4_out _ (Or.inl (by unfold word_okm_s1 word_hmac_msg_s0; omega))]
          have hz6 : (((s6.dmem (word_hmac_msg_s0 + i / 4) ^^^ s6.dmem (word_hmac_msg_s1 + i / 4)) >>> ((i % 4) * 8)).truncate 8) = 0#8 := by
            have hb := hbytes6 i (by omega)
            rw [dmemUnmaskedByte_word] at hb
            rw [hb, hdm5, hdm4_in i (by omega)]
            dsimp only [dstOff]; simp [hb1, h48]
          have hcomm : ∀ a0 a1 b0 b1 : Word32, (a0 ^^^ b0) ^^^ (a1 ^^^ b1) = (a0 ^^^ a1) ^^^ (b0 ^^^ b1) :=
            fun a0 a1 b0 b1 => by bv_decide
          rw [hokm0, hokm1, hcomm, ← truncate8_shr_xor _ _ (i % 4) (by omega), hz6, BitVec.xor_zero]
        · simp only [h48, ite_false]
          rw [dmemUnmaskedByte_word,
              hdm9_out (word_hmac_msg_s0 + i / 4) (Or.inr (by omega)) (Or.inl (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)),
              hdm9_out (word_hmac_msg_s1 + i / 4) (Or.inr (by unfold word_hmac_msg_s0 word_hmac_msg_s1; omega)) (Or.inr (by omega)),
              hdm8, hdm7, ← dmemUnmaskedByte_word, hbytes6 i (by omega), hdm5,
              hdm4_in i (by omega)]
          dsimp only [dstOff]; simp only [hb1, ite_false, show ¬(i < 4 * 12) by omega, ite_false]
          by_cases hlt : i < 48 + infoLen
          · simp only [hlt, ite_true]
            rw [← hinfo_eq, dmemReadBytes_getD _ _ _ (i - 48) (by omega)]
          · have heq : i = 48 + infoLen := by omega
            simp [heq]

/-- One iteration of the 12-word OKM copy loop (pc 116..127, 12 insns). -/
private theorem expand384_copy_okm_step (o : Oracles) (s : State) (src0 src1 dst0 dst1 rem : Nat)
    (hs0 : 528 ≤ src0 ∧ src0 < 540) (hs1 : 624 ≤ src1 ∧ src1 < 636)
    (hd0 : 384 ≤ dst0 ∧ dst0 < 456) (hd1 : 456 ≤ dst1 ∧ dst1 < 528)
    (hrem : 1 ≤ rem) (hrem_hi : rem ≤ 12)
    (hpc : s.pc = 116) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 32 850)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * src0))
    (hx7 : s.gprs 7 = BitVec.ofNat 32 (4 * src1))
    (hx26 : s.gprs 26 = BitVec.ofNat 32 (4 * dst0))
    (hx27 : s.gprs 27 = BitVec.ofNat 32 (4 * dst1))
    (hx21 : s.gprs 21 = BitVec.ofNat 32 rem) :
    let s' := runN hkdf384Prog o 12 s
    s'.pc = (if rem > 1 then 116 else 128) ∧
    s'.halted = false ∧ s'.faulted = false ∧ s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    s'.dmem dst0 = s.dmem src0 ∧ s'.dmem dst1 = s.dmem src1 ∧
    (∀ w, w ≠ dst0 → w ≠ dst1 → s'.dmem w = s.dmem w) ∧
    s'.gprs 2 = BitVec.ofNat 32 (4 * (src0 + 1)) ∧
    s'.gprs 7 = BitVec.ofNat 32 (4 * (src1 + 1)) ∧
    s'.gprs 26 = BitVec.ofNat 32 (4 * (dst0 + 1)) ∧
    s'.gprs 27 = BitVec.ofNat 32 (4 * (dst1 + 1)) ∧
    s'.gprs 21 = BitVec.ofNat 32 (rem - 1) ∧
    (∀ r : RegIdx, r = 24 ∨ r = 25 → s'.gprs r = s.gprs r) := by
  dsimp only
  have ha_s0 : addrOffset (BitVec.ofNat 32 (4 * src0)) 0 / 4 = src0 := addrOffset_word_zero src0 (by omega)
  have ha_s1 : addrOffset (BitVec.ofNat 32 (4 * src1)) 0 / 4 = src1 := addrOffset_word_zero src1 (by omega)
  have ha_d0 : addrOffset (BitVec.ofNat 32 (4 * dst0)) 0 / 4 = dst0 := addrOffset_word_zero dst0 (by omega)
  have ha_d1 : addrOffset (BitVec.ofNat 32 (4 * dst1)) 0 / 4 = dst1 := addrOffset_word_zero dst1 (by omega)
  rw [show (12 : Nat) = 6 + 6 from rfl, runN_add (a := 6)]
  have h1 :
      let s1 := runN hkdf384Prog o 6 s
      s1.pc = 122 ∧ s1.halted = false ∧ s1.faulted = false ∧ s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = dmemWriteWord (dmemWriteWord s.dmem dst0 (s.dmem src0)) dst1 (s.dmem src1) ∧
      (∀ r : RegIdx, r ≠ 5 → r ≠ 6 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lw hh hf (by rw [hpc]; exact hkdf384Prog_116) (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_sw (hp := hkdf384Prog_117)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_118)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdf384Prog_119)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_sw (hp := hkdf384Prog_120)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_121)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun r h5 h6 => by simp [setX, h5, h6]⟩
    simp [setX, hx2, hx7, hx26, hx27, ha_s0, ha_s1, ha_d0, ha_d1, dmemWriteWord_ne _ dst0 src1 _ (by omega)]
  dsimp only at h1
  rcases (⟨runN hkdf384Prog o 6 s, rfl⟩ : ∃ x, runN hkdf384Prog o 6 s = x) with ⟨s1, hs1⟩
  rw [hs1] at h1 ⊢
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hg1⟩
  have hls1' : LoopEndOutside s1.loopStack 32 850 := hls1 ▸ hls
  rw [runN_succ, step_addi_reg hh1 hf1 (by rw [hpc1]; exact hkdf384Prog_122) (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls1' (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
  dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_123)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_124)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_125)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_126)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bne_zero (hp := hkdf384Prog_127)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1' (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  have hx21_1 : s1.gprs 21 = BitVec.ofNat 32 rem := by rw [hg1 21 (by decide) (by decide), hx21]
  have hx21' : BitVec.ofNat 32 rem + 0xffffffff#32 = BitVec.ofNat 32 (rem - 1) := bv32_ofNat_sub1_pos rem hrem
  refine ⟨?_, rfl, rfl, hcs1, hls1, ?_, ?_, ?_,
          by simp [setX, hg1 2 (by decide) (by decide), hx2, bv32_add_4],
          by simp [setX, hg1 7 (by decide) (by decide), hx7, bv32_add_4],
          by simp [setX, hg1 26 (by decide) (by decide), hx26, bv32_add_4],
          by simp [setX, hg1 27 (by decide) (by decide), hx27, bv32_add_4],
          by simp [setX, hx21_1, hx21'],
          fun r hr => by rcases hr with rfl | rfl <;> (simp [setX]; exact hg1 _ (by decide) (by decide))⟩
  · simp [setX, hx21_1, hx21']
    by_cases hgt : rem > 1
    · simp [hgt]; intro h; have hv := congrArg BitVec.toNat h; simp at hv; omega
    · simp [hgt, show rem - 1 = 0 by omega]
  · rw [hdm1, dmemWriteWord_ne _ dst1 dst0 _ (by omega), dmemWriteWord]; simp
  · rw [hdm1, dmemWriteWord]; simp
  · intro w hw0 hw1; rw [hdm1, dmemWriteWord_ne _ dst1 w _ hw1, dmemWriteWord_ne _ dst0 w _ hw0]

private theorem expand384_copy_okm_loop12 (o : Oracles) (s : State) (okm0 okm1 : Nat)
    (ho0 : 384 ≤ okm0 ∧ okm0 + 12 ≤ 456) (ho1 : 456 ≤ okm1 ∧ okm1 + 12 ≤ 528)
    (hpc : s.pc = 116) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 32 850)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * word_msg_s0))
    (hx7 : s.gprs 7 = BitVec.ofNat 32 (4 * word_msg_s1))
    (hx26 : s.gprs 26 = BitVec.ofNat 32 (4 * okm0))
    (hx27 : s.gprs 27 = BitVec.ofNat 32 (4 * okm1))
    (hx21 : s.gprs 21 = BitVec.ofNat 32 12) :
    let s' := runN hkdf384Prog o 144 s
    s'.pc = 128 ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
    dmemUnmaskedBytes s'.dmem okm0 okm1 48 = dmemUnmaskedBytes s.dmem word_msg_s0 word_msg_s1 48 ∧
    (∀ w, (w < okm0 ∨ okm0 + 12 ≤ w) → (w < okm1 ∨ okm1 + 12 ≤ w) → s'.dmem w = s.dmem w) ∧
    s'.gprs 26 = BitVec.ofNat 32 (4 * (okm0 + 12)) ∧
    s'.gprs 27 = BitVec.ofNat 32 (4 * (okm1 + 12)) ∧
    (∀ r : RegIdx, r = 24 ∨ r = 25 → s'.gprs r = s.gprs r) := by
  have hgen : ∀ k, k ≤ 12 →
      let sk := runN hkdf384Prog o (12 * k) s
      sk.pc = (if k < 12 then 116 else 128) ∧
      sk.halted = false ∧ sk.faulted = false ∧ sk.callStack = s.callStack ∧ sk.loopStack = s.loopStack ∧
      (∀ t, t < k → sk.dmem (okm0 + t) = s.dmem (word_msg_s0 + t) ∧
                    sk.dmem (okm1 + t) = s.dmem (word_msg_s1 + t)) ∧
      (∀ w, (w < okm0 ∨ okm0 + k ≤ w) → (w < okm1 ∨ okm1 + k ≤ w) → sk.dmem w = s.dmem w) ∧
      sk.gprs 2 = BitVec.ofNat 32 (4 * (word_msg_s0 + k)) ∧
      sk.gprs 7 = BitVec.ofNat 32 (4 * (word_msg_s1 + k)) ∧
      sk.gprs 26 = BitVec.ofNat 32 (4 * (okm0 + k)) ∧
      sk.gprs 27 = BitVec.ofNat 32 (4 * (okm1 + k)) ∧
      sk.gprs 21 = BitVec.ofNat 32 (12 - k) ∧
      (∀ r : RegIdx, r = 24 ∨ r = 25 → sk.gprs r = s.gprs r) := by
    intro k
    induction k with
    | zero =>
      intro _; dsimp only; rw [Nat.mul_zero, runN_zero]
      exact ⟨hpc, hh, hf, rfl, rfl, fun _ ht => by omega, fun _ _ _ => rfl,
             by simpa using hx2, by simpa using hx7, by simpa using hx26, by simpa using hx27, hx21, fun _ _ => rfl⟩
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hk12 : k < 12 := by omega
      simp only [hk12, ite_true] at hprev
      dsimp only
      rw [show 12 * (k + 1) = 12 * k + 12 by omega, runN_add (a := 12 * k)]
      rcases (⟨runN hkdf384Prog o (12 * k) s, rfl⟩ : ∃ x, runN hkdf384Prog o (12 * k) s = x) with ⟨sA, hsA⟩
      rw [hsA] at hprev ⊢
      rcases hprev with ⟨pcA, hhA, hfA, csA, lsA, hdoneA, hdA, x2A, x7A, x26A, x27A, x21A, gpA⟩
      have hstep := expand384_copy_okm_step o sA (word_msg_s0 + k) (word_msg_s1 + k) (okm0 + k) (okm1 + k) (12 - k)
        (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega) (by omega) (by omega)
        (by omega) (by omega) pcA hhA hfA (lsA ▸ hls) x2A x7A x26A x27A x21A
      dsimp only at hstep
      rcases (⟨runN hkdf384Prog o 12 sA, rfl⟩ : ∃ x, runN hkdf384Prog o 12 sA = x) with ⟨sB, hsB⟩
      rw [hsB] at hstep ⊢
      rcases hstep with ⟨pcB, hhB, hfB, csB, lsB, hd0B, hd1B, hdB, x2B, x7B, x26B, x27B, x21B, gpB⟩
      have hiff : (12 - k > 1) ↔ (k + 1 < 12) := by omega
      refine ⟨?_, hhB, hfB, csB.trans csA, lsB.trans lsA, ?_, ?_,
              by rw [x2B, show word_msg_s0 + k + 1 = word_msg_s0 + (k + 1) by omega],
              by rw [x7B, show word_msg_s1 + k + 1 = word_msg_s1 + (k + 1) by omega],
              by rw [x26B, show okm0 + k + 1 = okm0 + (k + 1) by omega],
              by rw [x27B, show okm1 + k + 1 = okm1 + (k + 1) by omega],
              by rw [x21B, show 12 - k - 1 = 12 - (k + 1) by omega],
              fun r hr => by rw [gpB r hr, gpA r hr]⟩
      · by_cases h1 : k + 1 < 12
        · rw [pcB, show (if 12 - k > 1 then 116 else 128) = 116 by simp [hiff.mpr h1], show (if k + 1 < 12 then 116 else 128) = 116 by simp [h1]]
        · rw [pcB, show (if 12 - k > 1 then 116 else 128) = 128 by simp [mt hiff.mp h1], show (if k + 1 < 12 then 116 else 128) = 128 by simp [h1]]
      · intro t ht
        by_cases hlt : t < k
        · rw [hdB _ (by omega) (by omega), hdB _ (by omega) (by omega)]; exact hdoneA t hlt
        · have htk : t = k := by omega
          subst htk
          rw [hd0B, hd1B,
              hdA (word_msg_s0 + t) (Or.inr (by unfold word_msg_s0; omega)) (Or.inr (by unfold word_msg_s0; omega)),
              hdA (word_msg_s1 + t) (Or.inr (by unfold word_msg_s1; omega)) (Or.inr (by unfold word_msg_s1; omega))]
          exact ⟨rfl, rfl⟩
      · intro w hw0 hw1; rw [hdB w (by omega) (by omega), hdA w (by omega) (by omega)]
  have h12 := hgen 12 (Nat.le_refl _)
  simp only [Nat.reduceMul, show ¬(12 < 12) by omega, ite_false] at h12
  rcases h12 with ⟨pc12, hh12, hf12, cs12, ls12, hdone12, hd12, _, _, x26_12, x27_12, _, gp12⟩
  refine ⟨pc12, hh12, hf12, cs12, ls12, ?_, hd12, x26_12, x27_12, gp12⟩
  unfold dmemUnmaskedBytes
  apply List.map_congr_left
  intro i hi; rw [List.mem_range] at hi
  rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word]
  have hd := hdone12 (i / 4) (by omega)
  rw [hd.1, hd.2]

/-- Complete specification of one Expand block iteration (pc 40..130). -/
private theorem expand384_one_block (o : Oracles) (s : State)
    (prk info : List Byte) (infoLen blkIdx remBlocks : Nat)
    (hprk_len : prk.length = 48)
    (hilen : infoLen ≤ 86) (hblk_lo : 1 ≤ blkIdx) (hblk_hi : blkIdx ≤ 6)
    (hrem_lo : 1 ≤ remBlocks) (hrem_hi : blkIdx + remBlocks - 1 ≤ 6)
    (hdata : DataIntact384 s.dmem)
    (hpc : s.pc = 40) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 32 850)
    (hprk_eq : dmemUnmaskedBytes s.dmem word_prk_s0 word_prk_s1 48 = prk)
    (hprk_zero : ∀ i, 48 ≤ i → i < 64 → dmemUnmaskedByte s.dmem word_prk_s0 word_prk_s1 i = 0#8)
    (hinfo_eq : dmemReadBytes s.dmem (4 * word_info) infoLen = info)
    (hinfo_len : s.dmem word_info_len = BitVec.ofNat 32 infoLen)
    (hprev : blkIdx > 1 →
      dmemUnmaskedBytes s.dmem (word_okm_s0 + 12 * (blkIdx - 2)) (word_okm_s1 + 12 * (blkIdx - 2)) 48 =
        hkdfExpandBlock384 prk info (blkIdx - 1))
    (hx24 : s.gprs 24 = BitVec.ofNat 32 blkIdx)
    (hx25 : s.gprs 25 = BitVec.ofNat 32 remBlocks)
    (hx26 : s.gprs 26 = BitVec.ofNat 32 (4 * (word_okm_s0 + 12 * (blkIdx - 1))))
    (hx27 : s.gprs 27 = BitVec.ofNat 32 (4 * (word_okm_s1 + 12 * (blkIdx - 1)))) :
    ∃ n : Nat,
      let s' := runN hkdf384Prog o n s
      s'.pc = (if remBlocks > 1 then 40 else 131) ∧
      s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
      DataIntact384 s'.dmem ∧
      dmemUnmaskedBytes s'.dmem (word_okm_s0 + 12 * (blkIdx - 1)) (word_okm_s1 + 12 * (blkIdx - 1)) 48 =
        hkdfExpandBlock384 prk info blkIdx ∧
      (∀ w, (w < word_okm_s0 + 12 * (blkIdx - 1) ∨ word_okm_s0 + 12 * blkIdx ≤ w) →
            (w < word_okm_s1 + 12 * (blkIdx - 1) ∨ word_okm_s1 + 12 * blkIdx ≤ w) →
            (w < word_msg_s0 ∨ 752 ≤ w) →
            (w < word_hmac_msg_s0 ∨ word_hmac_msg_s1 + 40 ≤ w) → s'.dmem w = s.dmem w) ∧
      s'.gprs 24 = BitVec.ofNat 32 (blkIdx + 1) ∧
      s'.gprs 25 = BitVec.ofNat 32 (remBlocks - 1) ∧
      s'.gprs 26 = BitVec.ofNat 32 (4 * (word_okm_s0 + 12 * blkIdx)) ∧
      s'.gprs 27 = BitVec.ofNat 32 (4 * (word_okm_s1 + 12 * blkIdx)) := by
  -- Prep Phase (pc 40..97 -> 98)
  have hP := expand384_prep_msg o s prk info infoLen blkIdx remBlocks hprk_len hilen hblk_lo hblk_hi hrem_lo
    hpc hh hf hls hinfo_eq hinfo_len hprev hx24 hx25 hx26 hx27
  rcases hP with ⟨nP, hP⟩
  dsimp only at hP
  rcases (⟨runN hkdf384Prog o nP s, rfl⟩ : ∃ x, runN hkdf384Prog o nP s = x) with ⟨sP, hsP⟩
  rw [hsP] at hP
  rcases hP with ⟨hpcP, hhP, hfP, hcsP, hlsP, hdmP_out, hmsgP, hx14P, hx24P, hx25P, hx26P, hx27P⟩
  let msgLen := (if blkIdx = 1 then 0 else 48) + infoLen + 1
  have hdataP : DataIntact384 sP.dmem := fun i hi => by
    rw [hdmP_out i (Or.inl (by unfold word_hmac_msg_s0; omega))]; exact hdata i hi
  have hprk_P : dmemUnmaskedBytes sP.dmem word_prk_s0 word_prk_s1 48 = prk := by
    rw [← hprk_eq]; unfold dmemUnmaskedBytes; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word,
        hdmP_out _ (Or.inl (by unfold word_prk_s0 word_hmac_msg_s0; omega)),
        hdmP_out _ (Or.inl (by unfold word_prk_s1 word_hmac_msg_s0; omega))]
  have hprk_zeroP : ∀ i, 48 ≤ i → i < 64 → dmemUnmaskedByte sP.dmem word_prk_s0 word_prk_s1 i = 0#8 := by
    intro i hlo hhi
    rw [dmemUnmaskedByte_word,
        hdmP_out _ (Or.inl (by unfold word_prk_s0 word_hmac_msg_s0; omega)),
        hdmP_out _ (Or.inl (by unfold word_prk_s1 word_hmac_msg_s0; omega)), ← dmemUnmaskedByte_word]
    exact hprk_zero i hlo hhi
  -- 98..100 (3 insns) -> prepare_prk_key_block_384(ipad) (76 insns)
  have hlsP' : LoopEndOutside sP.loopStack 32 850 := hlsP ▸ hls
  have h98 :
      let s1 := runN hkdf384Prog o 3 sP
      s1.pc = pc_prepare_prk_key_block_384 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 101 :: s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = sP.dmem ∧
      s1.gprs 12 = BitVec.ofNat 32 (4 * word_ipad_const) ∧
      (∀ r : RegIdx, r ∈ [14, 24, 25, 26, 27] → s1.gprs r = sP.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhP hfP (by rw [hpcP]; exact hkdf384Prog_98) (by decide) (by decide)
          (loopEndNe_of_outside hlsP' (by rw [hpcP]; decide) (by rw [hpcP]; decide))]
    dsimp only [advanceMai]; rw [hpcP]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_99)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsP' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_100)]
    · rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcsP], hlsP, rfl, by simp [setX]; decide, ?_⟩
      intro r hr; have hne : r ≠ 12 := by intro h; subst h; simp at hr
      simp [setX, hne]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hlsP' (by decide) (by decide)
  dsimp only at h98
  rcases (⟨runN hkdf384Prog o 3 sP, rfl⟩ : ∃ x, runN hkdf384Prog o 3 sP = x) with ⟨s98, hs98⟩
  rw [hs98] at h98
  rcases h98 with ⟨hpc98, hh98, hf98, hcs98, hls98, hdm98, hx12_98, hg98⟩
  have hPI := prepare_prk_key_block_384_spec o s98 word_ipad_const 101 s.callStack (by decide)
    hpc98 hh98 hf98 hcs98 (by decide) (by rw [hls98]; exact loopEndOutside_mono hls (by decide) (by decide)) hx12_98
  dsimp only at hPI
  rcases (⟨runN hkdf384Prog o 76 s98, rfl⟩ : ∃ x, runN hkdf384Prog o 76 s98 = x) with ⟨sPI, hsPI⟩
  rw [hsPI] at hPI
  rcases hPI with ⟨hpcPI, hhPI, hfPI, hcsPI, hlsPI, hxorPI0, hxorPI1, hxorPI2, hxorPI3, hdmPI, hgPI⟩
  -- 101 (1 insn) -> hmac_sha384_inner
  have h101 :
      let s1 := runN hkdf384Prog o 1 sPI
      s1.pc = pc_hmac_sha384_inner ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 102 :: s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = sPI.dmem ∧
      s1.gprs = sPI.gprs := by
    dsimp only
    rw [runN_succ, step_jal_call hhPI hfPI (by rw [hpcPI]; exact hkdf384Prog_101) (by rw [hpcPI]; decide)
          (loopEndNe_of_outside (by rw [hlsPI, hls98]; exact hls) (by rw [hpcPI]; decide) (by rw [hpcPI]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]; rw [hpcPI, hcsPI]
    exact ⟨rfl, rfl, rfl, rfl, by rw [hlsPI, hls98], rfl, rfl⟩
  dsimp only at h101
  rcases (⟨runN hkdf384Prog o 1 sPI, rfl⟩ : ∃ x, runN hkdf384Prog o 1 sPI = x) with ⟨s101, hs101⟩
  rw [hs101] at h101
  rcases h101 with ⟨hpc101, hh101, hf101, hcs101, hls101, hdm101, hg101⟩
  let ipadKB := xorByteList (padKey128 prk) 0x36#8
  have hipadKB_len : ipadKB.length = 128 := by simp [ipadKB, xorByteList384_length, padKey128_of_len48 _ hprk_len, hprk_len]
  have hdata101 : DataIntact384 s101.dmem := fun i hi => by
    rw [hdm101, hdmPI i (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm98]; exact hdataP i hi
  have hkbI : ∀ i, i < 128 → dmemUnmaskedByte s101.dmem word_msg_s0 word_msg_s1 i = ipadKB.getD i 0#8 := by
    intro i hi
    have h := prk384_keyBlock_ipad s101.dmem sP.dmem hdataP hprk_zeroP
      (by rw [hdm101, hxorPI0, hdm98]) (by rw [hdm101, hxorPI1, hdm98])
      (by rw [hdm101, hxorPI2, hdm98]) (by rw [hdm101, hxorPI3, hdm98]) i hi
    rw [hprk_P] at h; exact h
  have hx14_101 : s101.gprs 14 = BitVec.ofNat 32 msgLen := by
    rw [hg101, hgPI 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hg98 14 (by decide), hx14P]
  have hIn := hmac_sha384_inner_spec o s101 ipadKB msgLen 102 s.callStack hipadKB_len
    (by dsimp only [msgLen]; split <;> omega) hdata101 hpc101 hh101 hf101 hcs101 (by decide)
    (by rw [hls101]; exact loopEndOutside_mono hls (by decide) (by decide)) hx14_101 hkbI
  rcases hIn with ⟨nIn, hIn⟩
  dsimp only at hIn
  rcases (⟨runN hkdf384Prog o nIn s101, rfl⟩ : ∃ x, runN hkdf384Prog o nIn s101 = x) with ⟨sIn, hsIn⟩
  rw [hsIn] at hIn
  rcases hIn with ⟨hpcIn, hhIn, hfIn, hcsIn, hlsIn, hdataIn, hefghIn, habcdIn, hdmIn, hgIn⟩
  have hmsg101_eq : dmemUnmaskedBytes s101.dmem word_hmac_msg_s0 word_hmac_msg_s1 msgLen =
      hkdfExpandBlock384 prk info (blkIdx - 1) ++ info ++ [BitVec.ofNat 8 blkIdx] := by
    rw [← hmsgP]; unfold dmemUnmaskedBytes; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word, hdm101,
        hdmPI _ (Or.inr (by unfold word_msg_s0 word_hmac_msg_s0; omega)) (Or.inr (by unfold word_msg_s1 word_hmac_msg_s0; omega)),
        hdmPI _ (Or.inr (by unfold word_msg_s0 word_hmac_msg_s1; omega)) (Or.inr (by unfold word_msg_s1 word_hmac_msg_s1; omega)), hdm98]
  rw [hmsg101_eq] at hefghIn habcdIn
  -- 102..104 (3 insns) -> prepare_prk_key_block_384(opad) (76 insns)
  have hlsIn' : LoopEndOutside sIn.loopStack 32 850 := by rw [hlsIn, hls101]; exact hls
  have h102 :
      let s1 := runN hkdf384Prog o 3 sIn
      s1.pc = pc_prepare_prk_key_block_384 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 105 :: s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = sIn.dmem ∧
      s1.gprs 12 = BitVec.ofNat 32 (4 * word_opad_const) ∧
      (∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 → s1.gprs r = sIn.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhIn hfIn (by rw [hpcIn]; exact hkdf384Prog_102) (by decide) (by decide)
          (loopEndNe_of_outside hlsIn' (by rw [hpcIn]; decide) (by rw [hpcIn]; decide))]
    dsimp only [advanceMai]; rw [hpcIn]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_103)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsIn' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_104)]
    · rw [runN_zero]; dsimp only [advanceMai]
      exact ⟨rfl, rfl, rfl, by rw [hcsIn], by rw [hlsIn, hls101], rfl, by simp [setX]; decide,
             fun r hr => by rcases hr with rfl | rfl | rfl | rfl <;> simp [setX]⟩
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hlsIn' (by decide) (by decide)
  dsimp only at h102
  rcases (⟨runN hkdf384Prog o 3 sIn, rfl⟩ : ∃ x, runN hkdf384Prog o 3 sIn = x) with ⟨s102, hs102⟩
  rw [hs102] at h102
  rcases h102 with ⟨hpc102, hh102, hf102, hcs102, hls102, hdm102, hx12_102, hg102⟩
  have hPO := prepare_prk_key_block_384_spec o s102 word_opad_const 105 s.callStack (by decide)
    hpc102 hh102 hf102 hcs102 (by decide) (by rw [hls102]; exact loopEndOutside_mono hls (by decide) (by decide)) hx12_102
  dsimp only at hPO
  rcases (⟨runN hkdf384Prog o 76 s102, rfl⟩ : ∃ x, runN hkdf384Prog o 76 s102 = x) with ⟨sPO, hsPO⟩
  rw [hsPO] at hPO
  rcases hPO with ⟨hpcPO, hhPO, hfPO, hcsPO, hlsPO, hxorPO0, hxorPO1, hxorPO2, hxorPO3, hdmPO, hgPO⟩
  -- 105 (1 insn) -> hmac_sha384_outer
  have h105 :
      let s1 := runN hkdf384Prog o 1 sPO
      s1.pc = pc_hmac_sha384_outer ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 106 :: s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = sPO.dmem ∧
      s1.gprs = sPO.gprs := by
    dsimp only
    rw [runN_succ, step_jal_call hhPO hfPO (by rw [hpcPO]; exact hkdf384Prog_105) (by rw [hpcPO]; decide)
          (loopEndNe_of_outside (by rw [hlsPO, hls102]; exact hls) (by rw [hpcPO]; decide) (by rw [hpcPO]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]; rw [hpcPO, hcsPO]
    exact ⟨rfl, rfl, rfl, rfl, by rw [hlsPO, hls102], rfl, rfl⟩
  dsimp only at h105
  rcases (⟨runN hkdf384Prog o 1 sPO, rfl⟩ : ∃ x, runN hkdf384Prog o 1 sPO = x) with ⟨s105, hs105⟩
  rw [hs105] at h105
  rcases h105 with ⟨hpc105, hh105, hf105, hcs105, hls105, hdm105, hg105⟩
  let opadKB := xorByteList (padKey128 prk) 0x5c#8
  have hopadKB_len : opadKB.length = 128 := by simp [opadKB, xorByteList384_length, padKey128_of_len48 _ hprk_len, hprk_len]
  have hdata105 : DataIntact384 s105.dmem := fun i hi => by
    rw [hdm105, hdmPO i (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm102]
    exact hdataIn i hi
  have hprk_In : dmemUnmaskedBytes sIn.dmem word_prk_s0 word_prk_s1 48 = prk := by
    rw [← hprk_P]; unfold dmemUnmaskedBytes; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word,
        hdmIn _ (Or.inl (by unfold word_prk_s0; omega)), hdmIn _ (Or.inl (by unfold word_prk_s1; omega)),
        hdm101, hdmPI _ (Or.inl (by unfold word_prk_s0 word_msg_s0; omega)) (Or.inl (by unfold word_prk_s0 word_msg_s1; omega)),
        hdmPI _ (Or.inl (by unfold word_prk_s1 word_msg_s0; omega)) (Or.inl (by unfold word_prk_s1 word_msg_s1; omega)), hdm98]
  have hprk_zeroIn : ∀ i, 48 ≤ i → i < 64 → dmemUnmaskedByte sIn.dmem word_prk_s0 word_prk_s1 i = 0#8 := by
    intro i hlo hhi
    rw [dmemUnmaskedByte_word,
        hdmIn _ (Or.inl (by unfold word_prk_s0; omega)), hdmIn _ (Or.inl (by unfold word_prk_s1; omega)),
        hdm101, hdmPI _ (Or.inl (by unfold word_prk_s0 word_msg_s0; omega)) (Or.inl (by unfold word_prk_s0 word_msg_s1; omega)),
        hdmPI _ (Or.inl (by unfold word_prk_s1 word_msg_s0; omega)) (Or.inl (by unfold word_prk_s1 word_msg_s1; omega)),
        hdm98, ← dmemUnmaskedByte_word]
    exact hprk_zeroP i hlo hhi
  have hkbO : ∀ i, i < 128 → dmemUnmaskedByte s105.dmem word_msg_s0 word_msg_s1 i = opadKB.getD i 0#8 := by
    intro i hi
    have h := prk384_keyBlock_opad s105.dmem sIn.dmem hdataIn hprk_zeroIn
      (by rw [hdm105, hxorPO0, hdm102]) (by rw [hdm105, hxorPO1, hdm102])
      (by rw [hdm105, hxorPO2, hdm102]) (by rw [hdm105, hxorPO3, hdm102]) i hi
    rw [hprk_In] at h; exact h
  let innerMsg := hkdfExpandBlock384 prk info (blkIdx - 1) ++ info ++ [BitVec.ofNat 8 blkIdx]
  let innerSt := sha384Blocks initSha384State (sha384Pad (ipadKB ++ innerMsg)) ((sha384Pad (ipadKB ++ innerMsg)).length / 128)
  have hefgh105 : dmemReadWdr s105.dmem word_state_s0 ^^^ dmemReadWdr s105.dmem word_state_s1 = packSha384Efgh innerSt := by
    have p0 : dmemReadWdr s105.dmem word_state_s0 = dmemReadWdr sIn.dmem word_state_s0 :=
      dmemReadWdr_congr _ (fun k hk => by rw [hdm105, hdmPO _ (Or.inr (by unfold word_state_s0 word_msg_s0; omega)) (Or.inr (by unfold word_state_s0 word_msg_s1; omega)), hdm102])
    have p1 : dmemReadWdr s105.dmem word_state_s1 = dmemReadWdr sIn.dmem word_state_s1 :=
      dmemReadWdr_congr _ (fun k hk => by rw [hdm105, hdmPO _ (Or.inr (by unfold word_state_s1 word_msg_s0; omega)) (Or.inr (by unfold word_state_s1 word_msg_s1; omega)), hdm102])
    rw [p0, p1]; exact hefghIn
  have habcd105 : dmemReadWdr s105.dmem (word_state_s0 + 8) ^^^ dmemReadWdr s105.dmem (word_state_s1 + 8) = packSha384Abcd innerSt := by
    have p0 : dmemReadWdr s105.dmem (word_state_s0 + 8) = dmemReadWdr sIn.dmem (word_state_s0 + 8) :=
      dmemReadWdr_congr _ (fun k hk => by rw [hdm105, hdmPO _ (Or.inr (by unfold word_state_s0 word_msg_s0; omega)) (Or.inr (by unfold word_state_s0 word_msg_s1; omega)), hdm102])
    have p1 : dmemReadWdr s105.dmem (word_state_s1 + 8) = dmemReadWdr sIn.dmem (word_state_s1 + 8) :=
      dmemReadWdr_congr _ (fun k hk => by rw [hdm105, hdmPO _ (Or.inr (by unfold word_state_s1 word_msg_s0; omega)) (Or.inr (by unfold word_state_s1 word_msg_s1; omega)), hdm102])
    rw [p0, p1]; exact habcdIn
  have hOut := hmac_sha384_outer_spec o s105 opadKB innerSt 106 s.callStack hopadKB_len hdata105
    hpc105 hh105 hf105 hcs105 (by decide) (by rw [hls105]; exact loopEndOutside_mono hls (by decide) (by decide))
    hkbO hefgh105 habcd105
  rcases hOut with ⟨nOut, hOut⟩
  dsimp only at hOut
  rcases (⟨runN hkdf384Prog o nOut s105, rfl⟩ : ∃ x, runN hkdf384Prog o nOut s105 = x) with ⟨sOut, hsOut⟩
  rw [hsOut] at hOut
  rcases hOut with ⟨hpcOut, hhOut, hfOut, hcsOut, hlsOut, hdataOut, hefghOut, habcdOut, hdmOut, hgOut⟩
  -- 106..110 (5 insns) -> state_to_be_masked_sha384(msg_s0, msg_s1) (170 insns)
  have hlsOut' : LoopEndOutside sOut.loopStack 32 850 := by rw [hlsOut, hls105]; exact hls
  have h106 :
      let s1 := runN hkdf384Prog o 5 sOut
      s1.pc = pc_state_to_be_masked_sha384 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 111 :: s.callStack ∧ s1.loopStack = s.loopStack ∧ s1.dmem = sOut.dmem ∧
      s1.gprs 12 = BitVec.ofNat 32 (4 * word_msg_s0) ∧
      s1.gprs 13 = BitVec.ofNat 32 (4 * word_msg_s1) ∧
      (∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 → s1.gprs r = sOut.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhOut hfOut (by rw [hpcOut]; exact hkdf384Prog_106) (by decide) (by decide)
          (loopEndNe_of_outside hlsOut' (by rw [hpcOut]; decide) (by rw [hpcOut]; decide))]
    dsimp only [advanceMai]; rw [hpcOut]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_107)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsOut' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_108)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsOut' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_109)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsOut' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_110)]
    · rw [runN_zero]; dsimp only [advanceMai]
      exact ⟨rfl, rfl, rfl, by rw [hcsOut], by rw [hlsOut, hls105], rfl,
             by simp [setX]; decide, by simp [setX]; decide,
             fun r hr => by rcases hr with rfl | rfl | rfl | rfl <;> simp [setX]⟩
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hlsOut' (by decide) (by decide)
  dsimp only at h106
  rcases (⟨runN hkdf384Prog o 5 sOut, rfl⟩ : ∃ x, runN hkdf384Prog o 5 sOut = x) with ⟨s106, hs106⟩
  rw [hs106] at h106
  rcases h106 with ⟨hpc106, hh106, hf106, hcs106, hls106, hdm106, hx12_106, hx13_106, hg106⟩
  let outerSt := sha384Blocks initSha384State (sha384Pad (opadKB ++ sha384StateToBeBytes innerSt)) 2
  have hBE := state_to_be_masked_sha384_spec o s106 word_msg_s0 word_msg_s1 111 s.callStack outerSt
    (by decide) (by decide) (Or.inl (by decide)) hpc106 hh106 hf106 hcs106 (by decide)
    (by rw [hls106]; exact loopEndOutside_mono hls (by decide) (by decide))
    (hdm106 ▸ hdataOut) hx12_106 hx13_106 (hdm106 ▸ hefghOut) (hdm106 ▸ habcdOut)
  dsimp only at hBE
  rcases (⟨runN hkdf384Prog o 170 s106, rfl⟩ : ∃ x, runN hkdf384Prog o 170 s106 = x) with ⟨sBE, hsBE⟩
  rw [hsBE] at hBE
  rcases hBE with ⟨hpcBE, hhBE, hfBE, hcsBE, hlsBE, hbe0_BE, hbe1_BE, hdmBE_out, hgBE⟩
  have hbytesBE := (dmemUnmaskedBytes_of_state_to_be_384 sBE.dmem word_msg_s0 word_msg_s1 outerSt hbe0_BE hbe1_BE).1
  -- Track preserved GPRs x24..x27 into sBE
  have hgp_BE : ∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 → sBE.gprs r = sP.gprs r := by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      rw [hgBE _ (by decide) (by decide), hg106 _ (by simp), hgOut _ (by simp), hg105,
          hgPO _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hg102 _ (by simp), hgIn _ (by simp), hg101,
          hgPI _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hg98 _ (by decide)]
  -- 111..115 (5 insns) + copy_okm_loop12 (144 insns) + 128..130 (3 insns)
  have hlsBE' : LoopEndOutside sBE.loopStack 32 850 := by rw [hlsBE, hls106]; exact hls
  have h111 :
      let s1 := runN hkdf384Prog o 5 sBE
      s1.pc = 116 ∧ s1.halted = false ∧ s1.faulted = false ∧ s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = sBE.dmem ∧
      s1.gprs 2 = BitVec.ofNat 32 (4 * word_msg_s0) ∧
      s1.gprs 7 = BitVec.ofNat 32 (4 * word_msg_s1) ∧
      s1.gprs 21 = BitVec.ofNat 32 12 ∧
      (∀ r : RegIdx, r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 → s1.gprs r = sP.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhBE hfBE (by rw [hpcBE]; exact hkdf384Prog_111) (by decide) (by decide)
          (loopEndNe_of_outside hlsBE' (by rw [hpcBE]; decide) (by rw [hpcBE]; decide))]
    dsimp only [advanceMai]; rw [hpcBE]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_112)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsBE' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_113)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsBE' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_114)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsBE' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_115)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsBE' (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, hcsBE, by rw [hlsBE, hls106], rfl,
           by simp [setX]; decide, by simp [setX]; decide, by simp [setX],
           fun r hr => by rcases hr with rfl | rfl | rfl | rfl <;> (simp [setX]; exact hgp_BE _ (by simp))⟩
  dsimp only at h111
  rcases (⟨runN hkdf384Prog o 5 sBE, rfl⟩ : ∃ x, runN hkdf384Prog o 5 sBE = x) with ⟨s111, hs111⟩
  rw [hs111] at h111
  rcases h111 with ⟨hpc111, hh111, hf111, hcs111, hls111, hdm111, hx2_111, hx7_111, hx21_111, hg111⟩
  have hCopy := expand384_copy_okm_loop12 o s111 (word_okm_s0 + 12 * (blkIdx - 1)) (word_okm_s1 + 12 * (blkIdx - 1))
    (by unfold word_okm_s0; omega) (by unfold word_okm_s1; omega)
    hpc111 hh111 hf111 (hls111 ▸ hls) hx2_111 hx7_111
    (by rw [hg111 26 (by simp), hx26P]) (by rw [hg111 27 (by simp), hx27P]) hx21_111
  dsimp only at hCopy
  rcases (⟨runN hkdf384Prog o 144 s111, rfl⟩ : ∃ x, runN hkdf384Prog o 144 s111 = x) with ⟨sC, hsC⟩
  rw [hsC] at hCopy
  rcases hCopy with ⟨hpcC, hhC, hfC, hcsC, hlsC, hbytesC, hdmC_out, hx26C, hx27C, hgC⟩
  -- 128..130 (3 insns): x24 += 1, x25 -= 1, bne x25, x0, 40
  have hlsC' : LoopEndOutside sC.loopStack 32 850 := by rw [hlsC, hls111]; exact hls
  refine ⟨nP + 3 + 76 + 1 + nIn + 3 + 76 + 1 + nOut + 5 + 170 + 5 + 144 + 3, ?_⟩
  dsimp only
  rw [runN_add (a := nP + 3 + 76 + 1 + nIn + 3 + 76 + 1 + nOut + 5 + 170 + 5 + 144),
      runN_add (a := nP + 3 + 76 + 1 + nIn + 3 + 76 + 1 + nOut + 5 + 170 + 5),
      runN_add (a := nP + 3 + 76 + 1 + nIn + 3 + 76 + 1 + nOut + 5 + 170),
      runN_add (a := nP + 3 + 76 + 1 + nIn + 3 + 76 + 1 + nOut + 5),
      runN_add (a := nP + 3 + 76 + 1 + nIn + 3 + 76 + 1 + nOut),
      runN_add (a := nP + 3 + 76 + 1 + nIn + 3 + 76 + 1),
      runN_add (a := nP + 3 + 76 + 1 + nIn + 3 + 76),
      runN_add (a := nP + 3 + 76 + 1 + nIn + 3),
      runN_add (a := nP + 3 + 76 + 1 + nIn),
      runN_add (a := nP + 3 + 76 + 1),
      runN_add (a := nP + 3 + 76),
      runN_add (a := nP + 3),
      runN_add (a := nP),
      hsP, hs98, hsPI, hs101, hsIn, hs102, hsPO, hs105, hsOut, hs106, hsBE, hs111, hsC]
  rw [runN_succ, step_addi_reg hhC hfC (by rw [hpcC]; exact hkdf384Prog_128) (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hlsC' (by rw [hpcC]; decide) (by rw [hpcC]; decide))]
  dsimp only [advanceMai]; rw [hpcC]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_129)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsC' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bne_zero (hp := hkdf384Prog_130)]
  rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hlsC' (by decide) (by decide))
  rw [runN_zero]; dsimp only [advanceMai]
  have hx24_C : sC.gprs 24 = BitVec.ofNat 32 blkIdx := by rw [hgC 24 (Or.inl rfl), hg111 24 (by simp), hx24P]
  have hx25_C : sC.gprs 25 = BitVec.ofNat 32 remBlocks := by rw [hgC 25 (Or.inr rfl), hg111 25 (by simp), hx25P]
  have hx25' : BitVec.ofNat 32 remBlocks + 0xffffffff#32 = BitVec.ofNat 32 (remBlocks - 1) := bv32_ofNat_sub1_pos remBlocks hrem_lo
  have hblk_eq : hkdfExpandBlock384 prk info blkIdx = hmacSha384 prk innerMsg := by
    obtain ⟨m, rfl⟩ : ∃ m, blkIdx = m + 1 := ⟨blkIdx - 1, by omega⟩
    rfl
  refine ⟨?_, rfl, rfl, hcsC.trans hcs111, hlsC.trans hls111, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [setX, hx25_C, hx25']
    by_cases hgt : remBlocks > 1
    · simp [hgt]; intro h; have hv := congrArg BitVec.toNat h; simp at hv; omega
    · simp [hgt, show remBlocks - 1 = 0 by omega]
  · exact fun i hi => by
      rw [hdmC_out i (Or.inl (by unfold word_okm_s0; omega)) (Or.inl (by unfold word_okm_s1; omega)), hdm111,
          hdmBE_out i (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm106]
      exact hdataOut i hi
  · rw [hbytesC, hdm111, hbytesBE, hblk_eq]
    exact sha384_outer_eq_hmac prk innerMsg (Or.inr hprk_len)
  · intro w ho0 ho1 hmsg hhmac
    rw [hdmC_out w (by omega) (by omega), hdm111,
        hdmBE_out w (by unfold word_msg_s0 at *; omega) (by unfold word_msg_s0 word_msg_s1 at *; omega), hdm106,
        hdmOut w (by unfold word_msg_s0 at *; omega), hdm105,
        hdmPO w (by unfold word_msg_s0 at *; omega) (by unfold word_msg_s0 word_msg_s1 at *; omega), hdm102,
        hdmIn w (by unfold word_msg_s0 at *; omega), hdm101,
        hdmPI w (by unfold word_msg_s0 at *; omega) (by unfold word_msg_s0 word_msg_s1 at *; omega), hdm98,
        hdmP_out w hhmac]
  · simp [setX, hx24_C, ← BitVec.ofNat_add]
  · simp [setX, hx25_C, hx25']
  · simp [setX, hx26C, show word_okm_s0 + 12 * (blkIdx - 1) + 12 = word_okm_s0 + 12 * blkIdx by omega]
  · simp [setX, hx27C, show word_okm_s1 + 12 * (blkIdx - 1) + 12 = word_okm_s1 + 12 * blkIdx by omega]

private theorem expand384_loop_spec (o : Oracles) (prk info : List Byte) (infoLen : Nat)
    (hprk_len : prk.length = 48) (hilen : infoLen ≤ 86) :
    ∀ (remBlocks : Nat), 1 ≤ remBlocks →
    ∀ (blkIdx : Nat), 1 ≤ blkIdx → blkIdx + remBlocks - 1 ≤ 6 →
    ∀ (s : State),
    DataIntact384 s.dmem →
    s.pc = 40 → s.halted = false → s.faulted = false →
    LoopEndOutside s.loopStack 32 850 →
    dmemUnmaskedBytes s.dmem word_prk_s0 word_prk_s1 48 = prk →
    (∀ i, 48 ≤ i → i < 64 → dmemUnmaskedByte s.dmem word_prk_s0 word_prk_s1 i = 0#8) →
    dmemReadBytes s.dmem (4 * word_info) infoLen = info →
    s.dmem word_info_len = BitVec.ofNat 32 infoLen →
    (∀ j, 1 ≤ j → j < blkIdx →
      dmemUnmaskedBytes s.dmem (word_okm_s0 + 12 * (j - 1)) (word_okm_s1 + 12 * (j - 1)) 48 =
        hkdfExpandBlock384 prk info j) →
    s.gprs 24 = BitVec.ofNat 32 blkIdx →
    s.gprs 25 = BitVec.ofNat 32 remBlocks →
    s.gprs 26 = BitVec.ofNat 32 (4 * (word_okm_s0 + 12 * (blkIdx - 1))) →
    s.gprs 27 = BitVec.ofNat 32 (4 * (word_okm_s1 + 12 * (blkIdx - 1))) →
    ∃ n : Nat,
      let s' := runN hkdf384Prog o n s
      s'.pc = 131 ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = s.callStack ∧ s'.loopStack = s.loopStack ∧
      DataIntact384 s'.dmem ∧
      dmemUnmaskedBytes s'.dmem word_prk_s0 word_prk_s1 48 = prk ∧
      (∀ j, 1 ≤ j → j ≤ blkIdx + remBlocks - 1 →
        dmemUnmaskedBytes s'.dmem (word_okm_s0 + 12 * (j - 1)) (word_okm_s1 + 12 * (j - 1)) 48 =
          hkdfExpandBlock384 prk info j) := by
  intro remBlocks
  induction remBlocks with
  | zero => intro h; omega
  | succ m ih =>
    intro _ blkIdx hblk_lo hblk_hi s hdata hpc hh hf hls hprk hprk_zero hinfo hilen_dm hdone hx24 hx25 hx26 hx27
    have h1 := expand384_one_block o s prk info infoLen blkIdx (m + 1) hprk_len hilen hblk_lo (by omega)
      (by omega) hblk_hi hdata hpc hh hf hls hprk hprk_zero hinfo hilen_dm
      (fun hgt => hdone (blkIdx - 1) (by omega) (by omega)) hx24 hx25 hx26 hx27
    rcases h1 with ⟨n1, h1⟩
    dsimp only at h1
    rcases (⟨runN hkdf384Prog o n1 s, rfl⟩ : ∃ x, runN hkdf384Prog o n1 s = x) with ⟨s1, hs1⟩
    rw [hs1] at h1
    rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdata1, hcur1, hdm1_out, hx24_1, hx25_1, hx26_1, hx27_1⟩
    have hprk1 : dmemUnmaskedBytes s1.dmem word_prk_s0 word_prk_s1 48 = prk := by
      rw [← hprk]; unfold dmemUnmaskedBytes; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
      rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word,
          hdm1_out _ (Or.inl (by unfold word_prk_s0 word_okm_s0; omega)) (Or.inl (by unfold word_prk_s0 word_okm_s1; omega))
            (Or.inl (by unfold word_prk_s0 word_msg_s0; omega)) (Or.inl (by unfold word_prk_s0 word_hmac_msg_s0; omega)),
          hdm1_out _ (Or.inl (by unfold word_prk_s1 word_okm_s0; omega)) (Or.inl (by unfold word_prk_s1 word_okm_s1; omega))
            (Or.inl (by unfold word_prk_s1 word_msg_s0; omega)) (Or.inl (by unfold word_prk_s1 word_hmac_msg_s0; omega))]
    have hprk_zero1 : ∀ i, 48 ≤ i → i < 64 → dmemUnmaskedByte s1.dmem word_prk_s0 word_prk_s1 i = 0#8 := by
      intro i hlo hhi
      rw [dmemUnmaskedByte_word,
          hdm1_out _ (Or.inl (by unfold word_prk_s0 word_okm_s0; omega)) (Or.inl (by unfold word_prk_s0 word_okm_s1; omega))
            (Or.inl (by unfold word_prk_s0 word_msg_s0; omega)) (Or.inl (by unfold word_prk_s0 word_hmac_msg_s0; omega)),
          hdm1_out _ (Or.inl (by unfold word_prk_s1 word_okm_s0; omega)) (Or.inl (by unfold word_prk_s1 word_okm_s1; omega))
            (Or.inl (by unfold word_prk_s1 word_msg_s0; omega)) (Or.inl (by unfold word_prk_s1 word_hmac_msg_s0; omega)),
          ← dmemUnmaskedByte_word]
      exact hprk_zero i hlo hhi
    have hdone1 : ∀ j, 1 ≤ j → j < blkIdx + 1 →
        dmemUnmaskedBytes s1.dmem (word_okm_s0 + 12 * (j - 1)) (word_okm_s1 + 12 * (j - 1)) 48 =
          hkdfExpandBlock384 prk info j := by
      intro j hj1 hj2
      by_cases hjeq : j = blkIdx
      · subst hjeq; exact hcur1
      · rw [← hdone j hj1 (by omega)]
        unfold dmemUnmaskedBytes; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
        rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word,
            hdm1_out _ (Or.inl (by omega)) (Or.inl (by unfold word_okm_s0 word_okm_s1; omega))
              (Or.inl (by unfold word_okm_s0 word_msg_s0; omega)) (Or.inl (by unfold word_okm_s0 word_hmac_msg_s0; omega)),
            hdm1_out _ (Or.inr (by unfold word_okm_s0 word_okm_s1; omega)) (Or.inl (by omega))
              (Or.inl (by unfold word_okm_s1 word_msg_s0; omega)) (Or.inl (by unfold word_okm_s1 word_hmac_msg_s0; omega))]
    cases m with
    | zero =>
      refine ⟨n1, ?_⟩
      dsimp only; rw [hs1]
      exact ⟨by simpa using hpc1, hh1, hf1, hcs1, hls1, hdata1, hprk1, fun j hj1 hj2 => hdone1 j hj1 (by omega)⟩
    | succ m' =>
      have hgt : m' + 1 + 1 > 1 := by omega
      simp only [hgt, ite_true] at hpc1
      have hinfo1 : dmemReadBytes s1.dmem (4 * word_info) infoLen = info := by
        rw [← hinfo]; unfold dmemReadBytes; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
        rw [dmemGetByte_word, dmemGetByte_word,
            hdm1_out _ (Or.inl (by unfold word_info word_okm_s0; omega)) (Or.inl (by unfold word_info word_okm_s1; omega))
              (Or.inl (by unfold word_info word_msg_s0; omega)) (Or.inl (by unfold word_info word_hmac_msg_s0; omega))]
      have hilen1 : s1.dmem word_info_len = BitVec.ofNat 32 infoLen := by
        rw [hdm1_out word_info_len (Or.inr (by unfold word_info_len word_okm_s0; omega))
              (Or.inr (by unfold word_info_len word_okm_s1; omega))
              (Or.inr (by decide)) (Or.inl (by decide)), hilen_dm]
      have hrec := ih (by omega) (blkIdx + 1) (by omega) (by omega) s1
        hdata1 hpc1 hh1 hf1 (by rw [hls1]; exact hls) hprk1 hprk_zero1 hinfo1 hilen1 hdone1
        hx24_1 (by simpa using hx25_1) (by simpa using hx26_1) (by simpa using hx27_1)
      rcases hrec with ⟨n2, hpc2, hh2, hf2, hcs2, hls2, hdata2, hprk2, hdone2⟩
      refine ⟨n1 + n2, ?_⟩
      dsimp only; rw [runN_add, hs1]
      exact ⟨hpc2, hh2, hf2, hcs2.trans hcs1, hls2.trans hls1, hdata2, hprk2, fun j hj1 hj2 => hdone2 j hj1 (by omega)⟩

theorem okm384_blocks_concat (dm : Dmem) (prk info : List Byte) (_hprk : prk.length = 48) :
    ∀ (N : Nat),
    (∀ j, 1 ≤ j → j ≤ N →
      dmemUnmaskedBytes dm (word_okm_s0 + 12 * (j - 1)) (word_okm_s1 + 12 * (j - 1)) 48 =
        hkdfExpandBlock384 prk info j) →
    dmemUnmaskedBytes dm word_okm_s0 word_okm_s1 (48 * N) = hkdfExpandBlocks384 prk info N := by
  intro N
  induction N with
  | zero => intro _; rfl
  | succ m ih =>
    intro hall
    have hprev := ih (fun j h1 h2 => hall j h1 (by omega))
    have hlast := hall (m + 1) (by omega) (Nat.le_refl _)
    have hlen_blocks : (hkdfExpandBlocks384 prk info m).length = 48 * m := by
      rw [← hprev]; exact dmemUnmaskedBytes_length _ _ _ _
    have hlen_last : (hkdfExpandBlock384 prk info (m + 1)).length = 48 := by
      rw [← hlast]; exact dmemUnmaskedBytes_length _ _ _ _
    have hexp_succ : hkdfExpandBlocks384 prk info (m + 1) =
        hkdfExpandBlocks384 prk info m ++ hkdfExpandBlock384 prk info (m + 1) := by
      unfold hkdfExpandBlocks384
      rw [List.range_succ, List.map_append, List.flatten_append]
      simp
    apply list_eq_of_getD 0#8
    · rw [dmemUnmaskedBytes_length, hexp_succ, List.length_append, hlen_blocks, hlen_last]; omega
    intro i hi
    rw [dmemUnmaskedBytes_length] at hi
    rw [dmemUnmaskedBytes_getD _ _ _ _ i hi, hexp_succ]
    have hget_app : ∀ (a b : List Byte) (idx : Nat),
        (a ++ b).getD idx 0#8 = if idx < a.length then a.getD idx 0#8 else b.getD (idx - a.length) 0#8 := by
      intro a b idx; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
    rw [hget_app, hlen_blocks]
    by_cases hlt : i < 48 * m
    · simp only [hlt, ite_true]
      rw [← hprev, dmemUnmaskedBytes_getD _ _ _ _ i hlt]
    · simp only [hlt, ite_false]
      rw [← hlast, dmemUnmaskedBytes_getD _ _ _ _ (i - 48 * m) (by omega)]
      rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word]
      have ha : word_okm_s0 + i / 4 = word_okm_s0 + 12 * (m + 1 - 1) + (i - 48 * m) / 4 := by omega
      have hb : word_okm_s1 + i / 4 = word_okm_s1 + 12 * (m + 1 - 1) + (i - 48 * m) / 4 := by omega
      have hc : i % 4 = (i - 48 * m) % 4 := by omega
      rw [ha, hb, hc]

theorem hkdf_expand_sha384_masked_spec (o : Oracles) (s : State)
    (prk info : List Byte) (infoLen numBlocks retPc : Nat) (cs : List Nat)
    (hprk_len : prk.length = 48)
    (hilen : infoLen ≤ 86) (hnum_lo : 1 ≤ numBlocks) (hnum_hi : numBlocks ≤ 6)
    (hdata : DataIntact384 s.dmem)
    (hpc : s.pc = pc_hkdf_expand_sha384_masked)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 32 850)
    (hprk : dmemUnmaskedBytes s.dmem word_prk_s0 word_prk_s1 48 = prk)
    (hprk_zero : ∀ i, 48 ≤ i → i < 64 → dmemUnmaskedByte s.dmem word_prk_s0 word_prk_s1 i = 0#8)
    (hinfo : dmemReadBytes s.dmem (4 * word_info) infoLen = info)
    (hinfo_len : s.dmem word_info_len = BitVec.ofNat 32 infoLen)
    (hnum : s.dmem word_num_okm_blocks = BitVec.ofNat 32 numBlocks) :
    ∃ n : Nat,
      let s' := runN hkdf384Prog o n s
      s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
      DataIntact384 s'.dmem ∧
      dmemUnmaskedBytes s'.dmem word_prk_s0 word_prk_s1 48 = prk ∧
      dmemUnmaskedBytes s'.dmem word_okm_s0 word_okm_s1 (48 * numBlocks) =
        hkdfExpandBlocks384 prk info numBlocks := by
  change s.pc = 32 at hpc
  -- 32..39 (8 insns)
  have h1 :
      let s1 := runN hkdf384Prog o 8 s
      s1.pc = 40 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.gprs 24 = BitVec.ofNat 32 1 ∧
      s1.gprs 25 = BitVec.ofNat 32 numBlocks ∧
      s1.gprs 26 = BitVec.ofNat 32 (4 * (word_okm_s0 + 12 * 0)) ∧
      s1.gprs 27 = BitVec.ofNat 32 (4 * (word_okm_s1 + 12 * 0)) := by
    dsimp only
    rw [runN_succ, step_addi_reg hhalt hfault (by rw [hpc]; exact hkdf384Prog_32) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_33)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_34)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lw (hp := hkdf384Prog_35)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_36)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_37)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_38)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_39)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    rw [runN_zero]; dsimp only [advanceMai]
    have ha_nb : addrOffset 0xbc8#32 0 / 4 = word_num_okm_blocks := by decide
    exact ⟨rfl, rfl, rfl, hcs, rfl, rfl, by simp [setX], by simp [setX, ha_nb, hnum],
           by simp [setX]; decide, by simp [setX]; decide⟩
  dsimp only at h1
  rcases (⟨runN hkdf384Prog o 8 s, rfl⟩ : ∃ x, runN hkdf384Prog o 8 s = x) with ⟨s1, hs1⟩
  rw [hs1] at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hx24_1, hx25_1, hx26_1, hx27_1⟩
  have hL := expand384_loop_spec o prk info infoLen hprk_len hilen numBlocks hnum_lo 1 (by omega) (by omega)
    s1 (hdm1 ▸ hdata) hpc1 hh1 hf1 (hls1 ▸ hls) (hdm1 ▸ hprk) (hdm1 ▸ hprk_zero) (hdm1 ▸ hinfo) (hdm1 ▸ hinfo_len)
    (fun _ hj1 hj2 => by omega) hx24_1 hx25_1 hx26_1 hx27_1
  rcases hL with ⟨nL, hL⟩
  dsimp only at hL
  rcases (⟨runN hkdf384Prog o nL s1, rfl⟩ : ∃ x, runN hkdf384Prog o nL s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at hL
  rcases hL with ⟨hpc2, hh2, hf2, hcs2, hls2, hdata2, hprk2, hdone2⟩
  refine ⟨8 + nL + 1, ?_⟩
  dsimp only
  rw [runN_add (a := 8 + nL), runN_add (a := 8), hs1, hs2]
  have hls2' : LoopEndOutside s2.loopStack 32 850 := by rw [hls2, hls1]; exact hls
  rw [runN_succ, step_ret hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_131) (hcs2.trans hcs1) hret
        (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
  rw [runN_zero]; dsimp only [advanceMai]
  refine ⟨rfl, rfl, rfl, rfl, hls2.trans hls1, hdata2, hprk2, ?_⟩
  exact okm384_blocks_concat s2.dmem prk info hprk_len numBlocks (fun j hj1 hj2 => hdone2 j hj1 (by omega))

-- ============================================================================
-- 3. `hkdf_sha384_masked` (pc 2..3) & Top-Level `main_hkdf_sha384_correct` (pc 0..1)
-- ============================================================================

theorem hkdf_sha384_masked_spec (o : Oracles) (s : State)
    (ikmLen infoLen numBlocks retPc : Nat) (cs : List Nat)
    (hikm : ikmLen ≤ 128) (hilen : infoLen ≤ 86) (hnum_lo : 1 ≤ numBlocks) (hnum_hi : numBlocks ≤ 6)
    (hdata : DataIntact384 s.dmem)
    (hpc : s.pc = pc_hkdf_sha384_masked)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 2 850)
    (hikm_len : s.dmem word_ikm_len = BitVec.ofNat 32 ikmLen)
    (hinfo_len : s.dmem word_info_len = BitVec.ofNat 32 infoLen)
    (hnum : s.dmem word_num_okm_blocks = BitVec.ofNat 32 numBlocks) :
    ∃ n : Nat,
      let s' := runN hkdf384Prog o n s
      let salt := dmemReadBytes s.dmem (4 * word_salt) 128
      let ikm := dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen
      let info := dmemReadBytes s.dmem (4 * word_info) infoLen
      let prk := hkdfExtract384 salt ikm
      s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
      s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
      dmemUnmaskedBytes s'.dmem word_prk_s0 word_prk_s1 48 = prk ∧
      dmemUnmaskedBytes s'.dmem word_okm_s0 word_okm_s1 (48 * numBlocks) =
        hkdfExpandBlocks384 prk info numBlocks := by
  change s.pc = 2 at hpc
  -- pc 2: jal x1, hkdf_extract_sha384_masked
  have h1 :
      let s1 := runN hkdf384Prog o 1 s
      s1.pc = pc_hkdf_extract_sha384_masked ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 3 :: retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem := by
    dsimp only
    rw [runN_succ, step_jal_call hhalt hfault (by rw [hpc]; exact hkdf384Prog_2) (by rw [hpc]; decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]; rw [hpc, hcs]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at h1
  rcases (⟨runN hkdf384Prog o 1 s, rfl⟩ : ∃ x, runN hkdf384Prog o 1 s = x) with ⟨s1, hs1⟩
  rw [hs1] at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1⟩
  have hExt := hkdf_extract_sha384_masked_spec o s1 ikmLen 3 (retPc :: cs) hikm (hdm1 ▸ hdata)
    hpc1 hh1 hf1 hcs1 (by decide) (by rw [hls1]; exact loopEndOutside_mono hls (by decide) (by decide)) (hdm1 ▸ hikm_len)
  rcases hExt with ⟨nExt, hExt⟩
  dsimp only at hExt
  rcases (⟨runN hkdf384Prog o nExt s1, rfl⟩ : ∃ x, runN hkdf384Prog o nExt s1 = x) with ⟨s2, hs2⟩
  rw [hs2] at hExt
  rcases hExt with ⟨hpc2, hh2, hf2, hcs2, hls2, hdata2, hprk2, hprk_zero2, hdm2_out⟩
  rw [hdm1] at hprk2
  -- pc 3: jal x0, hkdf_expand_sha384_masked (tail call!)
  have h3 :
      let s3 := runN hkdf384Prog o 1 s2
      s3.pc = pc_hkdf_expand_sha384_masked ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = retPc :: cs ∧ s3.loopStack = s.loopStack ∧ s3.dmem = s2.dmem := by
    dsimp only
    rw [runN_succ, step_jal_jump hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_3)
          (loopEndNe_of_outside (by rw [hls2, hls1]; exact hls) (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, hcs2, by rw [hls2, hls1], rfl⟩
  dsimp only at h3
  rcases (⟨runN hkdf384Prog o 1 s2, rfl⟩ : ∃ x, runN hkdf384Prog o 1 s2 = x) with ⟨s3, hs3⟩
  rw [hs3] at h3
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3⟩
  let salt := dmemReadBytes s.dmem (4 * word_salt) 128
  let ikm := dmemUnmaskedBytes s.dmem word_ikm_s0 word_ikm_s1 ikmLen
  let info := dmemReadBytes s.dmem (4 * word_info) infoLen
  let prk := hkdfExtract384 salt ikm
  have hprk_len : prk.length = 48 := by
    dsimp only [prk, salt, ikm]; rw [← hprk2]; exact dmemUnmaskedBytes_length _ _ _ _
  have hinfo3 : dmemReadBytes s3.dmem (4 * word_info) infoLen = info := by
    unfold dmemReadBytes info; apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
    rw [dmemGetByte_word, dmemGetByte_word, hdm3,
        hdm2_out _ (Or.inl (by unfold word_info word_prk_s0; omega)) (Or.inl (by unfold word_info word_msg_s0; omega))
          (Or.inl (by unfold word_info word_hmac_msg_s0; omega)), hdm1]
  have hilen3 : s3.dmem word_info_len = BitVec.ofNat 32 infoLen := by
    rw [hdm3, hdm2_out word_info_len (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)), hdm1, hinfo_len]
  have hnum3 : s3.dmem word_num_okm_blocks = BitVec.ofNat 32 numBlocks := by
    rw [hdm3, hdm2_out word_num_okm_blocks (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by decide)), hdm1, hnum]
  have hExp := hkdf_expand_sha384_masked_spec o s3 prk info infoLen numBlocks retPc cs
    hprk_len hilen hnum_lo hnum_hi (hdm3 ▸ hdata2) hpc3 hh3 hf3 hcs3 hret
    (by rw [hls3]; exact loopEndOutside_mono hls (by decide) (by decide))
    (hdm3 ▸ hprk2) (hdm3 ▸ hprk_zero2) hinfo3 hilen3 hnum3
  rcases hExp with ⟨nExp, hpc4, hh4, hf4, hcs4, hls4, _hdata4, hprk4, hokm4⟩
  refine ⟨1 + nExt + 1 + nExp, ?_⟩
  dsimp only
  rw [runN_add (a := 1 + nExt + 1), runN_add (a := 1 + nExt), runN_add (a := 1), hs1, hs2, hs3]
  exact ⟨hpc4, hh4, hf4, hcs4, by rw [hls4, hls3], hprk4, hokm4⟩

/-- **Top-Level End-to-End Correctness Theorem** for OpenTitan's masked HKDF-SHA384 OTBN app.
    Starting from any valid initial DMEM (with `.data` loaded via `loadInitData` or satisfying
    `DataIntact384`, arbitrary 128B `salt`, arbitrary shared `ikm_s0/ikm_s1` of length
    `0 ≤ ikmLen ≤ 111` (proved up to 128), arbitrary `info` of length `0 ≤ infoLen ≤ 86`, and
    `1 ≤ numBlocks ≤ 6`) and ANY URND / MAI randomness oracles `o : Oracles`, running
    `hkdf384Prog` from `pc_main = 0` terminates cleanly at `ecall` (`halted = true`,
    `faulted = false` — passing both `w8 == w9` and `INSN_CNT` FI checks on every SHA-384 call)
    and writes boolean shares whose unmasked values exactly equal RFC 5869 `hkdfExtract384`
    and `hkdfExpandBlocks384`. -/
theorem main_hkdf_sha384_correct (o : Oracles) (dm0 : Dmem)
    (ikmLen infoLen numBlocks : Nat)
    (hikm : ikmLen ≤ 128) (hilen : infoLen ≤ 86) (hnum_lo : 1 ≤ numBlocks) (hnum_hi : numBlocks ≤ 6)
    (hdata : DataIntact384 dm0)
    (hikm_len : dm0 word_ikm_len = BitVec.ofNat 32 ikmLen)
    (hinfo_len : dm0 word_info_len = BitVec.ofNat 32 infoLen)
    (hnum : dm0 word_num_okm_blocks = BitVec.ofNat 32 numBlocks) :
    let initState : State := { dmem := dm0, pc := pc_main }
    let salt := dmemReadBytes dm0 (4 * word_salt) 128
    let ikm := dmemUnmaskedBytes dm0 word_ikm_s0 word_ikm_s1 ikmLen
    let info := dmemReadBytes dm0 (4 * word_info) infoLen
    let prk := hkdfExtract384 salt ikm
    ∃ n : Nat,
      let s' := runN hkdf384Prog o n initState
      s'.halted = true ∧
      s'.faulted = false ∧
      dmemUnmaskedBytes s'.dmem word_prk_s0 word_prk_s1 48 = prk ∧
      dmemUnmaskedBytes s'.dmem word_okm_s0 word_okm_s1 (48 * numBlocks) =
        hkdfExpandBlocks384 prk info numBlocks := by
  dsimp only
  let s0 : State := { dmem := dm0, pc := pc_main }
  -- pc 0: jal x1, hkdf_sha384_masked
  have h0 :
      let s1 := runN hkdf384Prog o 1 s0
      s1.pc = pc_hkdf_sha384_masked ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = [1] ∧ s1.loopStack = [] ∧ s1.dmem = dm0 := by
    dsimp only
    rw [runN_succ, step_jal_call (s := s0) rfl rfl hkdf384Prog_0 (by simp [s0, pc_main]) (by simp [s0, LoopEndNe])]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at h0
  rcases (⟨runN hkdf384Prog o 1 s0, rfl⟩ : ∃ x, runN hkdf384Prog o 1 s0 = x) with ⟨s1, hs1⟩
  rw [hs1] at h0
  rcases h0 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1⟩
  have hMain := hkdf_sha384_masked_spec o s1 ikmLen infoLen numBlocks 1 []
    hikm hilen hnum_lo hnum_hi (hdm1 ▸ hdata) hpc1 hh1 hf1 hcs1 (by decide)
    (by rw [hls1]; trivial) (hdm1 ▸ hikm_len) (hdm1 ▸ hinfo_len) (hdm1 ▸ hnum)
  rcases hMain with ⟨nMain, hpc2, hh2, hf2, _hcs2, _hls2, hprk2, hokm2⟩
  rw [hdm1] at hprk2 hokm2
  -- pc 1: ecall -> halted = true, faulted = false!
  refine ⟨1 + nMain + 1, ?_⟩
  rw [runN_add (a := 1 + nMain), runN_add (a := 1), hs1]
  rw [runN_succ, step_ecall hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_1)]
  rw [runN_zero]; dsimp only [advanceMai]
  exact ⟨rfl, rfl, hprk2, hokm2⟩

end OtbnHkdf384.HkdfProof
