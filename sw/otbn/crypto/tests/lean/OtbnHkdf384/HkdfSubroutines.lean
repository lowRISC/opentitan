-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  Byte-level DMEM <-> FIPS 180-4 / RFC 2104 / RFC 5869 bridge lemmas and
  machine-checked Hoare specs for the 8 HKDF-SHA384 OTBN utility subroutines:
    1. `remask_shared_wdr_384` (pc 341..356, 16 insns)
    2. `mask_unmasked_wdr_xor_w22_384` (pc 358..370, 13 insns)
    3. `mask_unmasked_wdr_384` (pc 357..370, 14 insns)
    4. `reverse_and_bswap64_to_w0` (pc 409..419 + bswap64_w0, 33 insns)
    5. `state_to_be_masked_sha384` (pc 371..408, 170 insns)
    6. `sha384_init_state_masked` (pc 420..427, 36 insns)
    7. `prepare_salt_key_block_384` (pc 132..145, 72 insns)
    8. `prepare_prk_key_block_384` (pc 146..161, 76 insns)
-/
import OtbnHkdf.Spec
import OtbnHkdf.OtbnISA
import OtbnHkdf.Lemmas
import OtbnHkdf.SymExec
import OtbnHkdf.SymExecExtra
import OtbnHkdf.HkdfSubroutines
import OtbnHkdf384.Spec
import OtbnHkdf384.Program
import OtbnHkdf384.Lemmas
import OtbnHkdf384.Sha384Subroutines
import OtbnHkdf384.Sha384BlockProof

namespace OtbnHkdf384.HkdfSubroutines
open OtbnHkdf.ISA
open OtbnHkdf.Spec hiding Word32
open OtbnHkdf.Lemmas
open OtbnHkdf.SymExec
open OtbnHkdf.SymExec.StepRules
open OtbnHkdf.HkdfSubroutines hiding runN_zero
open OtbnHkdf384.Spec
open OtbnHkdf384.Program
open OtbnHkdf384.Lemmas
open OtbnHkdf384.Sha384Subroutines
open OtbnHkdf384.Sha384BlockProof

-- ============================================================================
-- 0. Byte-level SHA-384 DMEM views & algebraic bridge lemmas
-- ============================================================================

theorem getLane64_dmemReadWdr (dm : Dmem) (b j : Nat) (hj : j < 4) :
    getLane64 (dmemReadWdr dm b) j =
      ((dm (b + 2 * j + 1)).zeroExtend 64 <<< 32) ||| (dm (b + 2 * j)).zeroExtend 64 := by
  unfold dmemReadWdr packLanes32 getLane64
  match j with
  | 0 => rw [show b + 2 * 0 + 1 = b + 1 by omega, show b + 2 * 0 = b by omega]; bv_decide
  | 1 => rw [show b + 2 * 1 + 1 = b + 3 by omega, show b + 2 * 1 = b + 2 by omega]; bv_decide
  | 2 => rw [show b + 2 * 2 + 1 = b + 5 by omega, show b + 2 * 2 = b + 4 by omega]; bv_decide
  | 3 => rw [show b + 2 * 3 + 1 = b + 7 by omega, show b + 2 * 3 = b + 6 by omega]; bv_decide
  | n + 4 => omega

theorem beBytesToWord64_eq_bswap64 (lo hi : Word32) :
    beBytesToWord64
      (lo.truncate 8) ((lo >>> 8).truncate 8) ((lo >>> 16).truncate 8) ((lo >>> 24).truncate 8)
      (hi.truncate 8) ((hi >>> 8).truncate 8) ((hi >>> 16).truncate 8) ((hi >>> 24).truncate 8) =
    bswap64 ((hi.zeroExtend 64 <<< 32) ||| lo.zeroExtend 64) := by
  unfold beBytesToWord64 bswap64
  bv_decide

/-- Golden bridge: point-wise unmasked byte equality in DMEM implies `dmemBlock384 = sha384BlockAt`. -/
theorem dmemBlock384_eq_sha384BlockAt (dm : Dmem) (w0 w1 blkIdx : Nat) (padded : List Byte)
    (hbytes : ∀ i, i < 128 →
      dmemUnmaskedByte dm w0 w1 (blkIdx * 128 + i) = padded.getD (blkIdx * 128 + i) 0#8) :
    dmemBlock384 dm w0 w1 blkIdx = sha384BlockAt padded blkIdx := by
  funext k
  unfold dmemBlock384 sha384BlockAt
  dsimp only
  have h0 := hbytes (k.val * 8) (by omega)
  have h1 := hbytes (k.val * 8 + 1) (by omega)
  have h2 := hbytes (k.val * 8 + 2) (by omega)
  have h3 := hbytes (k.val * 8 + 3) (by omega)
  have h4 := hbytes (k.val * 8 + 4) (by omega)
  have h5 := hbytes (k.val * 8 + 5) (by omega)
  have h6 := hbytes (k.val * 8 + 6) (by omega)
  have h7 := hbytes (k.val * 8 + 7) (by omega)
  rw [show blkIdx * 128 + k.val * 8 + 1 = blkIdx * 128 + (k.val * 8 + 1) by omega,
      show blkIdx * 128 + k.val * 8 + 2 = blkIdx * 128 + (k.val * 8 + 2) by omega,
      show blkIdx * 128 + k.val * 8 + 3 = blkIdx * 128 + (k.val * 8 + 3) by omega,
      show blkIdx * 128 + k.val * 8 + 4 = blkIdx * 128 + (k.val * 8 + 4) by omega,
      show blkIdx * 128 + k.val * 8 + 5 = blkIdx * 128 + (k.val * 8 + 5) by omega,
      show blkIdx * 128 + k.val * 8 + 6 = blkIdx * 128 + (k.val * 8 + 6) by omega,
      show blkIdx * 128 + k.val * 8 + 7 = blkIdx * 128 + (k.val * 8 + 7) by omega]
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
  rw [dmemUnmaskedByte_word, dmemUnmaskedByte_word, dmemUnmaskedByte_word, dmemUnmaskedByte_word,
      dmemUnmaskedByte_word, dmemUnmaskedByte_word, dmemUnmaskedByte_word, dmemUnmaskedByte_word]
  have hd0 : (blkIdx * 128 + k.val * 8) / 4 = 32 * blkIdx + 2 * k.val := by omega
  have hd1 : (blkIdx * 128 + (k.val * 8 + 1)) / 4 = 32 * blkIdx + 2 * k.val := by omega
  have hd2 : (blkIdx * 128 + (k.val * 8 + 2)) / 4 = 32 * blkIdx + 2 * k.val := by omega
  have hd3 : (blkIdx * 128 + (k.val * 8 + 3)) / 4 = 32 * blkIdx + 2 * k.val := by omega
  have hd4 : (blkIdx * 128 + (k.val * 8 + 4)) / 4 = 32 * blkIdx + 2 * k.val + 1 := by omega
  have hd5 : (blkIdx * 128 + (k.val * 8 + 5)) / 4 = 32 * blkIdx + 2 * k.val + 1 := by omega
  have hd6 : (blkIdx * 128 + (k.val * 8 + 6)) / 4 = 32 * blkIdx + 2 * k.val + 1 := by omega
  have hd7 : (blkIdx * 128 + (k.val * 8 + 7)) / 4 = 32 * blkIdx + 2 * k.val + 1 := by omega
  have hm0 : (blkIdx * 128 + k.val * 8) % 4 = 0 := by omega
  have hm1 : (blkIdx * 128 + (k.val * 8 + 1)) % 4 = 1 := by omega
  have hm2 : (blkIdx * 128 + (k.val * 8 + 2)) % 4 = 2 := by omega
  have hm3 : (blkIdx * 128 + (k.val * 8 + 3)) % 4 = 3 := by omega
  have hm4 : (blkIdx * 128 + (k.val * 8 + 4)) % 4 = 0 := by omega
  have hm5 : (blkIdx * 128 + (k.val * 8 + 5)) % 4 = 1 := by omega
  have hm6 : (blkIdx * 128 + (k.val * 8 + 6)) % 4 = 2 := by omega
  have hm7 : (blkIdx * 128 + (k.val * 8 + 7)) % 4 = 3 := by omega
  rw [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7]
  simp only [Nat.zero_mul, Nat.one_mul, BitVec.ushiftRight_zero]
  rw [beBytesToWord64_eq_bswap64, getLane64_xor,
      getLane64_dmemReadWdr dm (w0 + 32 * blkIdx + 8 * (k.val / 4)) (k.val % 4) (by omega),
      getLane64_dmemReadWdr dm (w1 + 32 * blkIdx + 8 * (k.val / 4)) (k.val % 4) (by omega)]
  have hlo0 : w0 + 32 * blkIdx + 8 * (k.val / 4) + 2 * (k.val % 4) = w0 + (32 * blkIdx + 2 * k.val) := by omega
  have hhi0 : w0 + 32 * blkIdx + 8 * (k.val / 4) + 2 * (k.val % 4) + 1 = w0 + (32 * blkIdx + 2 * k.val + 1) := by omega
  have hlo1 : w1 + 32 * blkIdx + 8 * (k.val / 4) + 2 * (k.val % 4) = w1 + (32 * blkIdx + 2 * k.val) := by omega
  have hhi1 : w1 + 32 * blkIdx + 8 * (k.val / 4) + 2 * (k.val % 4) + 1 = w1 + (32 * blkIdx + 2 * k.val + 1) := by omega
  rw [hhi0, hlo0, hhi1, hlo1]
  have hmerge : ∀ a0 a1 b0 b1 : Word32,
      ((a1.zeroExtend 64 <<< 32) ||| a0.zeroExtend 64) ^^^
      ((b1.zeroExtend 64 <<< 32) ||| b0.zeroExtend 64) =
      (((a1 ^^^ b1).zeroExtend 64 <<< 32) ||| (a0 ^^^ b0).zeroExtend 64) := by
    intro a0 a1 b0 b1; bv_decide
  rw [hmerge]

/-- Golden bridge: point-wise unmasked byte equality implies `sha384DmemBlocks = sha384Blocks`. -/
theorem sha384DmemBlocks_eq_sha384Blocks (dm : Dmem) (w0 w1 numBlocks : Nat) (st : Sha384State)
    (padded : List Byte)
    (hbytes : ∀ i, i < numBlocks * 128 → dmemUnmaskedByte dm w0 w1 i = padded.getD i 0#8) :
    sha384DmemBlocks dm w0 w1 st numBlocks = sha384Blocks st padded numBlocks := by
  unfold sha384DmemBlocks sha384Blocks
  have h := foldl_range_congr
    (fun cur idx => sha384Compress cur (dmemBlock384 dm w0 w1 idx))
    (fun cur idx => sha384Compress cur (sha384BlockAt padded idx))
    0 numBlocks st
    (fun cur idx _ hhi => by
      rw [dmemBlock384_eq_sha384BlockAt dm w0 w1 idx padded
        (fun i hi => hbytes (idx * 128 + i) (by omega))])
  simpa only [Nat.zero_add] using h

/-- Extract byte `i` (`i < 32`) from `packLanes64 (bswap64 l0) (bswap64 l1) (bswap64 l2) (bswap64 l3)`. -/
private theorem byte_of_packLanes64_bswap64_lane0 (l0 l1 l2 l3 : Word64) (j : Nat) (hj : j < 8) :
    ((getLane32 (packLanes64 (bswap64 l0) (bswap64 l1) (bswap64 l2) (bswap64 l3)) (j / 4)) >>> ((j % 4) * 8)).truncate 8 =
    (word64ToBeBytes l0).getD j 0#8 := by
  unfold getLane32 packLanes64 bswap64 word64ToBeBytes
  match j with
  | 0 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 1 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 2 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 3 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 4 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 5 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 6 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 7 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | _ + 8 => omega

private theorem byte_of_packLanes64_bswap64_lane1 (l0 l1 l2 l3 : Word64) (j : Nat) (hj : j < 8) :
    ((getLane32 (packLanes64 (bswap64 l0) (bswap64 l1) (bswap64 l2) (bswap64 l3)) ((8 + j) / 4)) >>> (((8 + j) % 4) * 8)).truncate 8 =
    (word64ToBeBytes l1).getD j 0#8 := by
  unfold getLane32 packLanes64 bswap64 word64ToBeBytes
  match j with
  | 0 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 1 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 2 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 3 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 4 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 5 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 6 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 7 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | _ + 8 => omega

private theorem byte_of_packLanes64_bswap64_lane2 (l0 l1 l2 l3 : Word64) (j : Nat) (hj : j < 8) :
    ((getLane32 (packLanes64 (bswap64 l0) (bswap64 l1) (bswap64 l2) (bswap64 l3)) ((16 + j) / 4)) >>> (((16 + j) % 4) * 8)).truncate 8 =
    (word64ToBeBytes l2).getD j 0#8 := by
  unfold getLane32 packLanes64 bswap64 word64ToBeBytes
  match j with
  | 0 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 1 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 2 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 3 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 4 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 5 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 6 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 7 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | _ + 8 => omega

private theorem byte_of_packLanes64_bswap64_lane3 (l0 l1 l2 l3 : Word64) (j : Nat) (hj : j < 8) :
    ((getLane32 (packLanes64 (bswap64 l0) (bswap64 l1) (bswap64 l2) (bswap64 l3)) ((24 + j) / 4)) >>> (((24 + j) % 4) * 8)).truncate 8 =
    (word64ToBeBytes l3).getD j 0#8 := by
  unfold getLane32 packLanes64 bswap64 word64ToBeBytes
  match j with
  | 0 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 1 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 2 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 3 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 4 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 5 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 6 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | 7 => simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]; bv_decide
  | _ + 8 => omega

theorem byte_of_packLanes64_bswap64 (l0 l1 l2 l3 : Word64) (i : Nat) (hi : i < 32) :
    ((getLane32 (packLanes64 (bswap64 l0) (bswap64 l1) (bswap64 l2) (bswap64 l3)) (i / 4)) >>> ((i % 4) * 8)).truncate 8 =
    (word64ToBeBytes l0 ++ word64ToBeBytes l1 ++ word64ToBeBytes l2 ++ word64ToBeBytes l3).getD i 0#8 := by
  have hlen : ∀ w : Word64, (word64ToBeBytes w).length = 8 := fun _ => rfl
  have hget_app : ∀ (a b : List Byte) (idx : Nat),
      (a ++ b).getD idx 0#8 = if idx < a.length then a.getD idx 0#8 else b.getD (idx - a.length) 0#8 := by
    intro a b idx; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
  simp only [List.append_assoc, hget_app, hlen]
  by_cases c0 : i < 8
  · simp only [c0, ite_true]
    exact byte_of_packLanes64_bswap64_lane0 l0 l1 l2 l3 i c0
  · by_cases c1 : i < 16
    · have hc1 : i - 8 < 8 := by omega
      simp only [c0, hc1, ite_false, ite_true]
      have hi' : i = 8 + (i - 8) := by omega
      rw [hi']
      simpa only [show 8 + (i - 8) - 8 = i - 8 by omega] using byte_of_packLanes64_bswap64_lane1 l0 l1 l2 l3 (i - 8) hc1
    · by_cases c2 : i < 24
      · have hc1 : ¬(i - 8 < 8) := by omega
        have hc2 : i - 8 - 8 < 8 := by omega
        simp only [c0, hc1, hc2, ite_false, ite_true]
        have hi' : i = 16 + (i - 16) := by omega
        rw [hi', show 16 + (i - 16) - 8 - 8 = i - 16 by omega]
        exact byte_of_packLanes64_bswap64_lane2 l0 l1 l2 l3 (i - 16) (by omega)
      · have hc1 : ¬(i - 8 < 8) := by omega
        have hc2 : ¬(i - 8 - 8 < 8) := by omega
        simp only [c0, hc1, hc2, ite_false]
        have hi' : i = 24 + (i - 24) := by omega
        rw [hi', show 24 + (i - 24) - 8 - 8 - 8 = i - 24 by omega]
        exact byte_of_packLanes64_bswap64_lane3 l0 l1 l2 l3 (i - 24) (by omega)

theorem dmemUnmaskedBytes_of_state_to_be_384 (dm : Dmem) (w0 w1 : Nat) (st : Sha384State)
    (h0 : dmemReadWdr dm w0 ^^^ dmemReadWdr dm w1 =
          packLanes64 (bswap64 st.a) (bswap64 st.b) (bswap64 st.c) (bswap64 st.d))
    (h1 : dmemReadWdr dm (w0 + 8) ^^^ dmemReadWdr dm (w1 + 8) =
          packLanes64 (bswap64 st.e) (bswap64 st.f) 0#64 0#64) :
    dmemUnmaskedBytes dm w0 w1 48 = sha384StateToBeBytes st ∧
    (∀ i, 48 ≤ i → i < 64 → dmemUnmaskedByte dm w0 w1 i = 0#8) := by
  have hbs0 : bswap64 0#64 = 0#64 := by decide
  have hlen8 : ∀ w : Word64, (word64ToBeBytes w).length = 8 := fun _ => rfl
  have hget_app : ∀ (a b : List Byte) (idx : Nat),
      (a ++ b).getD idx 0#8 = if idx < a.length then a.getD idx 0#8 else b.getD (idx - a.length) 0#8 := by
    intro a b idx; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
  have hbyte48 : ∀ i, i < 48 → dmemUnmaskedByte dm w0 w1 i = (sha384StateToBeBytes st).getD i 0#8 := by
    intro i hi
    unfold sha384StateToBeBytes
    by_cases c : i < 32
    · rw [dmemUnmaskedByte_of_wdr dm w0 w1 i c, h0, byte_of_packLanes64_bswap64 _ _ _ _ i c]
      have hl : (word64ToBeBytes st.a ++ word64ToBeBytes st.b ++ word64ToBeBytes st.c ++ word64ToBeBytes st.d).length = 32 := by
        simp [hlen8]
      rw [show (word64ToBeBytes st.a ++ word64ToBeBytes st.b ++ word64ToBeBytes st.c ++
                word64ToBeBytes st.d ++ word64ToBeBytes st.e ++ word64ToBeBytes st.f) =
               (word64ToBeBytes st.a ++ word64ToBeBytes st.b ++ word64ToBeBytes st.c ++ word64ToBeBytes st.d) ++
               (word64ToBeBytes st.e ++ word64ToBeBytes st.f) by simp [List.append_assoc]]
      rw [hget_app (word64ToBeBytes st.a ++ word64ToBeBytes st.b ++ word64ToBeBytes st.c ++ word64ToBeBytes st.d)
            (word64ToBeBytes st.e ++ word64ToBeBytes st.f) i, hl]
      simp [c]
    · have hshift : dmemUnmaskedByte dm w0 w1 i = dmemUnmaskedByte dm (w0 + 8) (w1 + 8) (i - 32) := by
        unfold dmemUnmaskedByte
        rw [show 4 * w0 + i = 4 * (w0 + 8) + (i - 32) by omega,
            show 4 * w1 + i = 4 * (w1 + 8) + (i - 32) by omega]
      rw [hshift, dmemUnmaskedByte_of_wdr dm (w0 + 8) (w1 + 8) (i - 32) (by omega), h1, ← hbs0,
          byte_of_packLanes64_bswap64 _ _ _ _ (i - 32) (by omega)]
      have hl1 : (word64ToBeBytes st.a ++ word64ToBeBytes st.b ++ word64ToBeBytes st.c ++ word64ToBeBytes st.d).length = 32 := by
        simp [hlen8]
      have hl2 : (word64ToBeBytes st.e ++ word64ToBeBytes st.f).length = 16 := by simp [hlen8]
      rw [show (word64ToBeBytes st.a ++ word64ToBeBytes st.b ++ word64ToBeBytes st.c ++
                word64ToBeBytes st.d ++ word64ToBeBytes st.e ++ word64ToBeBytes st.f) =
               (word64ToBeBytes st.a ++ word64ToBeBytes st.b ++ word64ToBeBytes st.c ++ word64ToBeBytes st.d) ++
               (word64ToBeBytes st.e ++ word64ToBeBytes st.f) by simp [List.append_assoc]]
      rw [show (word64ToBeBytes st.e ++ word64ToBeBytes st.f ++ word64ToBeBytes 0#64 ++ word64ToBeBytes 0#64) =
               (word64ToBeBytes st.e ++ word64ToBeBytes st.f) ++
               (word64ToBeBytes 0#64 ++ word64ToBeBytes 0#64) by simp [List.append_assoc]]
      rw [hget_app (word64ToBeBytes st.e ++ word64ToBeBytes st.f) (word64ToBeBytes 0#64 ++ word64ToBeBytes 0#64) (i - 32),
          hget_app (word64ToBeBytes st.a ++ word64ToBeBytes st.b ++ word64ToBeBytes st.c ++ word64ToBeBytes st.d)
            (word64ToBeBytes st.e ++ word64ToBeBytes st.f) i, hl1, hl2]
      have h16 : i - 32 < 16 := by omega
      simp [c, h16]
  constructor
  · apply list_eq_of_getD 0#8
    · rw [dmemUnmaskedBytes_length]; unfold sha384StateToBeBytes; simp [hlen8]
    · intro i hi
      rw [dmemUnmaskedBytes_length] at hi
      rw [dmemUnmaskedBytes_getD dm w0 w1 48 i hi]
      exact hbyte48 i hi
  · intro i hlo hhi
    have hshift : dmemUnmaskedByte dm w0 w1 i = dmemUnmaskedByte dm (w0 + 8) (w1 + 8) (i - 32) := by
      unfold dmemUnmaskedByte
      rw [show 4 * w0 + i = 4 * (w0 + 8) + (i - 32) by omega,
          show 4 * w1 + i = 4 * (w1 + 8) + (i - 32) by omega]
    rw [hshift, dmemUnmaskedByte_of_wdr dm (w0 + 8) (w1 + 8) (i - 32) (by omega), h1, ← hbs0,
        byte_of_packLanes64_bswap64 _ _ _ _ (i - 32) (by omega)]
    rw [show (word64ToBeBytes st.e ++ word64ToBeBytes st.f ++ word64ToBeBytes 0#64 ++ word64ToBeBytes 0#64) =
             (word64ToBeBytes st.e ++ word64ToBeBytes st.f) ++
             (word64ToBeBytes 0#64 ++ word64ToBeBytes 0#64) by simp [List.append_assoc]]
    have hl2 : (word64ToBeBytes st.e ++ word64ToBeBytes st.f).length = 16 := by simp [hlen8]
    rw [hget_app, hl2]; simp only [show ¬(i - 32 < 16) by omega, ite_false]
    have h0b : word64ToBeBytes 0#64 ++ word64ToBeBytes 0#64 = List.replicate 16 (0#8 : Byte) := by decide
    rw [h0b, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [show i - 32 - 16 < 16 by omega]

-- Local stepping helper (mirrors Sha384Subroutines)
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
-- 1. `remask_shared_wdr_384` (pc 341..356, 16 insns)
-- ============================================================================

private theorem remask384_p1 (o : Oracles) (s : State) (src0 dst0 : Nat)
    (hsrc0 : src0 < 1024) (hdst0 : dst0 < 1024)
    (hpc : s.pc = 341) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 341 356)
    (hx8 : s.gprs 8 = BitVec.ofNat 32 (4 * src0))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * dst0)) :
    let s1 := runN hkdf384Prog o 8 s
    s1.pc = 349 ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧
    s1.wregs 22 = s.wregs 22 ∧
    s1.dmem = dmemWriteWdr s.dmem dst0 (dmemReadWdr s.dmem src0 ^^^ s.wregs 22 ^^^ s1.wregs 11) ∧
    s1.gprs 3 = 21#32 ∧ s1.gprs 4 = 11#32 ∧
    s1.gprs 8 = BitVec.ofNat 32 (4 * (src0 + 8)) ∧
    s1.gprs 10 = BitVec.ofNat 32 (4 * (dst0 + 8)) ∧
    (∀ r : RegIdx, r ≠ 3 → r ≠ 4 → r ≠ 8 → r ≠ 10 → s1.gprs r = s.gprs r) := by
  dsimp only
  rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdf384Prog_341)
        (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_342)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep384 step_bnWsrr_urnd hkdf384Prog_343 hls
  rw [runN_succ, step_bnLid_incS (hp := hkdf384Prog_344)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep384 step_bnXor hkdf384Prog_345 hls
  sstep384 step_bnXor hkdf384Prog_346 hls
  rw [runN_succ, step_bnSid_incS1 (hp := hkdf384Prog_347)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep384 step_bnWsrr_urnd hkdf384Prog_348 hls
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

private theorem remask384_p2 (o : Oracles) (s1 : State) (src1 dst1 : Nat) (retPc : Nat) (cs : List Nat)
    (hsrc1 : src1 < 1024) (hdst1 : dst1 < 1024)
    (hpc1 : s1.pc = 349) (hh1 : s1.halted = false) (hf1 : s1.faulted = false)
    (hcs1 : s1.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls1 : LoopEndOutside s1.loopStack 341 356)
    (hx3 : s1.gprs 3 = 21#32)
    (hx9 : s1.gprs 9 = BitVec.ofNat 32 (4 * src1))
    (hx11 : s1.gprs 11 = BitVec.ofNat 32 (4 * dst1)) :
    let s2 := runN hkdf384Prog o 8 s1
    s2.pc = retPc ∧ s2.halted = false ∧ s2.faulted = false ∧
    s2.callStack = cs ∧ s2.loopStack = s1.loopStack ∧
    s2.wregs 22 = s1.wregs 22 ∧
    s2.dmem = dmemWriteWdr s1.dmem dst1 (dmemReadWdr s1.dmem src1 ^^^ s1.wregs 11) ∧
    s2.gprs 9 = BitVec.ofNat 32 (4 * (src1 + 8)) ∧
    s2.gprs 11 = BitVec.ofNat 32 (4 * (dst1 + 8)) ∧
    (∀ r : RegIdx, r ≠ 9 → r ≠ 11 → s2.gprs r = s1.gprs r) := by
  dsimp only
  rw [runN_succ, step_bnXor hh1 hf1 (by rw [hpc1]; exact hkdf384Prog_349)
        (loopEndNe_of_outside hls1 (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
  dsimp only [setFlags, getFlags, shiftWord256, advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd, BitVec.shiftLeft_zero]
  rw [runN_succ, step_bnLid_incS (hp := hkdf384Prog_350)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1 (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep384 step_bnXor hkdf384Prog_351 hls1
  rw [runN_succ, step_bnSid_incS1 (hp := hkdf384Prog_352)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1 (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep384 step_bnWsrr_urnd hkdf384Prog_353 hls1
  sstep384 step_bnWsrr_urnd hkdf384Prog_354 hls1
  sstep384 step_bnXor hkdf384Prog_355 hls1
  rw [runN_succ, step_ret (hp := hkdf384Prog_356)]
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

theorem remask_shared_wdr_384_spec (o : Oracles) (s : State)
    (src0 src1 dst0 dst1 retPc : Nat) (cs : List Nat)
    (hsrc0 : src0 < 1024) (hsrc1 : src1 < 1024) (hdst0 : dst0 < 1024) (hdst1 : dst1 < 1024)
    (hdisj_s1 : dst0 + 8 ≤ src1 ∨ src1 + 8 ≤ dst0)
    (hdisj_d : dst0 + 8 ≤ dst1 ∨ dst1 + 8 ≤ dst0)
    (hpc : s.pc = pc_remask_shared_wdr_384)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 341 356)
    (hx8 : s.gprs 8 = BitVec.ofNat 32 (4 * src0))
    (hx9 : s.gprs 9 = BitVec.ofNat 32 (4 * src1))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * dst0))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * dst1)) :
    let s' := runN hkdf384Prog o 16 s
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
  have h1 := remask384_p1 o s src0 dst0 hsrc0 hdst0 hpc hhalt hfault hls hx8 hx10
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hw22_1, hdm1, hx3_1, _hx4_1, hx8_1, hx10_1, hg1⟩
  have h2 := remask384_p2 o _ src1 dst1 retPc cs hsrc1 hdst1 hpc1 hh1 hf1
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
-- 2. `mask_unmasked_wdr_xor_w22_384` (pc 358..370, 13 insns) & `mask_unmasked_wdr_384` (pc 357..370, 14 insns)
-- ============================================================================

private theorem mask384_p1 (o : Oracles) (s : State) (src dst0 : Nat)
    (hsrc : src < 1024) (hdst0 : dst0 < 1024)
    (hpc : s.pc = 358) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : LoopEndOutside s.loopStack 357 370)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * src))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * dst0)) :
    let s1 := runN hkdf384Prog o 7 s
    s1.pc = 365 ∧ s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.loopStack = s.loopStack ∧
    s1.wregs 22 = s.wregs 22 ∧
    s1.dmem = dmemWriteWdr s.dmem dst0 (dmemReadWdr s.dmem src ^^^ s.wregs 22 ^^^ s1.wregs 11) ∧
    s1.gprs 4 = 11#32 ∧
    s1.gprs 2 = BitVec.ofNat 32 (4 * (src + 8)) ∧
    s1.gprs 10 = BitVec.ofNat 32 (4 * (dst0 + 8)) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 10 → s1.gprs r = s.gprs r) := by
  dsimp only
  rw [runN_succ, step_addi_reg hh hf (by rw [hpc]; exact hkdf384Prog_358)
        (by decide) (by decide) (by decide)
        (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_addi_reg (hp := hkdf384Prog_359)]
  rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  rw [runN_succ, step_bnLid_incS (hp := hkdf384Prog_360)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep384 step_bnXor hkdf384Prog_361 hls
  sstep384 step_bnWsrr_urnd hkdf384Prog_362 hls
  sstep384 step_bnXor hkdf384Prog_363 hls
  rw [runN_succ, step_bnSid_incS1 (hp := hkdf384Prog_364)]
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

private theorem mask384_p2 (o : Oracles) (s1 : State) (dst1 retPc : Nat) (cs : List Nat)
    (hdst1 : dst1 < 1024)
    (hpc1 : s1.pc = 365) (hh1 : s1.halted = false) (hf1 : s1.faulted = false)
    (hcs1 : s1.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls1 : LoopEndOutside s1.loopStack 357 370)
    (hx4 : s1.gprs 4 = 11#32)
    (hx11 : s1.gprs 11 = BitVec.ofNat 32 (4 * dst1)) :
    let s2 := runN hkdf384Prog o 6 s1
    s2.pc = retPc ∧ s2.halted = false ∧ s2.faulted = false ∧
    s2.callStack = cs ∧ s2.loopStack = s1.loopStack ∧
    s2.wregs 22 = s1.wregs 22 ∧
    s2.dmem = dmemWriteWdr s1.dmem dst1 (s1.wregs 11) ∧
    s2.gprs 11 = BitVec.ofNat 32 (4 * (dst1 + 8)) ∧
    (∀ r : RegIdx, r ≠ 11 → s2.gprs r = s1.gprs r) := by
  dsimp only
  rw [runN_succ, step_bnWsrr_urnd hh1 hf1 (by rw [hpc1]; exact hkdf384Prog_365)
        (loopEndNe_of_outside hls1 (by rw [hpc1]; decide) (by rw [hpc1]; decide))]
  dsimp only [advanceMai]; rw [hpc1]; simp only [Nat.reduceAdd]
  sstep384 step_bnXor hkdf384Prog_366 hls1
  rw [runN_succ, step_bnSid_incS1 (hp := hkdf384Prog_367)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls1 (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep384 step_bnWsrr_urnd hkdf384Prog_368 hls1
  sstep384 step_bnXor hkdf384Prog_369 hls1
  rw [runN_succ, step_ret (hp := hkdf384Prog_370)]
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

theorem mask_unmasked_wdr_xor_w22_384_spec (o : Oracles) (s : State)
    (src dst0 dst1 retPc : Nat) (cs : List Nat)
    (hsrc : src < 1024) (hdst0 : dst0 < 1024) (hdst1 : dst1 < 1024)
    (hdisj : dst0 + 8 ≤ dst1 ∨ dst1 + 8 ≤ dst0)
    (hpc : s.pc = pc_mask_unmasked_wdr_xor_w22_384)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 357 370)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * src))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * dst0))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * dst1)) :
    let s' := runN hkdf384Prog o 13 s
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.wregs 22 = s.wregs 22 ∧
    dmemReadWdr s'.dmem dst0 ^^^ dmemReadWdr s'.dmem dst1 = dmemReadWdr s.dmem src ^^^ s.wregs 22 ∧
    (∀ i : Nat, (i < dst0 ∨ dst0 + 8 ≤ i) → (i < dst1 ∨ dst1 + 8 ≤ i) → s'.dmem i = s.dmem i) ∧
    s'.gprs 2 = BitVec.ofNat 32 (4 * (src + 8)) ∧
    s'.gprs 10 = BitVec.ofNat 32 (4 * (dst0 + 8)) ∧
    s'.gprs 11 = BitVec.ofNat 32 (4 * (dst1 + 8)) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 10 → r ≠ 11 → s'.gprs r = s.gprs r) := by
  dsimp only
  rw [show (13 : Nat) = 7 + 6 from rfl, runN_add]
  have h1 := mask384_p1 o s src dst0 hsrc hdst0 hpc hhalt hfault hls hx2 hx10
  dsimp only at h1
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hw22_1, hdm1, hx4_1, hx2_1, hx10_1, hg1⟩
  have h2 := mask384_p2 o _ dst1 retPc cs hdst1 hpc1 hh1 hf1
    (by rw [hcs1, hcs]) hret (by rw [hls1]; exact hls) hx4_1
    (by rw [hg1 11 (by decide) (by decide) (by decide) (by decide), hx11])
  dsimp only at h2
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hw22_2, hdm2, hx11_2, hg2⟩
  refine ⟨hpc2, hh2, hf2, hcs2, by rw [hls2, hls1], by rw [hw22_2, hw22_1], ?_, ?_,
          by rw [hg2 2 (by decide), hx2_1],
          by rw [hg2 10 (by decide), hx10_1], hx11_2,
          fun r h2 h3 h4 h10 h11 => by rw [hg2 r h11, hg1 r h2 h3 h4 h10]⟩
  · rw [hdm2, dmemReadWdr_writeWdr_disjoint _ _ _ _ hdisj, dmemReadWdr_writeWdr,
        hdm1, dmemReadWdr_writeWdr]
    have hx : ∀ a c r : Word256, (a ^^^ c ^^^ r) ^^^ r = a ^^^ c := by intro a c r; bv_decide
    exact hx _ _ _
  · intro i hi0 hi1
    rw [hdm2, dmemWriteWdr_out_range _ dst1 i _ hi1, hdm1, dmemWriteWdr_out_range _ dst0 i _ hi0]

theorem mask_unmasked_wdr_384_spec (o : Oracles) (s : State)
    (src dst0 dst1 retPc : Nat) (cs : List Nat)
    (hsrc : src < 1024) (hdst0 : dst0 < 1024) (hdst1 : dst1 < 1024)
    (hdisj : dst0 + 8 ≤ dst1 ∨ dst1 + 8 ≤ dst0)
    (hpc : s.pc = pc_mask_unmasked_wdr_384)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 357 370)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * src))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * dst0))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * dst1)) :
    let s' := runN hkdf384Prog o 14 s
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
      let s1 := runN hkdf384Prog o 1 s
      s1.pc = pc_mask_unmasked_wdr_xor_w22_384 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.gprs = s.gprs ∧ s1.wregs 22 = 0#256 := by
    dsimp only
    rw [runN_succ, step_bnXor hhalt hfault (by rw [hpc]; exact hkdf384Prog_357)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    rw [runN_zero]; dsimp only [setFlags, getFlags, shiftWord256, advanceMai]
    rw [hpc]
    exact ⟨rfl, rfl, rfl, hcs, rfl, rfl, rfl, by simp [setW]⟩
  dsimp only at h0
  rcases h0 with ⟨hpc0, hh0, hf0, hcs0, hls0, hdm0, hg0, hw22_0⟩
  have hrest := mask_unmasked_wdr_xor_w22_384_spec o (runN hkdf384Prog o 1 s) src dst0 dst1 retPc cs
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
-- 3. `reverse_and_bswap64_to_w0` (pc 409..419 + bswap64_w0, 33 insns)
-- ============================================================================

private def reverseStep64 (p : Word256 × Word256) : Word256 × Word256 :=
  let w0' := bnRshiOp p.1 p.1 192
  (w0', bnRshiOp w0' p.2 64)

private theorem rev64_loop_step (o : Oracles) (s : State) (k : Nat) (rest : List LoopFrame)
    (hk : 1 ≤ k)
    (hpc : s.pc = 413) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 413, endPc := 414, itersLeft := k } :: rest) :
    let s1 := runN hkdf384Prog o 2 s
    s1.pc = (if k > 1 then 413 else 415) ∧
    s1.loopStack = (if k > 1 then { startPc := 413, endPc := 414, itersLeft := k - 1 } :: rest else rest) ∧
    s1.halted = false ∧ s1.faulted = false ∧
    s1.callStack = s.callStack ∧ s1.dmem = s.dmem ∧ s1.gprs = s.gprs ∧
    (s1.wregs 0, s1.wregs 24) = reverseStep64 (s.wregs 0, s.wregs 24) ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 24 → s1.wregs r = s.wregs r) := by
  dsimp only
  have hne : LoopEndNe s.loopStack s.pc := by rw [hls, hpc]; simp [LoopEndNe]
  rw [runN_succ, step_bnRshi hh hf (by rw [hpc]; exact hkdf384Prog_413) hne]
  dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
  by_cases hgt : k > 1
  · rw [runN_succ, step_bnRshi_loopEnd_gt1 (f := { startPc := 413, endPc := 414, itersLeft := k }) (rest := rest) (hp := hkdf384Prog_414)]
    rotate_left; rfl; rfl; exact hls; rfl; exact hgt
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [hgt], by simp [hgt], rfl, rfl, rfl, rfl, rfl, ?_,
            fun r h0 h24 => by simp [setW, h0, h24]⟩
    simp [setW, reverseStep64]
  · have heq : k = 1 := by omega
    rw [runN_succ, step_bnRshi_loopEnd_eq1 (f := { startPc := 413, endPc := 414, itersLeft := k }) (rest := rest) (hp := hkdf384Prog_414)]
    rotate_left; rfl; rfl; exact hls; rfl; exact heq
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [hgt], by simp [hgt], rfl, rfl, rfl, rfl, rfl, ?_,
            fun r h0 h24 => by simp [setW, h0, h24]⟩
    simp [setW, reverseStep64]

private theorem rev64_loop4 (o : Oracles) (s : State) (rest : List LoopFrame)
    (hpc : s.pc = 413) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 413, endPc := 414, itersLeft := 4 } :: rest) :
    let s' := runN hkdf384Prog o 8 s
    s'.pc = 415 ∧ s'.loopStack = rest ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.dmem = s.dmem ∧ s'.gprs = s.gprs ∧
    s'.wregs 24 = (reverseStep64 (reverseStep64 (reverseStep64 (reverseStep64 (s.wregs 0, s.wregs 24))))).2 ∧
    (∀ r : RegIdx, r ≠ 0 → r ≠ 24 → s'.wregs r = s.wregs r) := by
  dsimp only
  rw [show (8 : Nat) = 2 + 2 + 2 + 2 from rfl,
      runN_add (a := 2 + 2 + 2), runN_add (a := 2 + 2), runN_add (a := 2)]
  have h1 := rev64_loop_step o s 4 rest (by omega) hpc hh hf hls
  dsimp only at h1; rcases h1 with ⟨hpc1, hls1, hh1, hf1, hcs1, hdm1, hg1, hr1, hw1⟩
  have h2 := rev64_loop_step o _ 3 rest (by omega) (by simpa using hpc1) hh1 hf1 (by simpa using hls1)
  dsimp only at h2; rcases h2 with ⟨hpc2, hls2, hh2, hf2, hcs2, hdm2, hg2, hr2, hw2⟩
  have h3 := rev64_loop_step o _ 2 rest (by omega) (by simpa using hpc2) hh2 hf2 (by simpa using hls2)
  dsimp only at h3; rcases h3 with ⟨hpc3, hls3, hh3, hf3, hcs3, hdm3, hg3, hr3, hw3⟩
  have h4 := rev64_loop_step o _ 1 rest (by omega) (by simpa using hpc3) hh3 hf3 (by simpa using hls3)
  dsimp only at h4; rcases h4 with ⟨hpc4, hls4, hh4, hf4, hcs4, hdm4, hg4, hr4, hw4⟩
  refine ⟨by simpa using hpc4, by simpa using hls4, hh4, hf4,
          by rw [hcs4, hcs3, hcs2, hcs1],
          by rw [hdm4, hdm3, hdm2, hdm1],
          by rw [hg4, hg3, hg2, hg1],
          ?_,
          fun r h0 h24 => by rw [hw4 r h0 h24, hw3 r h0 h24, hw2 r h0 h24, hw1 r h0 h24]⟩
  have hpair := hr4.trans (congrArg reverseStep64 (hr3.trans (congrArg reverseStep64
    (hr2.trans (congrArg reverseStep64 hr1)))))
  exact congrArg Prod.snd hpair

theorem reverse_and_bswap64_to_w0_spec (o : Oracles) (s : State)
    (src retPc : Nat) (cs : List Nat)
    (hsrc : src < 1024)
    (hpc : s.pc = pc_reverse_and_bswap64_to_w0)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 409 490)
    (hw8 : s.wregs 8 = bswap32MaskVal)
    (hw9 : s.wregs 9 = swap32In64MaskVal)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * src)) :
    let s' := runN hkdf384Prog o 33 s
    let v := dmemReadWdr s.dmem src
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    s'.dmem = s.dmem ∧
    s'.wregs 0 = packLanes64 (bswap64 (getLane64 v 3)) (bswap64 (getLane64 v 2))
                             (bswap64 (getLane64 v 1)) (bswap64 (getLane64 v 0)) ∧
    s'.wregs 8 = bswap32MaskVal ∧ s'.wregs 9 = swap32In64MaskVal ∧
    s'.wregs 25 = s.wregs 25 ∧ s'.wregs 31 = 0#256 ∧
    s'.gprs 3 = 0#32 ∧
    (∀ r : RegIdx, r ≠ 3 → s'.gprs r = s.gprs r) := by
  change s.pc = 409 at hpc
  dsimp only
  rw [show (33 : Nat) = 4 + 8 + 2 + 16 + 3 from rfl,
      runN_add (a := 4 + 8 + 2 + 16),
      runN_add (a := 4 + 8 + 2),
      runN_add (a := 4 + 8),
      runN_add (a := 4)]
  -- 4 insns: 409..412
  have h1 :
      let s1 := runN hkdf384Prog o 4 s
      s1.pc = 413 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = retPc :: cs ∧
      s1.loopStack = { startPc := 413, endPc := 414, itersLeft := 4 } :: s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.wregs 0 = dmemReadWdr s.dmem src ∧
      s1.wregs 8 = bswap32MaskVal ∧ s1.wregs 9 = swap32In64MaskVal ∧
      s1.wregs 25 = s.wregs 25 ∧ s1.gprs 3 = 0#32 ∧
      (∀ r : RegIdx, r ≠ 3 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_addi_reg hhalt hfault (by rw [hpc]; exact hkdf384Prog_409)
          (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_410)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    sstep384 step_bnWsrr_urnd hkdf384Prog_411 hls
    rw [runN_succ, step_loopi (hp := hkdf384Prog_412)]
    rotate_left; rfl; rfl; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)); decide
    rw [runN_zero]; dsimp only [advanceMai]
    have ha : addrOffset (BitVec.ofNat 32 (4 * src)) 0 / 4 = src := addrOffset_word_zero src hsrc
    refine ⟨rfl, rfl, rfl, hcs, rfl, rfl, ?_, by simp [setW, setX, hw8], by simp [setW, setX, hw9],
            by simp [setW, setX], by simp [setX], fun r h3 => by simp [setX, h3]⟩
    simp [setW, setX, hx2, ha]
  dsimp only at h1
  rcases (⟨runN hkdf384Prog o 4 s, rfl⟩ : ∃ x, runN hkdf384Prog o 4 s = x) with ⟨s1, hs1_eq⟩
  rw [hs1_eq] at h1 ⊢
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hw0_1, hw8_1, hw9_1, hw25_1, hx3_1, hg1⟩
  -- 8 insns: loop4
  have h2 := rev64_loop4 o s1 s.loopStack hpc1 hh1 hf1 hls1
  dsimp only at h2
  rcases (⟨runN hkdf384Prog o 8 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 8 s1 = x) with ⟨s2, hs2_eq⟩
  rw [hs2_eq] at h2 ⊢
  rcases h2 with ⟨hpc2, hls2, hh2, hf2, hcs2, hdm2, hg2, hw24_2, hwr2⟩
  -- 2 insns: 415 (bn.mov w0, w24) + 416 (jal x1, 475)
  have hls2' : LoopEndOutside s2.loopStack 409 490 := hls2 ▸ hls
  have h3 :
      let s3 := runN hkdf384Prog o 2 s2
      s3.pc = pc_bswap64_w0 ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = 417 :: retPc :: cs ∧ s3.loopStack = s.loopStack ∧
      s3.dmem = s.dmem ∧ s3.gprs = s2.gprs ∧
      s3.wregs 0 = s2.wregs 24 ∧
      s3.wregs 8 = bswap32MaskVal ∧ s3.wregs 9 = swap32In64MaskVal ∧
      s3.wregs 25 = s.wregs 25 := by
    dsimp only
    rw [runN_succ, step_bnMov hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_415)
          (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    dsimp only [advanceMai]; rw [hpc2]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_416)]
    · rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcs2, hcs1], hls2, hdm2.trans hdm1, rfl,
              by simp [setW],
              by simp [setW, hwr2 8 (by decide) (by decide), hw8_1],
              by simp [setW, hwr2 9 (by decide) (by decide), hw9_1],
              by simp [setW, hwr2 25 (by decide) (by decide), hw25_1]⟩
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide)
  dsimp only at h3
  rcases (⟨runN hkdf384Prog o 2 s2, rfl⟩ : ∃ x, runN hkdf384Prog o 2 s2 = x) with ⟨s3, hs3_eq⟩
  rw [hs3_eq] at h3 ⊢
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hg3, hw0_3, hw8_3, hw9_3, hw25_3⟩
  -- 16 insns: bswap64_w0
  have h4 := bswap64_w0_spec o s3 417 (retPc :: cs) hpc3 hh3 hf3 hcs3 (by decide)
    (by rw [hls3]; exact loopEndOutside_mono hls (by decide) (by decide)) hw8_3 hw9_3
  dsimp only at h4
  rcases (⟨runN hkdf384Prog o 16 s3, rfl⟩ : ∃ x, runN hkdf384Prog o 16 s3 = x) with ⟨s4, hs4_eq⟩
  rw [hs4_eq] at h4 ⊢
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, hg4, _ic4, hw0_4, hwr4⟩
  -- 3 insns: 417 (bn.wsrr w24, URND), 418 (bn.xor w31, w31, w31), 419 (ret)
  have hls4' : LoopEndOutside s4.loopStack 409 490 := by rw [hls4, hls3]; exact hls
  rw [runN_succ, step_bnWsrr_urnd hh4 hf4 (by rw [hpc4]; exact hkdf384Prog_417)
        (loopEndNe_of_outside hls4' (by rw [hpc4]; decide) (by rw [hpc4]; decide))]
  dsimp only [advanceMai]; rw [hpc4]; simp only [Nat.reduceAdd]
  sstep384 step_bnXor hkdf384Prog_418 hls4'
  rw [runN_succ, step_ret (hp := hkdf384Prog_419)]
  · rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨rfl, rfl, rfl, rfl, by rw [hls4, hls3], hdm4.trans hdm3, ?_,
            by simp [setW, hwr4 8 (by decide) (by decide) (by decide) (by decide) (by decide), hw8_3],
            by simp [setW, hwr4 9 (by decide) (by decide) (by decide) (by decide) (by decide), hw9_3],
            by simp [setW, hwr4 25 (by decide) (by decide) (by decide) (by decide) (by decide), hw25_3],
            by simp [setW],
            by rw [hg4, hg3, hg2, hx3_1],
            fun r h3 => by rw [hg4, hg3, hg2, hg1 r h3]⟩
    simp only [setW, show (0 : RegIdx) ≠ 31 by decide, show (0 : RegIdx) ≠ 24 by decide, ite_false]
    rw [hw0_4, hw0_3, hw24_2, hw0_1]
    exact reverse_and_bswap64_alg (dmemReadWdr s.dmem src) (s1.wregs 24)
  · rfl
  · rfl
  · exact hcs4
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide)

-- ============================================================================
-- 4. `state_to_be_masked_sha384` (pc 371..408, 170 insns)
-- ============================================================================

private theorem rev_bswap64_xor (a b : Word256) :
    packLanes64 (bswap64 (getLane64 a 3)) (bswap64 (getLane64 a 2))
                (bswap64 (getLane64 a 1)) (bswap64 (getLane64 a 0)) ^^^
    packLanes64 (bswap64 (getLane64 b 3)) (bswap64 (getLane64 b 2))
                (bswap64 (getLane64 b 1)) (bswap64 (getLane64 b 0)) =
    packLanes64 (bswap64 (getLane64 (a ^^^ b) 3)) (bswap64 (getLane64 (a ^^^ b) 2))
                (bswap64 (getLane64 (a ^^^ b) 1)) (bswap64 (getLane64 (a ^^^ b) 0)) := by
  unfold packLanes64 bswap64 getLane64
  bv_decide

theorem state_to_be_masked_sha384_spec (o : Oracles) (s : State)
    (dst0 dst1 retPc : Nat) (cs : List Nat) (st : Sha384State)
    (hdst0 : dst0 + 16 ≤ 720) (hdst1 : dst1 + 16 ≤ 720)
    (hdisj : dst0 + 16 ≤ dst1 ∨ dst1 + 16 ≤ dst0)
    (hpc : s.pc = pc_state_to_be_masked_sha384)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 371 490)
    (hdata : DataIntact384 s.dmem)
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * dst0))
    (hx13 : s.gprs 13 = BitVec.ofNat 32 (4 * dst1))
    (hefgh : dmemReadWdr s.dmem word_state_s0 ^^^ dmemReadWdr s.dmem word_state_s1 = packSha384Efgh st)
    (habcd : dmemReadWdr s.dmem (word_state_s0 + 8) ^^^ dmemReadWdr s.dmem (word_state_s1 + 8) = packSha384Abcd st) :
    let s' := runN hkdf384Prog o 170 s
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    dmemReadWdr s'.dmem dst0 ^^^ dmemReadWdr s'.dmem dst1 =
      packLanes64 (bswap64 st.a) (bswap64 st.b) (bswap64 st.c) (bswap64 st.d) ∧
    dmemReadWdr s'.dmem (dst0 + 8) ^^^ dmemReadWdr s'.dmem (dst1 + 8) =
      packLanes64 (bswap64 st.e) (bswap64 st.f) 0#64 0#64 ∧
    (∀ i : Nat, (i < dst0 ∨ dst0 + 16 ≤ i) → (i < dst1 ∨ dst1 + 16 ≤ i) → s'.dmem i = s.dmem i) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → s'.gprs r = s.gprs r) := by
  change s.pc = 371 at hpc
  dsimp only
  rw [show (170 : Nat) = 12 + 33 + 6 + 33 + 6 + 33 + 7 + 33 + 7 from rfl,
      runN_add (a := 12 + 33 + 6 + 33 + 6 + 33 + 7 + 33),
      runN_add (a := 12 + 33 + 6 + 33 + 6 + 33 + 7),
      runN_add (a := 12 + 33 + 6 + 33 + 6 + 33),
      runN_add (a := 12 + 33 + 6 + 33 + 6),
      runN_add (a := 12 + 33 + 6 + 33),
      runN_add (a := 12 + 33 + 6),
      runN_add (a := 12 + 33),
      runN_add (a := 12)]
  -- Chunk 1: 371..382 (12 insns)
  have h1 :
      let s1 := runN hkdf384Prog o 12 s
      s1.pc = pc_reverse_and_bswap64_to_w0 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 383 :: retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.wregs 8 = bswap32MaskVal ∧ s1.wregs 9 = swap32In64MaskVal ∧
      s1.gprs 2 = BitVec.ofNat 32 (4 * (word_state_s0 + 8)) ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdf384Prog_371) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_372)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_373)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_374)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_375)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_376)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_377)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_378)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_379)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_380)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_381)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_382)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have ha8 : addrOffset (0x000000c0#32) 0 / 4 = word_bswap32_mask := by decide
      have ha9 : addrOffset (0x000000e0#32) 0 / 4 = word_swap32_in_64_mask := by decide
      refine ⟨rfl, rfl, rfl, by rw [hcs], rfl, rfl, ?_, ?_, by simp [setX]; decide,
              fun r h2 h3 => by simp [setX, h2, h3]⟩
      · simp [setW, setX, ha8, dataIntact384_bswap32_mask hdata]
      · simp [setW, setX, ha9, dataIntact384_swap32_in_64_mask hdata]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only at h1
  rcases (⟨runN hkdf384Prog o 12 s, rfl⟩ : ∃ x, runN hkdf384Prog o 12 s = x) with ⟨s1, hs1_eq⟩
  rw [hs1_eq] at h1 ⊢
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hw8_1, hw9_1, hx2_1, hg1⟩
  -- Call 1: abcd_s0 (33 insns)
  have h2 := reverse_and_bswap64_to_w0_spec o s1 (word_state_s0 + 8) 383 (retPc :: cs) (by decide)
    hpc1 hh1 hf1 hcs1 (by decide) (by rw [hls1]; exact loopEndOutside_mono hls (by decide) (by decide))
    hw8_1 hw9_1 hx2_1
  dsimp only at h2
  rcases (⟨runN hkdf384Prog o 33 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 33 s1 = x) with ⟨s2, hs2_eq⟩
  rw [hs2_eq] at h2 ⊢
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hdm2, hw0_2, hw8_2, hw9_2, _hw25_2, _hw31_2, hx3_2, hg2⟩
  -- Chunk 2: 383..388 (6 insns)
  let abcd0 := dmemReadWdr s.dmem (word_state_s0 + 8)
  let abcd1 := dmemReadWdr s.dmem (word_state_s1 + 8)
  let efgh0 := dmemReadWdr s.dmem word_state_s0
  let efgh1 := dmemReadWdr s.dmem word_state_s1
  have hls2' : LoopEndOutside s2.loopStack 371 490 := by rw [hls2, hls1]; exact hls
  have h3 :
      let s3 := runN hkdf384Prog o 6 s2
      s3.pc = pc_reverse_and_bswap64_to_w0 ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = 389 :: retPc :: cs ∧ s3.loopStack = s.loopStack ∧
      s3.dmem = dmemWriteWdr s.dmem dst0 (s2.wregs 0) ∧
      s3.wregs 8 = bswap32MaskVal ∧ s3.wregs 9 = swap32In64MaskVal ∧
      s3.gprs 2 = BitVec.ofNat 32 (4 * (word_state_s1 + 8)) ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → s3.gprs r = s.gprs r) := by
    dsimp only
    have hx12_2 : s2.gprs 12 = BitVec.ofNat 32 (4 * dst0) := by
      rw [hg2 12 (by decide), hg1 12 (by decide) (by decide), hx12]
    rw [runN_succ, step_bnSid_noinc hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_383)
          (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls2' (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    dsimp only [advanceMai]; rw [hpc2]; simp only [Nat.reduceAdd]
    sstep384 step_bnWsrr_urnd hkdf384Prog_384 hls2'
    rw [runN_succ, step_lui (hp := hkdf384Prog_385)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_386)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_387)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_388)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have ha_d0 : addrOffset (BitVec.ofNat 32 (4 * dst0)) 0 / 4 = dst0 := addrOffset_word_zero dst0 (by omega)
      refine ⟨rfl, rfl, rfl, by rw [hcs2], by rw [hls2, hls1], ?_,
              by simp [setW, hw8_2], by simp [setW, hw9_2], by simp [setX]; decide,
              fun r h2 h3 => by simp [setX, h2]; rw [hg2 r h3, hg1 r h2 h3]⟩
      simp [hx3_2, hx12_2, ha_d0, hdm2, hdm1]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls2' (by decide) (by decide)
  dsimp only at h3
  rcases (⟨runN hkdf384Prog o 6 s2, rfl⟩ : ∃ x, runN hkdf384Prog o 6 s2 = x) with ⟨s3, hs3_eq⟩
  rw [hs3_eq] at h3 ⊢
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hw8_3, hw9_3, hx2_3, hg3⟩
  -- Call 2: abcd_s1 (33 insns)
  have h4 := reverse_and_bswap64_to_w0_spec o s3 (word_state_s1 + 8) 389 (retPc :: cs) (by decide)
    hpc3 hh3 hf3 hcs3 (by decide) (by rw [hls3]; exact loopEndOutside_mono hls (by decide) (by decide))
    hw8_3 hw9_3 hx2_3
  dsimp only at h4
  rcases (⟨runN hkdf384Prog o 33 s3, rfl⟩ : ∃ x, runN hkdf384Prog o 33 s3 = x) with ⟨s4, hs4_eq⟩
  rw [hs4_eq] at h4 ⊢
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, hdm4, hw0_4, hw8_4, hw9_4, _hw25_4, _hw31_4, hx3_4, hg4⟩
  -- Chunk 3: 389..394 (6 insns)
  have hls4' : LoopEndOutside s4.loopStack 371 490 := by rw [hls4, hls3]; exact hls
  have h5 :
      let s5 := runN hkdf384Prog o 6 s4
      s5.pc = pc_reverse_and_bswap64_to_w0 ∧ s5.halted = false ∧ s5.faulted = false ∧
      s5.callStack = 395 :: retPc :: cs ∧ s5.loopStack = s.loopStack ∧
      s5.dmem = dmemWriteWdr s3.dmem dst1 (s4.wregs 0) ∧
      s5.wregs 8 = bswap32MaskVal ∧ s5.wregs 9 = swap32In64MaskVal ∧
      s5.gprs 2 = BitVec.ofNat 32 (4 * word_state_s0) ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → s5.gprs r = s.gprs r) := by
    dsimp only
    have hx13_4 : s4.gprs 13 = BitVec.ofNat 32 (4 * dst1) := by
      rw [hg4 13 (by decide), hg3 13 (by decide) (by decide), hx13]
    rw [runN_succ, step_bnSid_noinc hh4 hf4 (by rw [hpc4]; exact hkdf384Prog_389)
          (by decide) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls4' (by rw [hpc4]; decide) (by rw [hpc4]; decide))]
    dsimp only [advanceMai]; rw [hpc4]; simp only [Nat.reduceAdd]
    sstep384 step_bnWsrr_urnd hkdf384Prog_390 hls4'
    sstep384 step_bnWsrr_urnd hkdf384Prog_391 hls4'
    rw [runN_succ, step_lui (hp := hkdf384Prog_392)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_393)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_394)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have ha_d1 : addrOffset (BitVec.ofNat 32 (4 * dst1)) 0 / 4 = dst1 := addrOffset_word_zero dst1 (by omega)
      refine ⟨rfl, rfl, rfl, by rw [hcs4], by rw [hls4, hls3], ?_,
              by simp [setW, hw8_4], by simp [setW, hw9_4], by simp [setX]; decide,
              fun r h2 h3 => by simp [setX, h2]; rw [hg4 r h3, hg3 r h2 h3]⟩
      simp [hx3_4, hx13_4, ha_d1, hdm4]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide)
  dsimp only at h5
  rcases (⟨runN hkdf384Prog o 6 s4, rfl⟩ : ∃ x, runN hkdf384Prog o 6 s4 = x) with ⟨s5, hs5_eq⟩
  rw [hs5_eq] at h5 ⊢
  rcases h5 with ⟨hpc5, hh5, hf5, hcs5, hls5, hdm5, hw8_5, hw9_5, hx2_5, hg5⟩
  -- Call 3: efgh_s0 (33 insns)
  have h6 := reverse_and_bswap64_to_w0_spec o s5 word_state_s0 395 (retPc :: cs) (by decide)
    hpc5 hh5 hf5 hcs5 (by decide) (by rw [hls5]; exact loopEndOutside_mono hls (by decide) (by decide))
    hw8_5 hw9_5 hx2_5
  dsimp only at h6
  rcases (⟨runN hkdf384Prog o 33 s5, rfl⟩ : ∃ x, runN hkdf384Prog o 33 s5 = x) with ⟨s6, hs6_eq⟩
  rw [hs6_eq] at h6 ⊢
  rcases h6 with ⟨hpc6, hh6, hf6, hcs6, hls6, hdm6, hw0_6, hw8_6, hw9_6, hw25_6, hw31_6, hx3_6, hg6⟩
  -- Chunk 4: 395..401 (7 insns)
  have hls6' : LoopEndOutside s6.loopStack 371 490 := by rw [hls6, hls5]; exact hls
  have h7 :
      let s7 := runN hkdf384Prog o 7 s6
      s7.pc = pc_reverse_and_bswap64_to_w0 ∧ s7.halted = false ∧ s7.faulted = false ∧
      s7.callStack = 402 :: retPc :: cs ∧ s7.loopStack = s.loopStack ∧
      s7.dmem = dmemWriteWdr s5.dmem (dst0 + 8) (bnRshiOp (s5.wregs 25) (bnRshiOp (s6.wregs 0) 0#256 128) 128) ∧
      s7.wregs 8 = bswap32MaskVal ∧ s7.wregs 9 = swap32In64MaskVal ∧
      s7.wregs 25 = s5.wregs 25 ∧
      s7.gprs 2 = BitVec.ofNat 32 (4 * word_state_s1) ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → s7.gprs r = s.gprs r) := by
    dsimp only
    have hx12_6 : s6.gprs 12 = BitVec.ofNat 32 (4 * dst0) := by
      rw [hg6 12 (by decide), hg5 12 (by decide) (by decide), hx12]
    rw [runN_succ, step_bnRshi hh6 hf6 (by rw [hpc6]; exact hkdf384Prog_395)
          (loopEndNe_of_outside hls6' (by rw [hpc6]; decide) (by rw [hpc6]; decide))]
    dsimp only [advanceMai]; rw [hpc6]; simp only [Nat.reduceAdd]
    sstep384 step_bnRshi hkdf384Prog_396 hls6'
    rw [runN_succ, step_bnSid_noinc (hp := hkdf384Prog_397)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls6' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    sstep384 step_bnWsrr_urnd hkdf384Prog_398 hls6'
    rw [runN_succ, step_lui (hp := hkdf384Prog_399)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls6' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_400)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls6' (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_401)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have ha_d08 : addrOffset (BitVec.ofNat 32 (4 * dst0)) 32 / 4 = dst0 + 8 := by
        simpa using addrOffset_word_off dst0 32 (by omega) (by decide)
      refine ⟨rfl, rfl, rfl, by rw [hcs6], by rw [hls6, hls5], ?_,
              by simp [setW, hw8_6], by simp [setW, hw9_6], by simp [setW, hw25_6],
              by simp [setX]; decide,
              fun r h2 h3 => by simp [setX, h2]; rw [hg6 r h3, hg5 r h2 h3]⟩
      simp [setW, hx3_6, hx12_6, ha_d08, hw25_6, hw31_6, hdm6]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls6' (by decide) (by decide)
  dsimp only at h7
  rcases (⟨runN hkdf384Prog o 7 s6, rfl⟩ : ∃ x, runN hkdf384Prog o 7 s6 = x) with ⟨s7, hs7_eq⟩
  rw [hs7_eq] at h7 ⊢
  rcases h7 with ⟨hpc7, hh7, hf7, hcs7, hls7, hdm7, hw8_7, hw9_7, hw25_7, hx2_7, hg7⟩
  -- Call 4: efgh_s1 (33 insns)
  have h8 := reverse_and_bswap64_to_w0_spec o s7 word_state_s1 402 (retPc :: cs) (by decide)
    hpc7 hh7 hf7 hcs7 (by decide) (by rw [hls7]; exact loopEndOutside_mono hls (by decide) (by decide))
    hw8_7 hw9_7 hx2_7
  dsimp only at h8
  rcases (⟨runN hkdf384Prog o 33 s7, rfl⟩ : ∃ x, runN hkdf384Prog o 33 s7 = x) with ⟨s8, hs8_eq⟩
  rw [hs8_eq] at h8 ⊢
  rcases h8 with ⟨hpc8, hh8, hf8, hcs8, hls8, hdm8, hw0_8, _hw8_8, _hw9_8, hw25_8, hw31_8, hx3_8, hg8⟩
  -- Chunk 5: 402..408 (7 insns)
  have hls8' : LoopEndOutside s8.loopStack 371 490 := by rw [hls8, hls7]; exact hls
  have hx13_8 : s8.gprs 13 = BitVec.ofNat 32 (4 * dst1) := by
    rw [hg8 13 (by decide), hg7 13 (by decide) (by decide), hx13]
  rw [runN_succ, step_bnRshi hh8 hf8 (by rw [hpc8]; exact hkdf384Prog_402)
        (loopEndNe_of_outside hls8' (by rw [hpc8]; decide) (by rw [hpc8]; decide))]
  dsimp only [advanceMai]; rw [hpc8]; simp only [Nat.reduceAdd]
  sstep384 step_bnRshi hkdf384Prog_403 hls8'
  rw [runN_succ, step_bnSid_noinc (hp := hkdf384Prog_404)]
  rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls8' (by decide) (by decide))
  dsimp only [advanceMai]; simp only [Nat.reduceAdd]
  sstep384 step_bnWsrr_urnd hkdf384Prog_405 hls8'
  sstep384 step_bnWsrr_urnd hkdf384Prog_406 hls8'
  sstep384 step_bnXor hkdf384Prog_407 hls8'
  rw [runN_succ, step_ret (hp := hkdf384Prog_408)]
  · rw [runN_zero]; dsimp only [advanceMai]
    have ha_d18 : addrOffset (BitVec.ofNat 32 (4 * dst1)) (32 : Int) / 4 = dst1 + 8 := by
      simpa using addrOffset_word_off dst1 32 (by omega) (by decide)
    -- Show state_s0/s1 were untouched by writes to dst0, dst1, dst0+8 (< 720)
    have hdm3_st1 : dmemReadWdr s3.dmem (word_state_s1 + 8) = abcd1 := by
      rw [hdm3, dmemReadWdr_writeWdr_disjoint _ _ _ _ (by unfold word_state_s1; omega)]
    have hdm5_st0 : dmemReadWdr s5.dmem word_state_s0 = efgh0 := by
      rw [hdm5, dmemReadWdr_writeWdr_disjoint _ _ _ _ (by unfold word_state_s0; omega),
          hdm3, dmemReadWdr_writeWdr_disjoint _ _ _ _ (by unfold word_state_s0; omega)]
    have hdm7_st1 : dmemReadWdr s7.dmem word_state_s1 = efgh1 := by
      rw [hdm7, dmemReadWdr_writeWdr_disjoint _ _ _ _ (by unfold word_state_s1; omega),
          hdm5, dmemReadWdr_writeWdr_disjoint _ _ _ _ (by unfold word_state_s1; omega),
          hdm3, dmemReadWdr_writeWdr_disjoint _ _ _ _ (by unfold word_state_s1; omega)]
    refine ⟨rfl, rfl, rfl, rfl, by rw [hls8, hls7], ?_, ?_, ?_,
            fun r h2 h3 => by rw [hg8 r h3, hg7 r h2 h3]⟩
    · -- dst0 ^^^ dst1 = packLanes64 (bswap64 a) (bswap64 b) (bswap64 c) (bswap64 d)
      simp [setW, hx3_8, hx13_8, hw25_8, hw25_7, hw31_8, hdm8, hdm7, hdm5, hdm3]
      rw [ha_d18]
      rw [dmemReadWdr_writeWdr_disjoint _ (dst1 + 8) dst0 _ (by omega),
          dmemReadWdr_writeWdr_disjoint _ (dst0 + 8) dst0 _ (by omega),
          dmemReadWdr_writeWdr_disjoint _ dst1 dst0 _ (by omega),
          dmemReadWdr_writeWdr,
          dmemReadWdr_writeWdr_disjoint _ (dst1 + 8) dst1 _ (by omega),
          dmemReadWdr_writeWdr_disjoint _ (dst0 + 8) dst1 _ (by omega),
          dmemReadWdr_writeWdr,
          hw0_2, hw0_4, hdm1, hdm3_st1, rev_bswap64_xor]
      rw [show abcd0 ^^^ abcd1 = packSha384Abcd st from habcd]
      unfold packSha384Abcd
      rw [getLane64_packLanes64_3, getLane64_packLanes64_2, getLane64_packLanes64_1, getLane64_packLanes64_0]
    · -- (dst0 + 8) ^^^ (dst1 + 8) = packLanes64 (bswap64 e) (bswap64 f) 0 0
      simp [setW, hx3_8, hx13_8, hw25_8, hw25_7, hw31_8, hdm8, hdm7, hdm5, hdm3]
      rw [ha_d18, dmemReadWdr_writeWdr_disjoint _ (dst1 + 8) (dst0 + 8) _ (by omega),
          dmemReadWdr_writeWdr, dmemReadWdr_writeWdr]
      have hmask := mask_ef_zero_hi_alg (s6.wregs 0) (s8.wregs 0) (s5.wregs 25)
      dsimp only at hmask
      rw [hmask, hw0_6, hw0_8, hdm5_st0, hdm7_st1, rev_bswap64_xor]
      rw [show efgh0 ^^^ efgh1 = packSha384Efgh st from hefgh]
      unfold packSha384Efgh
      rw [getLane64_packLanes64_3, getLane64_packLanes64_2, getLane64_packLanes64_1, getLane64_packLanes64_0,
          getLane64_packLanes64_0, getLane64_packLanes64_1]
    · intro i hi0 hi1
      simp [setW, hx3_8, hx13_8, hdm8, hdm7, hdm5, hdm3]
      rw [ha_d18]
      rw [dmemWriteWdr_out_range _ (dst1 + 8) i _ (by omega),
          dmemWriteWdr_out_range _ (dst0 + 8) i _ (by omega),
          dmemWriteWdr_out_range _ dst1 i _ (by omega),
          dmemWriteWdr_out_range _ dst0 i _ (by omega)]
  · rfl
  · rfl
  · exact hcs8
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls8' (by decide) (by decide)

-- ============================================================================
-- 5. `sha384_init_state_masked` (pc 420..427, 36 insns)
-- ============================================================================

theorem sha384_init_state_masked_spec (o : Oracles) (s : State)
    (retPc : Nat) (cs : List Nat)
    (hpc : s.pc = pc_sha384_init_state_masked)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 357 427)
    (hdata : DataIntact384 s.dmem) :
    let s' := runN hkdf384Prog o 36 s
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    dmemReadWdr s'.dmem word_state_s0 ^^^ dmemReadWdr s'.dmem word_state_s1 = packSha384Efgh initSha384State ∧
    dmemReadWdr s'.dmem (word_state_s0 + 8) ^^^ dmemReadWdr s'.dmem (word_state_s1 + 8) = packSha384Abcd initSha384State ∧
    (∀ i : Nat, i < 720 ∨ 752 ≤ i → s'.dmem i = s.dmem i) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 10 → r ≠ 11 → s'.gprs r = s.gprs r) := by
  change s.pc = 420 at hpc
  dsimp only
  rw [show (36 : Nat) = 7 + 14 + 1 + 14 from rfl,
      runN_add (a := 7 + 14 + 1), runN_add (a := 7 + 14), runN_add (a := 7)]
  -- 7 insns: 420..426
  have h1 :
      let s1 := runN hkdf384Prog o 7 s
      s1.pc = pc_mask_unmasked_wdr_384 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 427 :: retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.gprs 2 = BitVec.ofNat 32 (4 * word_sha384_iv) ∧
      s1.gprs 10 = BitVec.ofNat 32 (4 * word_state_s0) ∧
      s1.gprs 11 = BitVec.ofNat 32 (4 * word_state_s1) ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 10 → r ≠ 11 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdf384Prog_420) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_421)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_422)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_423)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_424)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_425)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_426)]
    · rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcs], rfl, rfl,
              by simp [setX]; decide, by simp [setX]; decide, by simp [setX]; decide,
              fun r h2 h10 h11 => by simp [setX, h2, h10, h11]⟩
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only at h1
  rcases (⟨runN hkdf384Prog o 7 s, rfl⟩ : ∃ x, runN hkdf384Prog o 7 s = x) with ⟨s1, hs1_eq⟩
  rw [hs1_eq] at h1 ⊢
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hx2_1, hx10_1, hx11_1, hg1⟩
  -- Call 1: mask_unmasked_wdr_384 for efgh IV (14 insns)
  have h2 := mask_unmasked_wdr_384_spec o s1 word_sha384_iv word_state_s0 word_state_s1 427 (retPc :: cs)
    (by decide) (by decide) (by decide) (Or.inl (by decide))
    hpc1 hh1 hf1 hcs1 (by decide) (by rw [hls1]; exact loopEndOutside_mono hls (by decide) (by decide))
    hx2_1 hx10_1 hx11_1
  dsimp only at h2
  rcases (⟨runN hkdf384Prog o 14 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 14 s1 = x) with ⟨s2, hs2_eq⟩
  rw [hs2_eq] at h2 ⊢
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hxor2, hdm2, hx2_2, hx10_2, hx11_2, hg2⟩
  -- 1 insn: 427 (jal x0, 357 tail call)
  have h3 :
      let s3 := runN hkdf384Prog o 1 s2
      s3.pc = pc_mask_unmasked_wdr_384 ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = retPc :: cs ∧ s3.loopStack = s.loopStack ∧ s3.dmem = s2.dmem ∧ s3.gprs = s2.gprs := by
    dsimp only
    rw [runN_succ, step_jal_jump hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_427)
          (loopEndNe_of_outside (by rw [hls2, hls1]; exact hls) (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]
    exact ⟨rfl, rfl, rfl, hcs2, by rw [hls2, hls1], rfl, rfl⟩
  dsimp only at h3
  rcases (⟨runN hkdf384Prog o 1 s2, rfl⟩ : ∃ x, runN hkdf384Prog o 1 s2 = x) with ⟨s3, hs3_eq⟩
  rw [hs3_eq] at h3 ⊢
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hg3⟩
  -- Call 2: mask_unmasked_wdr_384 for abcd IV (14 insns)
  have h4 := mask_unmasked_wdr_384_spec o s3 (word_sha384_iv + 8) (word_state_s0 + 8) (word_state_s1 + 8) retPc cs
    (by decide) (by decide) (by decide) (Or.inl (by decide))
    hpc3 hh3 hf3 hcs3 hret (by rw [hls3]; exact loopEndOutside_mono hls (by decide) (by decide))
    (by rw [hg3, hx2_2]) (by rw [hg3, hx10_2]) (by rw [hg3, hx11_2])
  dsimp only at h4
  rcases (⟨runN hkdf384Prog o 14 s3, rfl⟩ : ∃ x, runN hkdf384Prog o 14 s3 = x) with ⟨s4, hs4_eq⟩
  rw [hs4_eq] at h4 ⊢
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, hxor4, hdm4, _hx2_4, _hx10_4, _hx11_4, hg4⟩
  refine ⟨hpc4, hh4, hf4, hcs4, by rw [hls4, hls3], ?_, ?_, ?_,
          fun r h2 h3 h4 h10 h11 => by rw [hg4 r h2 h3 h4 h10 h11, hg3, hg2 r h2 h3 h4 h10 h11, hg1 r h2 h10 h11]⟩
  · have hpres0 : dmemReadWdr s4.dmem word_state_s0 = dmemReadWdr s2.dmem word_state_s0 :=
      dmemReadWdr_congr word_state_s0 (fun j hj => by
        rw [hdm4 _ (by unfold word_state_s0; omega) (Or.inl (by unfold word_state_s0 word_state_s1; omega)), hdm3])
    have hpres1 : dmemReadWdr s4.dmem word_state_s1 = dmemReadWdr s2.dmem word_state_s1 :=
      dmemReadWdr_congr word_state_s1 (fun j hj => by
        rw [hdm4 _ (Or.inr (by unfold word_state_s0 word_state_s1; omega)) (by unfold word_state_s1; omega), hdm3])
    rw [hpres0, hpres1, hxor2, hdm1, dataIntact384_sha384_iv_efgh hdata]
  · have hiv2 : dmemReadWdr s3.dmem (word_sha384_iv + 8) = dmemReadWdr s.dmem (word_sha384_iv + 8) :=
      dmemReadWdr_congr (word_sha384_iv + 8) (fun j hj => by
        rw [hdm3, hdm2 _ (Or.inl (by unfold word_sha384_iv word_state_s0; omega)) (Or.inl (by unfold word_sha384_iv word_state_s1; omega)), hdm1])
    rw [hxor4, hiv2, dataIntact384_sha384_iv_abcd hdata]
  · intro i hi
    rw [hdm4 i (by unfold word_state_s0; omega) (by unfold word_state_s1; omega), hdm3,
        hdm2 i (by unfold word_state_s0; omega) (by unfold word_state_s1; omega), hdm1]

-- ============================================================================
-- 6. `prepare_salt_key_block_384` (pc 132..145, 72 insns)
-- ============================================================================

private theorem salt384_loop_step (o : Oracles) (s : State)
    (j iters : Nat) (rest : List LoopFrame)
    (hj : j < 4) (hiters : 1 ≤ iters)
    (hpc : s.pc = 141) (hh : s.halted = false) (hf : s.faulted = false)
    (hls : s.loopStack = { startPc := 141, endPc := 142, itersLeft := iters } :: rest)
    (hx2 : s.gprs 2 = BitVec.ofNat 32 (4 * (word_salt + 8 * j)))
    (hx10 : s.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 8 * j)))
    (hx11 : s.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 8 * j))) :
    let s' := runN hkdf384Prog o 15 s
    s'.pc = (if iters > 1 then 141 else 143) ∧
    s'.loopStack = (if iters > 1 then { startPc := 141, endPc := 142, itersLeft := iters - 1 } :: rest else rest) ∧
    s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = s.callStack ∧ s'.wregs 22 = s.wregs 22 ∧
    dmemReadWdr s'.dmem (word_msg_s0 + 8 * j) ^^^ dmemReadWdr s'.dmem (word_msg_s1 + 8 * j) =
      dmemReadWdr s.dmem (word_salt + 8 * j) ^^^ s.wregs 22 ∧
    (∀ i : Nat, (i < word_msg_s0 + 8 * j ∨ word_msg_s0 + 8 * j + 8 ≤ i) →
                (i < word_msg_s1 + 8 * j ∨ word_msg_s1 + 8 * j + 8 ≤ i) → s'.dmem i = s.dmem i) ∧
    s'.gprs 2 = BitVec.ofNat 32 (4 * (word_salt + 8 * (j + 1))) ∧
    s'.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 8 * (j + 1))) ∧
    s'.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 8 * (j + 1))) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 10 → r ≠ 11 → s'.gprs r = s.gprs r) := by
  dsimp only
  rw [show (15 : Nat) = 1 + 13 + 1 from rfl, runN_add (a := 1 + 13), runN_add (a := 1)]
  have h1 :
      let s1 := runN hkdf384Prog o 1 s
      s1.pc = pc_mask_unmasked_wdr_xor_w22_384 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 142 :: s.callStack ∧ s1.loopStack = s.loopStack ∧
      s1.dmem = s.dmem ∧ s1.gprs = s.gprs ∧ s1.wregs = s.wregs := by
    dsimp only
    rw [runN_succ, step_jal_call hh hf (by rw [hpc]; exact hkdf384Prog_141)
          (by rw [hpc]; decide) (by rw [hls, hpc]; simp [LoopEndNe])]
    rw [runN_zero]; dsimp only [advanceMai]; rw [hpc]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at h1
  rcases (⟨runN hkdf384Prog o 1 s, rfl⟩ : ∃ x, runN hkdf384Prog o 1 s = x) with ⟨s1, hs1_eq⟩
  rw [hs1_eq] at h1 ⊢
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hg1, hw1⟩
  have hls1_sub : LoopEndOutside s1.loopStack 357 370 := by rw [hls1, hls]; dsimp only [LoopEndOutside]; exact Or.inl (by omega)
  have h2 := mask_unmasked_wdr_xor_w22_384_spec o s1
    (word_salt + 8 * j) (word_msg_s0 + 8 * j) (word_msg_s1 + 8 * j) 142 s.callStack
    (by unfold word_salt; omega) (by unfold word_msg_s0; omega) (by unfold word_msg_s1; omega)
    (Or.inl (by unfold word_msg_s0 word_msg_s1; omega))
    hpc1 hh1 hf1 hcs1 (by decide) hls1_sub
    (by rw [hg1, hx2]) (by rw [hg1, hx10]) (by rw [hg1, hx11])
  dsimp only at h2
  rcases (⟨runN hkdf384Prog o 13 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 13 s1 = x) with ⟨s2, hs2_eq⟩
  rw [hs2_eq] at h2 ⊢
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hw22_2, hxor2, hdm2, hx2_2, hx10_2, hx11_2, hg2⟩
  have hls2' : s2.loopStack = { startPc := 141, endPc := 142, itersLeft := iters } :: rest := hls2.trans (hls1.trans hls)
  have hadd2 : word_salt + 8 * j + 8 = word_salt + 8 * (j + 1) := by omega
  have hadd10 : word_msg_s0 + 8 * j + 8 = word_msg_s0 + 8 * (j + 1) := by omega
  have hadd11 : word_msg_s1 + 8 * j + 8 = word_msg_s1 + 8 * (j + 1) := by omega
  by_cases hgt : iters > 1
  · rw [runN_succ, step_nop_loopEnd_gt1 hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_142) hls2' hpc2 hgt]
    rw [runN_zero]; dsimp only [advanceMai]
    refine ⟨by simp [hgt], by simp [hgt], rfl, rfl, hcs2, by rw [hw22_2, hw1],
            by rw [hxor2, hdm1, hw1], fun i hi0 hi1 => by rw [hdm2 i hi0 hi1, hdm1],
            by rw [hx2_2, hadd2], by rw [hx10_2, hadd10], by rw [hx11_2, hadd11],
            fun r h2 h3 h4 h10 h11 => by rw [hg2 r h2 h3 h4 h10 h11, hg1]⟩
  · have heq : iters = 1 := by omega
    rw [runN_succ, step_nop_loopEnd_eq1 hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_142) hls2' hpc2 heq]
    rw [runN_zero]; dsimp only [advanceMai]; rw [hpc2]
    refine ⟨by simp [hgt], by simp [hgt], rfl, rfl, hcs2, by rw [hw22_2, hw1],
            by rw [hxor2, hdm1, hw1], fun i hi0 hi1 => by rw [hdm2 i hi0 hi1, hdm1],
            by rw [hx2_2, hadd2], by rw [hx10_2, hadd10], by rw [hx11_2, hadd11],
            fun r h2 h3 h4 h10 h11 => by rw [hg2 r h2 h3 h4 h10 h11, hg1]⟩

theorem prepare_salt_key_block_384_spec (o : Oracles) (s : State)
    (padWord retPc : Nat) (cs : List Nat)
    (hpad : padWord < 232)
    (hpc : s.pc = pc_prepare_salt_key_block_384)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 132 370)
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * padWord)) :
    let s' := runN hkdf384Prog o 72 s
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    (∀ j, j < 4 →
      dmemReadWdr s'.dmem (word_msg_s0 + 8 * j) ^^^ dmemReadWdr s'.dmem (word_msg_s1 + 8 * j) =
        dmemReadWdr s.dmem (word_salt + 8 * j) ^^^ dmemReadWdr s.dmem padWord) ∧
    (∀ i : Nat, (i < word_msg_s0 ∨ word_msg_s0 + 32 ≤ i) →
                (i < word_msg_s1 ∨ word_msg_s1 + 32 ≤ i) → s'.dmem i = s.dmem i) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 10 → r ≠ 11 → s'.gprs r = s.gprs r) := by
  change s.pc = 132 at hpc
  dsimp only
  rw [show (72 : Nat) = 9 + 15 + 15 + 15 + 15 + 3 from rfl,
      runN_add (a := 9 + 15 + 15 + 15 + 15),
      runN_add (a := 9 + 15 + 15 + 15),
      runN_add (a := 9 + 15 + 15),
      runN_add (a := 9 + 15),
      runN_add (a := 9)]
  -- 9 insns: 132..140
  have h0 :
      let s0 := runN hkdf384Prog o 9 s
      s0.pc = 141 ∧ s0.halted = false ∧ s0.faulted = false ∧
      s0.callStack = retPc :: cs ∧
      s0.loopStack = { startPc := 141, endPc := 142, itersLeft := 4 } :: s.loopStack ∧
      s0.dmem = s.dmem ∧ s0.wregs 22 = dmemReadWdr s.dmem padWord ∧
      s0.gprs 2 = BitVec.ofNat 32 (4 * (word_salt + 8 * 0)) ∧
      s0.gprs 10 = BitVec.ofNat 32 (4 * (word_msg_s0 + 8 * 0)) ∧
      s0.gprs 11 = BitVec.ofNat 32 (4 * (word_msg_s1 + 8 * 0)) ∧
      (∀ r : RegIdx, r ≠ 2 → r ≠ 5 → r ≠ 10 → r ≠ 11 → s0.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdf384Prog_132) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_133)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_134)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_135)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_136)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_137)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_138)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_139)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_loopi (hp := hkdf384Prog_140)]
    rotate_left; rfl; rfl; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)); decide
    rw [runN_zero]; dsimp only [advanceMai]
    have ha_pad : addrOffset (BitVec.ofNat 32 (4 * padWord)) 0 / 4 = padWord := addrOffset_word_zero padWord (by omega)
    refine ⟨rfl, rfl, rfl, hcs, rfl, rfl, ?_, by simp [setX]; decide, by simp [setX]; decide, by simp [setX]; decide,
            fun r h2 h5 h10 h11 => by simp [setX, h2, h5, h10, h11]⟩
    simp [setW, setX, hx12, ha_pad]
  dsimp only at h0
  rcases (⟨runN hkdf384Prog o 9 s, rfl⟩ : ∃ x, runN hkdf384Prog o 9 s = x) with ⟨s0, hs0_eq⟩
  rw [hs0_eq] at h0 ⊢
  rcases h0 with ⟨hpc0, hh0, hf0, hcs0, hls0, hdm0, hw22_0, hx2_0, hx10_0, hx11_0, hg0⟩
  -- 4 loop iterations
  have h1 := salt384_loop_step o s0 0 4 s.loopStack (by omega) (by omega) hpc0 hh0 hf0 hls0 hx2_0 hx10_0 hx11_0
  dsimp only at h1
  rcases (⟨runN hkdf384Prog o 15 s0, rfl⟩ : ∃ x, runN hkdf384Prog o 15 s0 = x) with ⟨s1, hs1_eq⟩
  rw [hs1_eq] at h1 ⊢
  rcases h1 with ⟨hpc1, hls1, hh1, hf1, hcs1, hw22_1, hxor1, hdm1, hx2_1, hx10_1, hx11_1, hg1⟩
  have h2 := salt384_loop_step o s1 1 3 s.loopStack (by omega) (by omega) (by simpa using hpc1) hh1 hf1 (by simpa using hls1) hx2_1 hx10_1 hx11_1
  dsimp only at h2
  rcases (⟨runN hkdf384Prog o 15 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 15 s1 = x) with ⟨s2, hs2_eq⟩
  rw [hs2_eq] at h2 ⊢
  rcases h2 with ⟨hpc2, hls2, hh2, hf2, hcs2, hw22_2, hxor2, hdm2, hx2_2, hx10_2, hx11_2, hg2⟩
  have h3 := salt384_loop_step o s2 2 2 s.loopStack (by omega) (by omega) (by simpa using hpc2) hh2 hf2 (by simpa using hls2) hx2_2 hx10_2 hx11_2
  dsimp only at h3
  rcases (⟨runN hkdf384Prog o 15 s2, rfl⟩ : ∃ x, runN hkdf384Prog o 15 s2 = x) with ⟨s3, hs3_eq⟩
  rw [hs3_eq] at h3 ⊢
  rcases h3 with ⟨hpc3, hls3, hh3, hf3, hcs3, hw22_3, hxor3, hdm3, hx2_3, hx10_3, hx11_3, hg3⟩
  have h4 := salt384_loop_step o s3 3 1 s.loopStack (by omega) (by omega) (by simpa using hpc3) hh3 hf3 (by simpa using hls3) hx2_3 hx10_3 hx11_3
  dsimp only at h4
  rcases (⟨runN hkdf384Prog o 15 s3, rfl⟩ : ∃ x, runN hkdf384Prog o 15 s3 = x) with ⟨s4, hs4_eq⟩
  rw [hs4_eq] at h4 ⊢
  rcases h4 with ⟨hpc4, hls4, hh4, hf4, hcs4, _hw22_4, hxor4, hdm4, _hx2_4, _hx10_4, _hx11_4, hg4⟩
  -- 3 insns: 143..145
  have hpc4' : s4.pc = 143 := by simpa using hpc4
  have hls4' : s4.loopStack = s.loopStack := by simpa using hls4
  have hls4_o : LoopEndOutside s4.loopStack 132 370 := hls4' ▸ hls
  rw [runN_succ, step_bnWsrr_urnd hh4 hf4 (by rw [hpc4']; exact hkdf384Prog_143)
        (loopEndNe_of_outside hls4_o (by rw [hpc4']; decide) (by rw [hpc4']; decide))]
  dsimp only [advanceMai]; rw [hpc4']; simp only [Nat.reduceAdd]
  sstep384 step_bnXor hkdf384Prog_144 hls4_o
  rw [runN_succ, step_ret (hp := hkdf384Prog_145)]
  · rw [runN_zero]; dsimp only [advanceMai]
    have hsalt : ∀ k, k < 4 →
        dmemReadWdr s0.dmem (word_salt + 8 * k) = dmemReadWdr s.dmem (word_salt + 8 * k) ∧
        dmemReadWdr s1.dmem (word_salt + 8 * k) = dmemReadWdr s.dmem (word_salt + 8 * k) ∧
        dmemReadWdr s2.dmem (word_salt + 8 * k) = dmemReadWdr s.dmem (word_salt + 8 * k) ∧
        dmemReadWdr s3.dmem (word_salt + 8 * k) = dmemReadWdr s.dmem (word_salt + 8 * k) := by
      intro k hk
      refine ⟨by rw [hdm0],
        dmemReadWdr_congr _ (fun i hi => by rw [hdm1 _ (Or.inl (by unfold word_salt word_msg_s0; omega)) (Or.inl (by unfold word_salt word_msg_s1; omega)), hdm0]),
        dmemReadWdr_congr _ (fun i hi => by
          rw [hdm2 _ (Or.inl (by unfold word_salt word_msg_s0; omega)) (Or.inl (by unfold word_salt word_msg_s1; omega)),
              hdm1 _ (Or.inl (by unfold word_salt word_msg_s0; omega)) (Or.inl (by unfold word_salt word_msg_s1; omega)), hdm0]),
        dmemReadWdr_congr _ (fun i hi => by
          rw [hdm3 _ (Or.inl (by unfold word_salt word_msg_s0; omega)) (Or.inl (by unfold word_salt word_msg_s1; omega)),
              hdm2 _ (Or.inl (by unfold word_salt word_msg_s0; omega)) (Or.inl (by unfold word_salt word_msg_s1; omega)),
              hdm1 _ (Or.inl (by unfold word_salt word_msg_s0; omega)) (Or.inl (by unfold word_salt word_msg_s1; omega)), hdm0])⟩
    refine ⟨rfl, rfl, rfl, rfl, hls4', ?_, ?_,
            fun r h2 h3 h4 h5 h10 h11 => by
              rw [hg4 r h2 h3 h4 h10 h11, hg3 r h2 h3 h4 h10 h11, hg2 r h2 h3 h4 h10 h11,
                  hg1 r h2 h3 h4 h10 h11, hg0 r h2 h5 h10 h11]⟩
    · intro j hj
      match j with
      | 0 =>
        have hp0 : dmemReadWdr s4.dmem (word_msg_s0 + 8 * 0) = dmemReadWdr s1.dmem (word_msg_s0 + 8 * 0) :=
          dmemReadWdr_congr _ (fun i hi => by
            rw [hdm4 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
                hdm3 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
                hdm2 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega))])
        have hp1 : dmemReadWdr s4.dmem (word_msg_s1 + 8 * 0) = dmemReadWdr s1.dmem (word_msg_s1 + 8 * 0) :=
          dmemReadWdr_congr _ (fun i hi => by
            rw [hdm4 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)),
                hdm3 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)),
                hdm2 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega))])
        rw [hp0, hp1, hxor1, (hsalt 0 (by omega)).1, hw22_0]
      | 1 =>
        have hp0 : dmemReadWdr s4.dmem (word_msg_s0 + 8 * 1) = dmemReadWdr s2.dmem (word_msg_s0 + 8 * 1) :=
          dmemReadWdr_congr _ (fun i hi => by
            rw [hdm4 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)),
                hdm3 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega))])
        have hp1 : dmemReadWdr s4.dmem (word_msg_s1 + 8 * 1) = dmemReadWdr s2.dmem (word_msg_s1 + 8 * 1) :=
          dmemReadWdr_congr _ (fun i hi => by
            rw [hdm4 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)),
                hdm3 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega))])
        rw [hp0, hp1, hxor2, (hsalt 1 (by omega)).2.1, hw22_1, hw22_0]
      | 2 =>
        have hp0 : dmemReadWdr s4.dmem (word_msg_s0 + 8 * 2) = dmemReadWdr s3.dmem (word_msg_s0 + 8 * 2) :=
          dmemReadWdr_congr _ (fun i hi => by
            rw [hdm4 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega))])
        have hp1 : dmemReadWdr s4.dmem (word_msg_s1 + 8 * 2) = dmemReadWdr s3.dmem (word_msg_s1 + 8 * 2) :=
          dmemReadWdr_congr _ (fun i hi => by
            rw [hdm4 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega))])
        rw [hp0, hp1, hxor3, (hsalt 2 (by omega)).2.2.1, hw22_2, hw22_1, hw22_0]
      | 3 =>
        rw [hxor4, (hsalt 3 (by omega)).2.2.2, hw22_3, hw22_2, hw22_1, hw22_0]
      | _ + 4 => omega
    · intro i hi0 hi1
      rw [hdm4 i (by omega) (by omega), hdm3 i (by omega) (by omega),
          hdm2 i (by omega) (by omega), hdm1 i (by omega) (by omega), hdm0]
  · rfl
  · rfl
  · rw [hcs4, hcs3, hcs2, hcs1, hcs0]
  · exact hret
  · dsimp only; exact loopEndNe_of_outside hls4_o (by decide) (by decide)

-- ============================================================================
-- 7. `prepare_prk_key_block_384` (pc 146..161, 76 insns)
-- ============================================================================

theorem prepare_prk_key_block_384_spec (o : Oracles) (s : State)
    (padWord retPc : Nat) (cs : List Nat)
    (hpad : padWord < 232)
    (hpc : s.pc = pc_prepare_prk_key_block_384)
    (hhalt : s.halted = false) (hfault : s.faulted = false)
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hls : LoopEndOutside s.loopStack 146 370)
    (hx12 : s.gprs 12 = BitVec.ofNat 32 (4 * padWord)) :
    let s' := runN hkdf384Prog o 76 s
    s'.pc = retPc ∧ s'.halted = false ∧ s'.faulted = false ∧
    s'.callStack = cs ∧ s'.loopStack = s.loopStack ∧
    dmemReadWdr s'.dmem word_msg_s0 ^^^ dmemReadWdr s'.dmem word_msg_s1 =
      dmemReadWdr s.dmem word_prk_s0 ^^^ dmemReadWdr s.dmem word_prk_s1 ^^^ dmemReadWdr s.dmem padWord ∧
    dmemReadWdr s'.dmem (word_msg_s0 + 8) ^^^ dmemReadWdr s'.dmem (word_msg_s1 + 8) =
      dmemReadWdr s.dmem (word_prk_s0 + 8) ^^^ dmemReadWdr s.dmem (word_prk_s1 + 8) ^^^ dmemReadWdr s.dmem padWord ∧
    dmemReadWdr s'.dmem (word_msg_s0 + 16) ^^^ dmemReadWdr s'.dmem (word_msg_s1 + 16) =
      dmemReadWdr s.dmem padWord ∧
    dmemReadWdr s'.dmem (word_msg_s0 + 24) ^^^ dmemReadWdr s'.dmem (word_msg_s1 + 24) =
      dmemReadWdr s.dmem padWord ∧
    (∀ i : Nat, (i < word_msg_s0 ∨ word_msg_s0 + 32 ≤ i) →
                (i < word_msg_s1 ∨ word_msg_s1 + 32 ≤ i) → s'.dmem i = s.dmem i) ∧
    (∀ r : RegIdx, r ≠ 2 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → s'.gprs r = s.gprs r) := by
  change s.pc = 146 at hpc
  dsimp only
  rw [show (76 : Nat) = 11 + 16 + 1 + 16 + 2 + 14 + 2 + 14 from rfl,
      runN_add (a := 11 + 16 + 1 + 16 + 2 + 14 + 2),
      runN_add (a := 11 + 16 + 1 + 16 + 2 + 14),
      runN_add (a := 11 + 16 + 1 + 16 + 2),
      runN_add (a := 11 + 16 + 1 + 16),
      runN_add (a := 11 + 16 + 1),
      runN_add (a := 11 + 16),
      runN_add (a := 11)]
  -- 11 insns: 146..156
  have h1 :
      let s1 := runN hkdf384Prog o 11 s
      s1.pc = pc_remask_shared_wdr_384 ∧ s1.halted = false ∧ s1.faulted = false ∧
      s1.callStack = 157 :: retPc :: cs ∧ s1.loopStack = s.loopStack ∧ s1.dmem = s.dmem ∧
      s1.wregs 22 = dmemReadWdr s.dmem padWord ∧
      s1.gprs 8 = BitVec.ofNat 32 (4 * word_prk_s0) ∧
      s1.gprs 9 = BitVec.ofNat 32 (4 * word_prk_s1) ∧
      s1.gprs 10 = BitVec.ofNat 32 (4 * word_msg_s0) ∧
      s1.gprs 11 = BitVec.ofNat 32 (4 * word_msg_s1) ∧
      (∀ r : RegIdx, r ≠ 5 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → s1.gprs r = s.gprs r) := by
    dsimp only
    rw [runN_succ, step_lui hhalt hfault (by rw [hpc]; exact hkdf384Prog_146) (by decide) (by decide)
          (loopEndNe_of_outside hls (by rw [hpc]; decide) (by rw [hpc]; decide))]
    dsimp only [advanceMai]; rw [hpc]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_147)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_148)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_149)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_150)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_151)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_lui (hp := hkdf384Prog_152)]
    rotate_left; rfl; rfl; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_153)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_addi_reg (hp := hkdf384Prog_154)]
    rotate_left; rfl; rfl; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_bnLid_noinc (hp := hkdf384Prog_155)]
    rotate_left; rfl; rfl; decide; decide; decide; decide; (dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide))
    dsimp only [advanceMai]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_156)]
    · rw [runN_zero]; dsimp only [advanceMai]
      have ha_pad : addrOffset (BitVec.ofNat 32 (4 * padWord)) 0 / 4 = padWord := addrOffset_word_zero padWord (by omega)
      refine ⟨rfl, rfl, rfl, by rw [hcs], rfl, rfl, ?_,
              by simp [setX]; decide, by simp [setX]; decide, by simp [setX]; decide, by simp [setX]; decide,
              fun r h5 h8 h9 h10 h11 => by simp [setX, h5, h8, h9, h10, h11]⟩
      simp [setW, setX, hx12, ha_pad]
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls (by decide) (by decide)
  dsimp only at h1
  rcases (⟨runN hkdf384Prog o 11 s, rfl⟩ : ∃ x, runN hkdf384Prog o 11 s = x) with ⟨s1, hs1_eq⟩
  rw [hs1_eq] at h1 ⊢
  rcases h1 with ⟨hpc1, hh1, hf1, hcs1, hls1, hdm1, hw22_1, hx8_1, hx9_1, hx10_1, hx11_1, hg1⟩
  -- Call 1: remask WDR 0 (16 insns)
  have h2 := remask_shared_wdr_384_spec o s1 word_prk_s0 word_prk_s1 word_msg_s0 word_msg_s1 157 (retPc :: cs)
    (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))
    hpc1 hh1 hf1 hcs1 (by decide) (by rw [hls1]; exact loopEndOutside_mono hls (by decide) (by decide))
    hx8_1 hx9_1 hx10_1 hx11_1
  dsimp only at h2
  rcases (⟨runN hkdf384Prog o 16 s1, rfl⟩ : ∃ x, runN hkdf384Prog o 16 s1 = x) with ⟨s2, hs2_eq⟩
  rw [hs2_eq] at h2 ⊢
  rcases h2 with ⟨hpc2, hh2, hf2, hcs2, hls2, hw22_2, hxor2, hdm2, hx8_2, hx9_2, hx10_2, hx11_2, hg2⟩
  -- 1 insn: 157 (jal x1, 341)
  have h3 :
      let s3 := runN hkdf384Prog o 1 s2
      s3.pc = pc_remask_shared_wdr_384 ∧ s3.halted = false ∧ s3.faulted = false ∧
      s3.callStack = 158 :: retPc :: cs ∧ s3.loopStack = s.loopStack ∧
      s3.dmem = s2.dmem ∧ s3.gprs = s2.gprs ∧ s3.wregs = s2.wregs := by
    dsimp only
    rw [runN_succ, step_jal_call hh2 hf2 (by rw [hpc2]; exact hkdf384Prog_157) (by rw [hpc2]; decide)
          (loopEndNe_of_outside (by rw [hls2, hls1]; exact hls) (by rw [hpc2]; decide) (by rw [hpc2]; decide))]
    rw [runN_zero]; dsimp only [advanceMai]; rw [hpc2, hcs2]
    exact ⟨rfl, rfl, rfl, rfl, by rw [hls2, hls1], rfl, rfl, rfl⟩
  dsimp only at h3
  rcases (⟨runN hkdf384Prog o 1 s2, rfl⟩ : ∃ x, runN hkdf384Prog o 1 s2 = x) with ⟨s3, hs3_eq⟩
  rw [hs3_eq] at h3 ⊢
  rcases h3 with ⟨hpc3, hh3, hf3, hcs3, hls3, hdm3, hg3, hw3⟩
  -- Call 2: remask WDR 1 (16 insns)
  have h4 := remask_shared_wdr_384_spec o s3 (word_prk_s0 + 8) (word_prk_s1 + 8) (word_msg_s0 + 8) (word_msg_s1 + 8)
    158 (retPc :: cs) (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide)) (Or.inl (by decide))
    hpc3 hh3 hf3 hcs3 (by decide) (by rw [hls3]; exact loopEndOutside_mono hls (by decide) (by decide))
    (by rw [hg3, hx8_2]) (by rw [hg3, hx9_2]) (by rw [hg3, hx10_2]) (by rw [hg3, hx11_2])
  dsimp only at h4
  rcases (⟨runN hkdf384Prog o 16 s3, rfl⟩ : ∃ x, runN hkdf384Prog o 16 s3 = x) with ⟨s4, hs4_eq⟩
  rw [hs4_eq] at h4 ⊢
  rcases h4 with ⟨hpc4, hh4, hf4, hcs4, hls4, _hw22_4, hxor4, hdm4, _hx8_4, _hx9_4, hx10_4, hx11_4, hg4⟩
  -- 2 insns: 158 (addi x2, x12, 0), 159 (jal x1, 357)
  have hls4' : LoopEndOutside s4.loopStack 146 370 := by rw [hls4, hls3]; exact hls
  have hx12_4 : s4.gprs 12 = BitVec.ofNat 32 (4 * padWord) := by
    rw [hg4 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hg3,
        hg2 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hg1 12 (by decide) (by decide) (by decide) (by decide) (by decide), hx12]
  have h5 :
      let s5 := runN hkdf384Prog o 2 s4
      s5.pc = pc_mask_unmasked_wdr_384 ∧ s5.halted = false ∧ s5.faulted = false ∧
      s5.callStack = 160 :: retPc :: cs ∧ s5.loopStack = s.loopStack ∧ s5.dmem = s4.dmem ∧
      s5.gprs 2 = BitVec.ofNat 32 (4 * padWord) ∧
      (∀ r : RegIdx, r ≠ 2 → s5.gprs r = s4.gprs r) := by
    dsimp only
    rw [runN_succ, step_addi_reg hh4 hf4 (by rw [hpc4]; exact hkdf384Prog_158) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls4' (by rw [hpc4]; decide) (by rw [hpc4]; decide))]
    dsimp only [advanceMai]; rw [hpc4]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_call (hp := hkdf384Prog_159)]
    · rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, by rw [hcs4], by rw [hls4, hls3], rfl,
              by simp [setX, hx12_4], fun r h2 => by simp [setX, h2]⟩
    · rfl
    · rfl
    · dsimp only; decide
    · dsimp only; exact loopEndNe_of_outside hls4' (by decide) (by decide)
  dsimp only at h5
  rcases (⟨runN hkdf384Prog o 2 s4, rfl⟩ : ∃ x, runN hkdf384Prog o 2 s4 = x) with ⟨s5, hs5_eq⟩
  rw [hs5_eq] at h5 ⊢
  rcases h5 with ⟨hpc5, hh5, hf5, hcs5, hls5, hdm5, hx2_5, hg5⟩
  -- Call 3: mask WDR 2 (14 insns)
  have h6 := mask_unmasked_wdr_384_spec o s5 padWord (word_msg_s0 + 16) (word_msg_s1 + 16)
    160 (retPc :: cs) (by omega) (by decide) (by decide) (Or.inl (by decide))
    hpc5 hh5 hf5 hcs5 (by decide) (by rw [hls5]; exact loopEndOutside_mono hls (by decide) (by decide))
    hx2_5 (by rw [hg5 10 (by decide), hx10_4]) (by rw [hg5 11 (by decide), hx11_4])
  dsimp only at h6
  rcases (⟨runN hkdf384Prog o 14 s5, rfl⟩ : ∃ x, runN hkdf384Prog o 14 s5 = x) with ⟨s6, hs6_eq⟩
  rw [hs6_eq] at h6 ⊢
  rcases h6 with ⟨hpc6, hh6, hf6, hcs6, hls6, hxor6, hdm6, _hx2_6, hx10_6, hx11_6, hg6⟩
  -- 2 insns: 160 (addi x2, x12, 0), 161 (jal x0, 357 tail call)
  have hls6' : LoopEndOutside s6.loopStack 146 370 := by rw [hls6, hls5]; exact hls
  have hx12_6 : s6.gprs 12 = BitVec.ofNat 32 (4 * padWord) := by
    rw [hg6 12 (by decide) (by decide) (by decide) (by decide) (by decide), hg5 12 (by decide), hx12_4]
  have h7 :
      let s7 := runN hkdf384Prog o 2 s6
      s7.pc = pc_mask_unmasked_wdr_384 ∧ s7.halted = false ∧ s7.faulted = false ∧
      s7.callStack = retPc :: cs ∧ s7.loopStack = s.loopStack ∧ s7.dmem = s6.dmem ∧
      s7.gprs 2 = BitVec.ofNat 32 (4 * padWord) ∧
      (∀ r : RegIdx, r ≠ 2 → s7.gprs r = s6.gprs r) := by
    dsimp only
    rw [runN_succ, step_addi_reg hh6 hf6 (by rw [hpc6]; exact hkdf384Prog_160) (by decide) (by decide) (by decide)
          (loopEndNe_of_outside hls6' (by rw [hpc6]; decide) (by rw [hpc6]; decide))]
    dsimp only [advanceMai]; rw [hpc6]; simp only [Nat.reduceAdd]
    rw [runN_succ, step_jal_jump (hp := hkdf384Prog_161)]
    · rw [runN_zero]; dsimp only [advanceMai]
      refine ⟨rfl, rfl, rfl, hcs6, by rw [hls6, hls5], rfl,
              by simp [setX, hx12_6], fun r h2 => by simp [setX, h2]⟩
    · rfl
    · rfl
    · dsimp only; exact loopEndNe_of_outside hls6' (by decide) (by decide)
  dsimp only at h7
  rcases (⟨runN hkdf384Prog o 2 s6, rfl⟩ : ∃ x, runN hkdf384Prog o 2 s6 = x) with ⟨s7, hs7_eq⟩
  rw [hs7_eq] at h7 ⊢
  rcases h7 with ⟨hpc7, hh7, hf7, hcs7, hls7, hdm7, hx2_7, hg7⟩
  -- Call 4: mask WDR 3 (14 insns)
  have h8 := mask_unmasked_wdr_384_spec o s7 padWord (word_msg_s0 + 24) (word_msg_s1 + 24)
    retPc cs (by omega) (by decide) (by decide) (Or.inl (by decide))
    hpc7 hh7 hf7 hcs7 hret (by rw [hls7]; exact loopEndOutside_mono hls (by decide) (by decide))
    hx2_7 (by rw [hg7 10 (by decide), hx10_6]) (by rw [hg7 11 (by decide), hx11_6])
  dsimp only at h8
  rcases (⟨runN hkdf384Prog o 14 s7, rfl⟩ : ∃ x, runN hkdf384Prog o 14 s7 = x) with ⟨s8, hs8_eq⟩
  rw [hs8_eq] at h8 ⊢
  rcases h8 with ⟨hpc8, hh8, hf8, hcs8, hls8, hxor8, hdm8, _hx2_8, _hx10_8, _hx11_8, hg8⟩
  have hdm_all : ∀ i, (i < word_msg_s0 ∨ word_msg_s0 + 32 ≤ i) →
      (i < word_msg_s1 ∨ word_msg_s1 + 32 ≤ i) → s8.dmem i = s.dmem i := by
    intro i hi0 hi1
    rw [hdm8 i (by omega) (by omega), hdm7, hdm6 i (by omega) (by omega), hdm5,
        hdm4 i (by omega) (by omega), hdm3, hdm2 i (by omega) (by omega), hdm1]
  refine ⟨hpc8, hh8, hf8, hcs8, by rw [hls8, hls7], ?_, ?_, ?_, ?_, hdm_all,
          fun r h2 h3 h4 h5 h8 h9 h10 h11 => by
            rw [hg8 r h2 h3 h4 h10 h11, hg7 r h2, hg6 r h2 h3 h4 h10 h11, hg5 r h2,
                hg4 r h3 h4 h8 h9 h10 h11, hg3, hg2 r h3 h4 h8 h9 h10 h11, hg1 r h5 h8 h9 h10 h11]⟩
  · -- WDR 0
    have hp0 : dmemReadWdr s8.dmem word_msg_s0 = dmemReadWdr s2.dmem word_msg_s0 :=
      dmemReadWdr_congr _ (fun i hi => by
        rw [hdm8 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)), hdm7,
            hdm6 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)), hdm5,
            hdm4 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)), hdm3])
    have hp1 : dmemReadWdr s8.dmem word_msg_s1 = dmemReadWdr s2.dmem word_msg_s1 :=
      dmemReadWdr_congr _ (fun i hi => by
        rw [hdm8 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm7,
            hdm6 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm5,
            hdm4 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm3])
    rw [hp0, hp1, hxor2, hdm1, hw22_1]
  · -- WDR 1
    have hp0 : dmemReadWdr s8.dmem (word_msg_s0 + 8) = dmemReadWdr s4.dmem (word_msg_s0 + 8) :=
      dmemReadWdr_congr _ (fun i hi => by
        rw [hdm8 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)), hdm7,
            hdm6 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)), hdm5])
    have hp1 : dmemReadWdr s8.dmem (word_msg_s1 + 8) = dmemReadWdr s4.dmem (word_msg_s1 + 8) :=
      dmemReadWdr_congr _ (fun i hi => by
        rw [hdm8 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm7,
            hdm6 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm5])
    have hprk0 : dmemReadWdr s3.dmem (word_prk_s0 + 8) = dmemReadWdr s.dmem (word_prk_s0 + 8) :=
      dmemReadWdr_congr _ (fun i hi => by
        rw [hdm3, hdm2 _ (Or.inl (by unfold word_prk_s0 word_msg_s0; omega)) (Or.inl (by unfold word_prk_s0 word_msg_s1; omega)), hdm1])
    have hprk1 : dmemReadWdr s3.dmem (word_prk_s1 + 8) = dmemReadWdr s.dmem (word_prk_s1 + 8) :=
      dmemReadWdr_congr _ (fun i hi => by
        rw [hdm3, hdm2 _ (Or.inl (by unfold word_prk_s1 word_msg_s0; omega)) (Or.inl (by unfold word_prk_s1 word_msg_s1; omega)), hdm1])
    rw [hp0, hp1, hxor4, hprk0, hprk1, hw3, hw22_2, hw22_1]
  · -- WDR 2
    have hp0 : dmemReadWdr s8.dmem (word_msg_s0 + 16) = dmemReadWdr s6.dmem (word_msg_s0 + 16) :=
      dmemReadWdr_congr _ (fun i hi => by
        rw [hdm8 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s0 word_msg_s1; omega)), hdm7])
    have hp1 : dmemReadWdr s8.dmem (word_msg_s1 + 16) = dmemReadWdr s6.dmem (word_msg_s1 + 16) :=
      dmemReadWdr_congr _ (fun i hi => by
        rw [hdm8 _ (Or.inr (by unfold word_msg_s0 word_msg_s1; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm7])
    have hpad5 : dmemReadWdr s5.dmem padWord = dmemReadWdr s.dmem padWord :=
      dmemReadWdr_congr _ (fun i hi => by
        rw [hdm5, hdm4 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm3,
            hdm2 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm1])
    rw [hp0, hp1, hxor6, hpad5]
  · -- WDR 3
    have hpad7 : dmemReadWdr s7.dmem padWord = dmemReadWdr s.dmem padWord :=
      dmemReadWdr_congr _ (fun i hi => by
        rw [hdm7, hdm6 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm5,
            hdm4 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm3,
            hdm2 _ (Or.inl (by unfold word_msg_s0; omega)) (Or.inl (by unfold word_msg_s1; omega)), hdm1])
    rw [hxor8, hpad7]

end OtbnHkdf384.HkdfSubroutines
