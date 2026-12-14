-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  Symbolic execution combinators and helper lemmas for stepping through `hkdfProg`.
-/
import OtbnHkdf.OtbnISA
import OtbnHkdf.Program
import OtbnHkdf.Lemmas

namespace OtbnHkdf.SymExec
open OtbnHkdf.ISA
open OtbnHkdf.Program
open OtbnHkdf.Lemmas

def LoopEndNe (ls : List LoopFrame) (pc : Nat) : Prop :=
  match ls with
  | [] => True
  | top :: _ => pc ≠ top.endPc

def LoopEndOutside (ls : List LoopFrame) (lo hi : Nat) : Prop :=
  match ls with
  | [] => True
  | top :: _ => top.endPc < lo ∨ hi < top.endPc

theorem loopEndNe_of_outside {ls : List LoopFrame} {lo hi pc : Nat}
    (h : LoopEndOutside ls lo hi) (hlo : lo ≤ pc) (hhi : pc ≤ hi) :
    LoopEndNe ls pc := by
  cases ls with
  | nil => trivial
  | cons top rest =>
    simp only [LoopEndOutside] at h
    simp only [LoopEndNe]
    omega

@[simp] theorem finishPc_of_ne (curPc nextPc : Nat) (ls : List LoopFrame)
    (h : LoopEndNe ls curPc) :
    finishPc curPc nextPc ls = (nextPc, ls) := by
  cases ls with
  | nil => rfl
  | cons top rest =>
    simp only [LoopEndNe] at h
    simp [finishPc, h]

theorem retPc_roundtrip (retPc : Nat) (h : retPc < 1024) :
    (addrOffset (BitVec.ofNat 32 (retPc * 4)) 0) / 4 = retPc := by
  have hz : BitVec.ofInt 32 0 = 0#32 := rfl
  simp only [addrOffset, hz, BitVec.add_zero, BitVec.toNat_ofNat]
  omega

theorem runN_succ (p : Program) (o : Oracles) (n : Nat) (s : State) :
    runN p o (n + 1) s = runN p o n (step p o s) := rfl

def roDataMem : Dmem := loadInitData (fun _ => 0#32)

/-- Invariant: DMEM words `0..103` match the static `.data` section of `hkdfProg`. -/
def DataIntact (dm : Dmem) : Prop :=
  ∀ i : Nat, i < 104 → dm i = roDataMem i

theorem dataIntact_loadInitData (base : Dmem) : DataIntact (loadInitData base) := by
  intro i hi
  have hsome : ∀ j : Fin 104, (roDataWord j.val).isSome = true := by decide
  have hsi := hsome ⟨i, hi⟩
  cases h : roDataWord i with
  | none => simp [h] at hsi
  | some v => simp [loadInitData, roDataMem, h]

theorem dataIntact_writeWord {dm : Dmem} (h : DataIntact dm) (idx : Nat) (v : Word32)
    (hidx : 104 ≤ idx) : DataIntact (dmemWriteWord dm idx v) := by
  intro i hi
  rw [dmemWriteWord_ne dm idx i v (by omega)]
  exact h i hi

theorem dataIntact_writeWdr {dm : Dmem} (h : DataIntact dm) (base : Nat) (v : Word256)
    (hbase : 104 ≤ base) : DataIntact (dmemWriteWdr dm base v) := by
  intro i hi
  rw [dmemWriteWdr_out_range dm base i v (Or.inl (by omega))]
  exact h i hi

theorem dataIntact_sha256_iv {dm : Dmem} (h : DataIntact dm) :
    dmemReadWdr dm word_sha256_iv = packShaState OtbnHkdf.Spec.initShaState := by
  unfold dmemReadWdr
  rw [h word_sha256_iv (by decide), h (word_sha256_iv + 1) (by decide),
      h (word_sha256_iv + 2) (by decide), h (word_sha256_iv + 3) (by decide),
      h (word_sha256_iv + 4) (by decide), h (word_sha256_iv + 5) (by decide),
      h (word_sha256_iv + 6) (by decide), h (word_sha256_iv + 7) (by decide)]
  decide

theorem dataIntact_ipad_const {dm : Dmem} (h : DataIntact dm) :
    dmemReadWdr dm word_ipad_const =
      packLanes32 0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32
                  0x36363636#32 0x36363636#32 0x36363636#32 0x36363636#32 := by
  unfold dmemReadWdr
  rw [h word_ipad_const (by decide), h (word_ipad_const + 1) (by decide),
      h (word_ipad_const + 2) (by decide), h (word_ipad_const + 3) (by decide),
      h (word_ipad_const + 4) (by decide), h (word_ipad_const + 5) (by decide),
      h (word_ipad_const + 6) (by decide), h (word_ipad_const + 7) (by decide)]
  decide

theorem dataIntact_opad_const {dm : Dmem} (h : DataIntact dm) :
    dmemReadWdr dm word_opad_const =
      packLanes32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32
                  0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 0x5c5c5c5c#32 := by
  unfold dmemReadWdr
  rw [h word_opad_const (by decide), h (word_opad_const + 1) (by decide),
      h (word_opad_const + 2) (by decide), h (word_opad_const + 3) (by decide),
      h (word_opad_const + 4) (by decide), h (word_opad_const + 5) (by decide),
      h (word_opad_const + 6) (by decide), h (word_opad_const + 7) (by decide)]
  decide

theorem dataIntact_hmac_outer_pad {dm : Dmem} (h : DataIntact dm) :
    dmemReadWdr dm word_hmac_outer_pad =
      packLanes32 0x00000080#32 0x00000000#32 0x00000000#32 0x00000000#32
                  0x00000000#32 0x00000000#32 0x00000000#32 0x00030000#32 := by
  unfold dmemReadWdr
  rw [h word_hmac_outer_pad (by decide), h (word_hmac_outer_pad + 1) (by decide),
      h (word_hmac_outer_pad + 2) (by decide), h (word_hmac_outer_pad + 3) (by decide),
      h (word_hmac_outer_pad + 4) (by decide), h (word_hmac_outer_pad + 5) (by decide),
      h (word_hmac_outer_pad + 6) (by decide), h (word_hmac_outer_pad + 7) (by decide)]
  decide

theorem dataIntact_bswap32_mask {dm : Dmem} (h : DataIntact dm) :
    dmemReadWdr dm word_bswap32_mask = bswap32MaskVal := by
  unfold dmemReadWdr
  rw [h word_bswap32_mask (by decide), h (word_bswap32_mask + 1) (by decide),
      h (word_bswap32_mask + 2) (by decide), h (word_bswap32_mask + 3) (by decide),
      h (word_bswap32_mask + 4) (by decide), h (word_bswap32_mask + 5) (by decide),
      h (word_bswap32_mask + 6) (by decide), h (word_bswap32_mask + 7) (by decide)]
  decide

theorem dataIntact_sha256_K {dm : Dmem} (h : DataIntact dm) (j : Nat) (hj : j < 64) :
    dm (word_sha256_K + j) = OtbnHkdf.Spec.sha256K[j]! := by
  rw [h (word_sha256_K + j) (by unfold word_sha256_K; omega)]
  have hall : ∀ k ∈ List.range 64, roDataMem (word_sha256_K + k) = OtbnHkdf.Spec.sha256K[k]! := by
    decide
  exact hall j (List.mem_range.mpr hj)

-- ============================================================================
-- O(1) Per-Instruction Step Lemmas (never unfold `step` directly in proofs!)
-- ============================================================================
namespace StepRules
open OtbnHkdf.ISA
open OtbnHkdf.SymExec

theorem step_bnAnd {p : Program} {o : Oracles} {s : State} {wd ws1 ws2 dir shamt fg}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnAnd wd ws1 ws2 dir shamt fg))
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      let res := s.wregs ws1 &&& shiftWord256 (s.wregs ws2) dir shamt
      let s1 := setFlags { s with mai := advanceMai s.mai 1, wregs := setW s.wregs wd res } fg
                         (updateMLZ (getFlags s fg) res)
      { s1 with pc := s.pc + 1, insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  cases fg <;> simp [step, hh, hf, hp, insnCycles, setFlags, getFlags, advanceMai, hl]

theorem step_bnOr {p : Program} {o : Oracles} {s : State} {wd ws1 ws2 dir shamt fg}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnOr wd ws1 ws2 dir shamt fg))
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      let res := s.wregs ws1 ||| shiftWord256 (s.wregs ws2) dir shamt
      let s1 := setFlags { s with mai := advanceMai s.mai 1, wregs := setW s.wregs wd res } fg
                         (updateMLZ (getFlags s fg) res)
      { s1 with pc := s.pc + 1, insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  cases fg <;> simp [step, hh, hf, hp, insnCycles, setFlags, getFlags, advanceMai, hl]

theorem step_bnXor {p : Program} {o : Oracles} {s : State} {wd ws1 ws2 dir shamt fg}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnXor wd ws1 ws2 dir shamt fg))
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      let res := s.wregs ws1 ^^^ shiftWord256 (s.wregs ws2) dir shamt
      let s1 := setFlags { s with mai := advanceMai s.mai 1, wregs := setW s.wregs wd res } fg
                         (updateMLZ (getFlags s fg) res)
      { s1 with pc := s.pc + 1, insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  cases fg <;> simp [step, hh, hf, hp, insnCycles, setFlags, getFlags, advanceMai, hl]

theorem step_bnNot {p : Program} {o : Oracles} {s : State} {wd ws dir shamt fg}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnNot wd ws dir shamt fg))
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      let res := ~~~(shiftWord256 (s.wregs ws) dir shamt)
      let s1 := setFlags { s with mai := advanceMai s.mai 1, wregs := setW s.wregs wd res } fg
                         (updateMLZ (getFlags s fg) res)
      { s1 with pc := s.pc + 1, insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  cases fg <;> simp [step, hh, hf, hp, insnCycles, setFlags, getFlags, advanceMai, hl]

theorem step_bnCmp {p : Program} {o : Oracles} {s : State} {ws1 ws2 dir shamt fg}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnCmp ws1 ws2 dir shamt fg))
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      let a := s.wregs ws1
      let b := shiftWord256 (s.wregs ws2) dir shamt
      let res := a - b
      let f' : Flags := { c := a.toNat < b.toNat, m := res.msb, l := res.getLsbD 0, z := res == 0#256 }
      let s1 := setFlags { s with mai := advanceMai s.mai 1 } fg f'
      { s1 with pc := s.pc + 1, insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  cases fg <;> simp [step, hh, hf, hp, insnCycles, setFlags, advanceMai, hl]

theorem step_bnRshi {p : Program} {o : Oracles} {s : State} {wd ws1 ws2 shamt}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnRshi wd ws1 ws2 shamt))
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      { s with
        pc := s.pc + 1
        wregs := setW s.wregs wd (bnRshiOp (s.wregs ws1) (s.wregs ws2) shamt)
        mai := advanceMai s.mai 1
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, insnCycles, advanceMai, hl]

theorem step_bnMov {p : Program} {o : Oracles} {s : State} {wd ws}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnMov wd ws))
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      { s with
        pc := s.pc + 1
        wregs := setW s.wregs wd (s.wregs ws)
        mai := advanceMai s.mai 1
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, insnCycles, advanceMai, hl]

theorem step_bnWsrr_urnd {p : Program} {o : Oracles} {s : State} {wd}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnWsrr wd .urnd))
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      { s with
        pc := s.pc + 1
        wregs := setW s.wregs wd (o.urnd s.urndIdx)
        urndIdx := s.urndIdx + 1
        mai := advanceMai s.mai 1
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, insnCycles, advanceMai, hl]

theorem step_bnWsrr_maiResS0 {p : Program} {o : Oracles} {s : State} {wd}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnWsrr wd .maiResS0))
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      { s with
        pc := s.pc + 1
        wregs := setW s.wregs wd s.mai.resS0
        mai := advanceMai s.mai 1
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, insnCycles, advanceMai, hl]

theorem step_bnWsrr_maiResS1 {p : Program} {o : Oracles} {s : State} {wd}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnWsrr wd .maiResS1))
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      { s with
        pc := s.pc + 1
        wregs := setW s.wregs wd s.mai.resS1
        mai := advanceMai s.mai 1
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, insnCycles, advanceMai, hl]

theorem step_bnWsrw {p : Program} {o : Oracles} {s : State} {wsr ws}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnWsrw wsr ws))
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      let v := s.wregs ws
      let m0 := advanceMai s.mai 1
      let m' := match wsr with
        | .maiIn0S0 => { m0 with in0S0 := v }
        | .maiIn1S0 => { m0 with in1S0 := v }
        | .maiIn0S1 => { m0 with in0S1 := v }
        | .maiIn1S1 => { m0 with in1S1 := v }
        | _ => m0
      { s with pc := s.pc + 1, mai := m', insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  cases wsr <;> simp [step, hh, hf, hp, insnCycles, advanceMai, hl]

theorem step_ret {p : Program} {o : Oracles} {s : State} {retPc cs}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.jalr 0 1 0))
    (hcs : s.callStack = retPc :: cs) (hret : retPc < 1024)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      { s with
        pc := retPc
        callStack := cs
        mai := advanceMai s.mai 2
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, hcs, readGpr, writeGpr, insnCycles, hl,
        retPc_roundtrip retPc hret, advanceMai]
  omega

theorem step_jalr_reg {p : Program} {o : Oracles} {s : State} {rs1 retPc}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.jalr 0 rs1 0))
    (hr0 : rs1.val ≠ 0) (hr1 : rs1.val ≠ 1)
    (hg : s.gprs rs1 = BitVec.ofNat 32 (retPc * 4)) (hret : retPc < 1024)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      { s with
        pc := retPc
        mai := advanceMai s.mai 2
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, hr0, hr1, hg, insnCycles, hl,
        retPc_roundtrip retPc hret, advanceMai]
  omega

theorem step_jal_call {p : Program} {o : Oracles} {s : State} {target}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.jal 1 target))
    (hpc : s.pc + 1 < 1024)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      { s with
        pc := target
        callStack := (s.pc + 1) :: s.callStack
        mai := advanceMai s.mai 2
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, writeGpr, insnCycles, hl, advanceMai]
  omega

theorem step_jal_jump {p : Program} {o : Oracles} {s : State} {target}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.jal 0 target))
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      { s with
        pc := target
        mai := advanceMai s.mai 2
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, writeGpr, insnCycles, hl, advanceMai]
  omega

theorem step_addi_pop_x1 {p : Program} {o : Oracles} {s : State} {rd retPc cs}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.addi rd 1 0#32))
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hcs : s.callStack = retPc :: cs)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      { s with
        pc := s.pc + 1
        gprs := setX s.gprs rd (BitVec.ofNat 32 (retPc * 4))
        callStack := cs
        mai := advanceMai s.mai 1
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, hcs, readGpr, writeGpr, hrd0, hrd1, insnCycles, hl, advanceMai]

theorem step_addi_reg {p : Program} {o : Oracles} {s : State} {rd rs1 imm}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.addi rd rs1 imm))
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hrs1 : rs1.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      let v1 := if rs1.val = 0 then 0#32 else s.gprs rs1
      { s with
        pc := s.pc + 1
        gprs := setX s.gprs rd (v1 + imm)
        mai := advanceMai s.mai 1
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  by_cases h0 : rs1.val = 0 <;>
    simp [step, hh, hf, hp, h0, hrs1, readGpr, writeGpr, hrd0, hrd1, insnCycles, hl, advanceMai]

theorem step_lui {p : Program} {o : Oracles} {s : State} {rd imm}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.lui rd imm))
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      { s with
        pc := s.pc + 1
        gprs := setX s.gprs rd imm
        mai := advanceMai s.mai 1
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, writeGpr, hrd0, hrd1, insnCycles, hl, advanceMai]

theorem step_csrrw_maiCtrl {p : Program} {o : Oracles} {s : State} {rs1}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.csrrw 0 .maiCtrl rs1))
    (hr0 : rs1.val ≠ 0) (hr1 : rs1.val ≠ 1)
    (hv : s.gprs rs1 = 0x2F#32)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      let sum := vecAdd32 (s.mai.in0S0 ^^^ s.mai.in0S1) (s.mai.in1S0 ^^^ s.mai.in1S1)
      let mask := o.maiRand s.mai.randIdx
      let m0 := advanceMai s.mai 1
      { s with
        pc := s.pc + 1
        mai := { m0 with
                 resS0 := sum ^^^ mask
                 resS1 := mask
                 busyCycles := maiSecAddBusyCycles
                 randIdx := s.mai.randIdx + 1 }
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, hr0, hr1, hv, hl, advanceMai]

theorem step_csrrs_maiStatus {p : Program} {o : Oracles} {s : State} {rd}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.csrrs rd .maiStatus 0))
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      let v : Word32 := if s.mai.busyCycles - 1 > 0 then 1#32 else 0#32
      { s with
        pc := s.pc + 1
        gprs := setX s.gprs rd v
        mai := advanceMai s.mai 1
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, hrd0, hrd1, insnCycles, hl, advanceMai]

theorem step_andi_reg {p : Program} {o : Oracles} {s : State} {rd rs1 imm}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.andi rd rs1 imm))
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hrs0 : rs1.val ≠ 0) (hrs1 : rs1.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      { s with
        pc := s.pc + 1
        gprs := setX s.gprs rd (s.gprs rs1 &&& imm)
        mai := advanceMai s.mai 1
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, hrd0, hrd1, hrs0, hrs1, insnCycles, hl, advanceMai]

theorem step_bne_zero {p : Program} {o : Oracles} {s : State} {rs1 target}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bne rs1 0 target))
    (hrs0 : rs1.val ≠ 0) (hrs1 : rs1.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      { s with
        pc := if s.gprs rs1 != 0#32 then target else s.pc + 1
        mai := advanceMai s.mai 2
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, hrs0, hrs1, insnCycles, hl, advanceMai]
  omega

theorem step_beq_zero {p : Program} {o : Oracles} {s : State} {rs1 target}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.beq rs1 0 target))
    (hrs0 : rs1.val ≠ 0) (hrs1 : rs1.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      { s with
        pc := if s.gprs rs1 == 0#32 then target else s.pc + 1
        mai := advanceMai s.mai 2
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, hrs0, hrs1, insnCycles, hl, advanceMai]
  omega

theorem step_bnLid_noinc {p : Program} {o : Oracles} {s : State} {grd grs off}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnLid grd grs off false false))
    (hd0 : grd.val ≠ 0) (hd1 : grd.val ≠ 1)
    (hs0 : grs.val ≠ 0) (hs1 : grs.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      let wd : RegIdx := ⟨(s.gprs grd).toNat % 32, Nat.mod_lt _ (by decide)⟩
      let val := dmemReadWdr s.dmem (addrOffset (s.gprs grs) off / 4)
      { s with
        pc := s.pc + 1
        wregs := setW s.wregs wd val
        mai := advanceMai s.mai 2
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, hd0, hd1, hs0, hs1, insnCycles, hl, advanceMai]
  omega

theorem step_bnLid_incS {p : Program} {o : Oracles} {s : State} {grd grs off}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnLid grd grs off false true))
    (hd0 : grd.val ≠ 0) (hd1 : grd.val ≠ 1)
    (hs0 : grs.val ≠ 0) (hs1 : grs.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      let wd : RegIdx := ⟨(s.gprs grd).toNat % 32, Nat.mod_lt _ (by decide)⟩
      let val := dmemReadWdr s.dmem (addrOffset (s.gprs grs) off / 4)
      { s with
        pc := s.pc + 1
        wregs := setW s.wregs wd val
        gprs := setX s.gprs grs (s.gprs grs + 32#32)
        mai := advanceMai s.mai 2
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, hd0, hd1, hs0, hs1, insnCycles, hl, advanceMai]
  omega

theorem step_bnSid_noinc {p : Program} {o : Oracles} {s : State} {grs2 grs1 off}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnSid grs2 grs1 off false false))
    (h20 : grs2.val ≠ 0) (h21 : grs2.val ≠ 1)
    (h10 : grs1.val ≠ 0) (h11 : grs1.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      let ws : RegIdx := ⟨(s.gprs grs2).toNat % 32, Nat.mod_lt _ (by decide)⟩
      let dm' := dmemWriteWdr s.dmem (addrOffset (s.gprs grs1) off / 4) (s.wregs ws)
      { s with
        pc := s.pc + 1
        dmem := dm'
        mai := advanceMai s.mai 1
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, h20, h21, h10, h11, insnCycles, hl, advanceMai]

theorem step_bnSid_incS1 {p : Program} {o : Oracles} {s : State} {grs2 grs1 off}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnSid grs2 grs1 off false true))
    (h20 : grs2.val ≠ 0) (h21 : grs2.val ≠ 1)
    (h10 : grs1.val ≠ 0) (h11 : grs1.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s =
      let ws : RegIdx := ⟨(s.gprs grs2).toNat % 32, Nat.mod_lt _ (by decide)⟩
      let dm' := dmemWriteWdr s.dmem (addrOffset (s.gprs grs1) off / 4) (s.wregs ws)
      { s with
        pc := s.pc + 1
        dmem := dm'
        gprs := setX s.gprs grs1 (s.gprs grs1 + 32#32)
        mai := advanceMai s.mai 1
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, h20, h21, h10, h11, insnCycles, hl, advanceMai]

theorem step_loopi {p : Program} {o : Oracles} {s : State} {iters bodysize}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.loopi iters bodysize))
    (hit : iters ≠ 0)
    (_hl : LoopEndNe s.loopStack s.pc)
    (hb : bodysize ≠ 0) :
    step p o s =
      { s with
        pc := s.pc + 1
        loopStack := { startPc := s.pc + 1, endPc := s.pc + bodysize, itersLeft := iters } :: s.loopStack
        mai := advanceMai s.mai 1
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  have hne : s.pc ≠ s.pc + bodysize := by omega
  simp [step, hh, hf, hp, hit, hb, insnCycles, finishPc, advanceMai]

theorem step_loop {p : Program} {o : Oracles} {s : State} {rs bodysize}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.loop rs bodysize))
    (hr0 : rs.val ≠ 0) (hr1 : rs.val ≠ 1)
    (hit : (s.gprs rs).toNat ≠ 0)
    (hb : bodysize ≠ 0) :
    step p o s =
      { s with
        pc := s.pc + 1
        loopStack := { startPc := s.pc + 1, endPc := s.pc + bodysize, itersLeft := (s.gprs rs).toNat } :: s.loopStack
        mai := advanceMai s.mai 1
        insnCnt := s.insnCnt + 1, halted := false, faulted := false } := by
  have hne : s.pc ≠ s.pc + bodysize := by omega
  simp [step, hh, hf, hp, readGpr, hr0, hr1, hit, hb, insnCycles, finishPc, advanceMai]

end StepRules
