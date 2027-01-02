-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

/-
  Additional O(1) per-instruction symbolic execution rules for RV32I, CSRs,
  bn.movr, ecall, and hardware loop-end back-edges, plus shared `sstep` macro.
-/
import OtbnHkdf.OtbnISA
import OtbnHkdf.SymExec

namespace OtbnHkdf.SymExec
open OtbnHkdf.ISA

/-- Clean 1-step symbolic execution macro for any StepRule with 4 hypotheses `(hh, hf, hp, hl)`. -/
syntax "sstep " term:max term:max ident : tactic
macro_rules
  | `(tactic| sstep $rule $fetch $hls) =>
    `(tactic| (
      rw [runN_succ, $rule (hp := $fetch)]
      rotate_left
      rfl
      rfl
      dsimp only; exact loopEndNe_of_outside $hls (by decide) (by decide)
      dsimp only [setFlags, getFlags, shiftWord256, advanceMai, maiSecAddBusyCycles]
      try simp only [Nat.reduceAdd, Nat.reduceSub]
      try simp only [BitVec.shiftLeft_zero]
    ))

namespace StepRules

theorem step_add {p : Program} {o : Oracles} {s : State} {rd rs1 rs2}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.add rd rs1 rs2))
    (hr10 : rs1.val ≠ 0) (hr11 : rs1.val ≠ 1)
    (hr20 : rs2.val ≠ 0) (hr21 : rs2.val ≠ 1)
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s = { s with
      pc := s.pc + 1
      gprs := setX s.gprs rd (s.gprs rs1 + s.gprs rs2)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, hr10, hr11, hr20, hr21, hrd0, hrd1,
        insnCycles, hl, advanceMai]

theorem step_and {p : Program} {o : Oracles} {s : State} {rd rs1 rs2}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.and_ rd rs1 rs2))
    (hr10 : rs1.val ≠ 0) (hr11 : rs1.val ≠ 1)
    (hr20 : rs2.val ≠ 0) (hr21 : rs2.val ≠ 1)
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s = { s with
      pc := s.pc + 1
      gprs := setX s.gprs rd (s.gprs rs1 &&& s.gprs rs2)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, hr10, hr11, hr20, hr21, hrd0, hrd1,
        insnCycles, hl, advanceMai]

theorem step_or {p : Program} {o : Oracles} {s : State} {rd rs1 rs2}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.or_ rd rs1 rs2))
    (hr10 : rs1.val ≠ 0) (hr11 : rs1.val ≠ 1)
    (hr20 : rs2.val ≠ 0) (hr21 : rs2.val ≠ 1)
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s = { s with
      pc := s.pc + 1
      gprs := setX s.gprs rd (s.gprs rs1 ||| s.gprs rs2)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, hr10, hr11, hr20, hr21, hrd0, hrd1,
        insnCycles, hl, advanceMai]

theorem step_xor {p : Program} {o : Oracles} {s : State} {rd rs1 rs2}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.xor_ rd rs1 rs2))
    (hr10 : rs1.val ≠ 0) (hr11 : rs1.val ≠ 1)
    (hr20 : rs2.val ≠ 0) (hr21 : rs2.val ≠ 1)
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s = { s with
      pc := s.pc + 1
      gprs := setX s.gprs rd (s.gprs rs1 ^^^ s.gprs rs2)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, hr10, hr11, hr20, hr21, hrd0, hrd1,
        insnCycles, hl, advanceMai]

theorem step_xori {p : Program} {o : Oracles} {s : State} {rd rs1 imm}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.xori rd rs1 imm))
    (hr10 : rs1.val ≠ 0) (hr11 : rs1.val ≠ 1)
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s = { s with
      pc := s.pc + 1
      gprs := setX s.gprs rd (s.gprs rs1 ^^^ imm)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, hr10, hr11, hrd0, hrd1,
        insnCycles, hl, advanceMai]

theorem step_slli {p : Program} {o : Oracles} {s : State} {rd rs1 shamt}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.slli rd rs1 shamt))
    (hr10 : rs1.val ≠ 0) (hr11 : rs1.val ≠ 1)
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s = { s with
      pc := s.pc + 1
      gprs := setX s.gprs rd (s.gprs rs1 <<< shamt)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, hr10, hr11, hrd0, hrd1,
        insnCycles, hl, advanceMai]

theorem step_srli {p : Program} {o : Oracles} {s : State} {rd rs1 shamt}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.srli rd rs1 shamt))
    (hr10 : rs1.val ≠ 0) (hr11 : rs1.val ≠ 1)
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s = { s with
      pc := s.pc + 1
      gprs := setX s.gprs rd (s.gprs rs1 >>> shamt)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, hr10, hr11, hrd0, hrd1,
        insnCycles, hl, advanceMai]

theorem step_lw {p : Program} {o : Oracles} {s : State} {rd rs1 off}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.lw rd rs1 off))
    (hr10 : rs1.val ≠ 0) (hr11 : rs1.val ≠ 1)
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s = { s with
      pc := s.pc + 1
      gprs := setX s.gprs rd (s.dmem (addrOffset (s.gprs rs1) off / 4))
      insnCnt := s.insnCnt + 1
      mai := advanceMai (advanceMai s.mai 1) 1
      halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, hr10, hr11, hrd0, hrd1,
        insnCycles, hl]

theorem step_sw {p : Program} {o : Oracles} {s : State} {rs2 rs1 off}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.sw rs2 rs1 off))
    (hr10 : rs1.val ≠ 0) (hr11 : rs1.val ≠ 1)
    (hr20 : rs2.val ≠ 0) (hr21 : rs2.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s = { s with
      pc := s.pc + 1
      dmem := dmemWriteWord s.dmem (addrOffset (s.gprs rs1) off / 4) (s.gprs rs2)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, hr10, hr11, hr20, hr21, insnCycles, hl, advanceMai]

theorem step_beq_reg {p : Program} {o : Oracles} {s : State} {rs1 rs2 target}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.beq rs1 rs2 target))
    (hr10 : rs1.val ≠ 0) (hr11 : rs1.val ≠ 1)
    (hr20 : rs2.val ≠ 0) (hr21 : rs2.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s = { s with
      pc := if s.gprs rs1 == s.gprs rs2 then target else s.pc + 1
      insnCnt := s.insnCnt + 1
      mai := advanceMai (advanceMai s.mai 1) 1
      halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, hr10, hr11, hr20, hr21, insnCycles]
  split <;> simp [hl]

theorem step_bne_reg {p : Program} {o : Oracles} {s : State} {rs1 rs2 target}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bne rs1 rs2 target))
    (hr10 : rs1.val ≠ 0) (hr11 : rs1.val ≠ 1)
    (hr20 : rs2.val ≠ 0) (hr21 : rs2.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s = { s with
      pc := if s.gprs rs1 != s.gprs rs2 then target else s.pc + 1
      insnCnt := s.insnCnt + 1
      mai := advanceMai (advanceMai s.mai 1) 1
      halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, hr10, hr11, hr20, hr21, insnCycles]
  split <;> simp [hl]

theorem step_csrrs_fg0 {p : Program} {o : Oracles} {s : State} {rd}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.csrrs rd .fg0 0))
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s = { s with
      pc := s.pc + 1
      gprs := setX s.gprs rd (flagsToWord32 s.fg0)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, hrd0, hrd1, insnCycles, hl, advanceMai]

theorem step_csrrs_insnCnt {p : Program} {o : Oracles} {s : State} {rd}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.csrrs rd .insnCnt 0))
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hl : LoopEndNe s.loopStack s.pc) :
    step p o s = { s with
      pc := s.pc + 1
      gprs := setX s.gprs rd (BitVec.ofNat 32 s.insnCnt)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  simp [step, hh, hf, hp, readGpr, writeGpr, hrd0, hrd1, insnCycles, hl, advanceMai]

theorem step_ecall {p : Program} {o : Oracles} {s : State}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some .ecall) :
    step p o s = { s with
      halted := true
      faulted := false
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1 } := by
  simp [step, hh, hf, hp]

-- ============================================================================
-- Hardware loop-end back-edge step rules (for the 5 opcodes at loop ends)
-- ============================================================================

theorem step_bnRshi_loopEnd_gt1 {p : Program} {o : Oracles} {s : State} {wd ws1 ws2 shamt}
    {f : LoopFrame} {rest : List LoopFrame}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnRshi wd ws1 ws2 shamt))
    (hls : s.loopStack = f :: rest) (hend : s.pc = f.endPc) (hgt : f.itersLeft > 1) :
    step p o s = { s with
      pc := f.startPc
      loopStack := { f with itersLeft := f.itersLeft - 1 } :: rest
      wregs := setW s.wregs wd (bnRshiOp (s.wregs ws1) (s.wregs ws2) shamt)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  unfold step; rw [hh, hf, hp]; simp [hls, finishPc, hend, hgt, insnCycles, advanceMai]

theorem step_bnRshi_loopEnd_eq1 {p : Program} {o : Oracles} {s : State} {wd ws1 ws2 shamt}
    {f : LoopFrame} {rest : List LoopFrame}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnRshi wd ws1 ws2 shamt))
    (hls : s.loopStack = f :: rest) (hend : s.pc = f.endPc) (heq : f.itersLeft = 1) :
    step p o s = { s with
      pc := s.pc + 1
      loopStack := rest
      wregs := setW s.wregs wd (bnRshiOp (s.wregs ws1) (s.wregs ws2) shamt)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  unfold step; rw [hh, hf, hp]; simp [hls, finishPc, hend, heq, insnCycles, advanceMai]

theorem step_nop_loopEnd_gt1 {p : Program} {o : Oracles} {s : State}
    {f : LoopFrame} {rest : List LoopFrame}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.addi 0 0 0#32))
    (hls : s.loopStack = f :: rest) (hend : s.pc = f.endPc) (hgt : f.itersLeft > 1) :
    step p o s = { s with
      pc := f.startPc
      loopStack := { f with itersLeft := f.itersLeft - 1 } :: rest
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  unfold step; rw [hh, hf, hp]; simp [hls, readGpr, writeGpr, finishPc, hend, hgt, insnCycles, advanceMai]

theorem step_nop_loopEnd_eq1 {p : Program} {o : Oracles} {s : State}
    {f : LoopFrame} {rest : List LoopFrame}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.addi 0 0 0#32))
    (hls : s.loopStack = f :: rest) (hend : s.pc = f.endPc) (heq : f.itersLeft = 1) :
    step p o s = { s with
      pc := s.pc + 1
      loopStack := rest
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  unfold step; rw [hh, hf, hp]; simp [hls, readGpr, writeGpr, finishPc, hend, heq, insnCycles, advanceMai]

theorem step_bnMovr_incD_loopEnd_gt1 {p : Program} {o : Oracles} {s : State} {grd grs}
    {f : LoopFrame} {rest : List LoopFrame}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnMovr grd grs true false))
    (hd0 : grd.val ≠ 0) (hd1 : grd.val ≠ 1)
    (hs0 : grs.val ≠ 0) (hs1 : grs.val ≠ 1)
    (hls : s.loopStack = f :: rest) (hend : s.pc = f.endPc) (hgt : f.itersLeft > 1) :
    step p o s = { s with
      pc := f.startPc
      loopStack := { f with itersLeft := f.itersLeft - 1 } :: rest
      wregs := setW s.wregs ⟨(s.gprs grd).toNat % 32, Nat.mod_lt _ (by decide)⟩
                            (s.wregs ⟨(s.gprs grs).toNat % 32, Nat.mod_lt _ (by decide)⟩)
      gprs := setX s.gprs grd (s.gprs grd + 1#32)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  unfold step; rw [hh, hf, hp]; simp [hls, readGpr, writeGpr, hd0, hd1, hs0, hs1, finishPc, hend, hgt,
        insnCycles, advanceMai]

theorem step_bnMovr_incD_loopEnd_eq1 {p : Program} {o : Oracles} {s : State} {grd grs}
    {f : LoopFrame} {rest : List LoopFrame}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnMovr grd grs true false))
    (hd0 : grd.val ≠ 0) (hd1 : grd.val ≠ 1)
    (hs0 : grs.val ≠ 0) (hs1 : grs.val ≠ 1)
    (hls : s.loopStack = f :: rest) (hend : s.pc = f.endPc) (heq : f.itersLeft = 1) :
    step p o s = { s with
      pc := s.pc + 1
      loopStack := rest
      wregs := setW s.wregs ⟨(s.gprs grd).toNat % 32, Nat.mod_lt _ (by decide)⟩
                            (s.wregs ⟨(s.gprs grs).toNat % 32, Nat.mod_lt _ (by decide)⟩)
      gprs := setX s.gprs grd (s.gprs grd + 1#32)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  unfold step; rw [hh, hf, hp]; simp [hls, readGpr, writeGpr, hd0, hd1, hs0, hs1, finishPc, hend, heq,
        insnCycles, advanceMai]

theorem step_bnSid_incS1_loopEnd_gt1 {p : Program} {o : Oracles} {s : State} {grs2 grs1 off}
    {f : LoopFrame} {rest : List LoopFrame}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnSid grs2 grs1 off false true))
    (h10 : grs1.val ≠ 0) (h11 : grs1.val ≠ 1)
    (h20 : grs2.val ≠ 0) (h21 : grs2.val ≠ 1)
    (hls : s.loopStack = f :: rest) (hend : s.pc = f.endPc) (hgt : f.itersLeft > 1) :
    step p o s = { s with
      pc := f.startPc
      loopStack := { f with itersLeft := f.itersLeft - 1 } :: rest
      dmem := dmemWriteWdr s.dmem (addrOffset (s.gprs grs1) off / 4)
                           (s.wregs ⟨(s.gprs grs2).toNat % 32, Nat.mod_lt _ (by decide)⟩)
      gprs := setX s.gprs grs1 (s.gprs grs1 + 32#32)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  unfold step; rw [hh, hf, hp]; simp [hls, readGpr, writeGpr, h10, h11, h20, h21, finishPc, hend, hgt,
        insnCycles, advanceMai]

theorem step_bnSid_incS1_loopEnd_eq1 {p : Program} {o : Oracles} {s : State} {grs2 grs1 off}
    {f : LoopFrame} {rest : List LoopFrame}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.bnSid grs2 grs1 off false true))
    (h10 : grs1.val ≠ 0) (h11 : grs1.val ≠ 1)
    (h20 : grs2.val ≠ 0) (h21 : grs2.val ≠ 1)
    (hls : s.loopStack = f :: rest) (hend : s.pc = f.endPc) (heq : f.itersLeft = 1) :
    step p o s = { s with
      pc := s.pc + 1
      loopStack := rest
      dmem := dmemWriteWdr s.dmem (addrOffset (s.gprs grs1) off / 4)
                           (s.wregs ⟨(s.gprs grs2).toNat % 32, Nat.mod_lt _ (by decide)⟩)
      gprs := setX s.gprs grs1 (s.gprs grs1 + 32#32)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  unfold step; rw [hh, hf, hp]; simp [hls, readGpr, writeGpr, h10, h11, h20, h21, finishPc, hend, heq,
        insnCycles, advanceMai]

theorem step_add_loopEnd_gt1 {p : Program} {o : Oracles} {s : State} {rd rs1 rs2}
    {f : LoopFrame} {rest : List LoopFrame}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.add rd rs1 rs2))
    (hr10 : rs1.val ≠ 0) (hr11 : rs1.val ≠ 1)
    (hr20 : rs2.val ≠ 0) (hr21 : rs2.val ≠ 1)
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hls : s.loopStack = f :: rest) (hend : s.pc = f.endPc) (hgt : f.itersLeft > 1) :
    step p o s = { s with
      pc := f.startPc
      loopStack := { f with itersLeft := f.itersLeft - 1 } :: rest
      gprs := setX s.gprs rd (s.gprs rs1 + s.gprs rs2)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  unfold step; rw [hh, hf, hp]; simp [hls, readGpr, writeGpr, hr10, hr11, hr20, hr21, hrd0, hrd1,
        finishPc, hend, hgt, insnCycles, advanceMai]

theorem step_add_loopEnd_eq1 {p : Program} {o : Oracles} {s : State} {rd rs1 rs2}
    {f : LoopFrame} {rest : List LoopFrame}
    (hh : s.halted = false) (hf : s.faulted = false)
    (hp : p s.pc = some (.add rd rs1 rs2))
    (hr10 : rs1.val ≠ 0) (hr11 : rs1.val ≠ 1)
    (hr20 : rs2.val ≠ 0) (hr21 : rs2.val ≠ 1)
    (hrd0 : rd.val ≠ 0) (hrd1 : rd.val ≠ 1)
    (hls : s.loopStack = f :: rest) (hend : s.pc = f.endPc) (heq : f.itersLeft = 1) :
    step p o s = { s with
      pc := s.pc + 1
      loopStack := rest
      gprs := setX s.gprs rd (s.gprs rs1 + s.gprs rs2)
      insnCnt := s.insnCnt + 1
      mai := advanceMai s.mai 1
      halted := false, faulted := false } := by
  unfold step; rw [hh, hf, hp]; simp [hls, readGpr, writeGpr, hr10, hr11, hr20, hr21, hrd0, hrd1,
        finishPc, hend, heq, insnCycles, advanceMai]

end StepRules
end OtbnHkdf.SymExec
