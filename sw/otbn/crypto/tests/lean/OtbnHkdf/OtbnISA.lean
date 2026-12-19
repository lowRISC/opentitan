-- Copyright lowRISC contributors (OpenTitan project).
-- Licensed under the Apache License, Version 2.0, see LICENSE for details.
-- SPDX-License-Identifier: Apache-2.0

import Lean
register_simp_attr hkdf_fetch

/-
  Formal Lean 4 Operational Semantics of OpenTitan OTBN + Masking Accelerator Interface (MAI).
  Covers the exact instruction set, call stack, hardware loop stack, flags, DMEM, URND,
  cycle-accurate MAI SECADD latency, and INSN_CNT used by OpenTitan's masked HKDF-SHA256 app.
-/

namespace OtbnHkdf.ISA

abbrev RegIdx := Fin 32
abbrev Word32 := BitVec 32
abbrev Word256 := BitVec 256

inductive FlagGroup where
  | fg0
  | fg1
  deriving DecidableEq, Repr

inductive ShiftDir where
  | left
  | right
  deriving DecidableEq, Repr

inductive Wsr where
  | urnd
  | maiIn0S0
  | maiIn1S0
  | maiIn0S1
  | maiIn1S1
  | maiResS0
  | maiResS1
  deriving DecidableEq, Repr

inductive Csr where
  | fg0
  | insnCnt
  | maiCtrl
  | maiStatus
  deriving DecidableEq, Repr

inductive Insn where
  -- RV32I base subset
  | add    (rd rs1 rs2 : RegIdx)
  | addi   (rd rs1 : RegIdx) (imm : BitVec 32)
  | lui    (rd : RegIdx) (imm : BitVec 32) -- imm already shifted << 12
  | and_   (rd rs1 rs2 : RegIdx)
  | andi   (rd rs1 : RegIdx) (imm : BitVec 32)
  | or_    (rd rs1 rs2 : RegIdx)
  | xor_   (rd rs1 rs2 : RegIdx)
  | xori   (rd rs1 : RegIdx) (imm : BitVec 32)
  | slli   (rd rs1 : RegIdx) (shamt : Nat)
  | srli   (rd rs1 : RegIdx) (shamt : Nat)
  | lw     (rd rs1 : RegIdx) (offset : Int)
  | sw     (rs2 rs1 : RegIdx) (offset : Int)
  | beq    (rs1 rs2 : RegIdx) (target : Nat)
  | bne    (rs1 rs2 : RegIdx) (target : Nat)
  | jal    (rd : RegIdx) (target : Nat)
  | jalr   (rd rs1 : RegIdx) (offset : Int)
  | csrrs  (rd : RegIdx) (csr : Csr) (rs1 : RegIdx)
  | csrrw  (rd : RegIdx) (csr : Csr) (rs1 : RegIdx)
  | loop   (rs : RegIdx) (bodysize : Nat)
  | loopi  (iters : Nat) (bodysize : Nat)
  | ecall
  | unimp
  -- Big-number (256-bit WDR) subset
  | bnAnd  (wd ws1 ws2 : RegIdx) (dir : ShiftDir) (shamt : Nat) (fg : FlagGroup)
  | bnOr   (wd ws1 ws2 : RegIdx) (dir : ShiftDir) (shamt : Nat) (fg : FlagGroup)
  | bnXor  (wd ws1 ws2 : RegIdx) (dir : ShiftDir) (shamt : Nat) (fg : FlagGroup)
  | bnNot  (wd ws : RegIdx) (dir : ShiftDir) (shamt : Nat) (fg : FlagGroup)
  | bnRshi (wd ws1 ws2 : RegIdx) (shamt : Nat)
  | bnCmp  (ws1 ws2 : RegIdx) (dir : ShiftDir) (shamt : Nat) (fg : FlagGroup)
  | bnMov  (wd ws : RegIdx)
  | bnMovr (grd grs : RegIdx) (incD incS : Bool)
  | bnLid  (grd grs : RegIdx) (offset : Int) (incD incS : Bool)
  | bnSid  (grs2 grs1 : RegIdx) (offset : Int) (incS2 incS1 : Bool)
  | bnWsrr (wd : RegIdx) (wsr : Wsr)
  | bnWsrw (wsr : Wsr) (ws : RegIdx)
  deriving DecidableEq, Repr

structure Flags where
  c : Bool := false
  m : Bool := false
  l : Bool := false
  z : Bool := false
  deriving DecidableEq, Repr

def flagsToWord32 (f : Flags) : Word32 :=
  (if f.c then 1#32 else 0#32) |||
  (if f.m then 2#32 else 0#32) |||
  (if f.l then 4#32 else 0#32) |||
  (if f.z then 8#32 else 0#32)

def updateMLZ (f : Flags) (res : Word256) : Flags :=
  { f with
    m := res.msb
    l := res.getLsbD 0
    z := res == 0#256 }

structure LoopFrame where
  startPc : Nat
  endPc : Nat
  itersLeft : Nat
  deriving DecidableEq, Repr

structure MaiState where
  in0S0 : Word256 := 0#256
  in1S0 : Word256 := 0#256
  in0S1 : Word256 := 0#256
  in1S1 : Word256 := 0#256
  resS0 : Word256 := 0#256
  resS1 : Word256 := 0#256
  busyCycles : Nat := 0
  randIdx : Nat := 0
  deriving DecidableEq, Repr

/-- Arbitrary randomness oracles (URND stream and MAI internal fresh-mask stream). -/
structure Oracles where
  urnd : Nat → Word256
  maiRand : Nat → Word256

/-- Extract 32-bit lane `i` (0..7) from a 256-bit WDR. -/
@[inline] def getLane32 (w : Word256) (i : Nat) : Word32 :=
  (w >>> (i * 32)).truncate 32

/-- Pack 8 32-bit words (lane 0 = LSB .. lane 7 = MSB) into a 256-bit WDR. -/
@[inline] def packLanes32 (w0 w1 w2 w3 w4 w5 w6 w7 : Word32) : Word256 :=
  (w0.zeroExtend 256) |||
  (w1.zeroExtend 256 <<< 32) |||
  (w2.zeroExtend 256 <<< 64) |||
  (w3.zeroExtend 256 <<< 96) |||
  (w4.zeroExtend 256 <<< 128) |||
  (w5.zeroExtend 256 <<< 160) |||
  (w6.zeroExtend 256 <<< 192) |||
  (w7.zeroExtend 256 <<< 224)

/-- Vectorized 8x32-bit modular addition (MAI SECADD functional spec). -/
def vecAdd32 (a b : Word256) : Word256 :=
  packLanes32
    (getLane32 a 0 + getLane32 b 0)
    (getLane32 a 1 + getLane32 b 1)
    (getLane32 a 2 + getLane32 b 2)
    (getLane32 a 3 + getLane32 b 3)
    (getLane32 a 4 + getLane32 b 4)
    (getLane32 a 5 + getLane32 b 5)
    (getLane32 a 6 + getLane32 b 6)
    (getLane32 a 7 + getLane32 b 7)

/-- DMEM modeled as a map from 32-bit word index (`byteAddr / 4`) to 32-bit word. -/
abbrev Dmem := Nat → Word32

def dmemReadWdr (dmem : Dmem) (wordBase : Nat) : Word256 :=
  packLanes32
    (dmem wordBase)
    (dmem (wordBase + 1))
    (dmem (wordBase + 2))
    (dmem (wordBase + 3))
    (dmem (wordBase + 4))
    (dmem (wordBase + 5))
    (dmem (wordBase + 6))
    (dmem (wordBase + 7))

def dmemWriteWord (dmem : Dmem) (wordIdx : Nat) (val : Word32) : Dmem :=
  fun i => if i = wordIdx then val else dmem i

def dmemWriteWdr (dmem : Dmem) (wordBase : Nat) (val : Word256) : Dmem :=
  fun i =>
    if wordBase ≤ i ∧ i < wordBase + 8 then
      getLane32 val (i - wordBase)
    else
      dmem i

/-- Extract byte at byte offset `b` from word-addressed DMEM (little-endian). -/
def dmemGetByte (dmem : Dmem) (byteAddr : Nat) : BitVec 8 :=
  ((dmem (byteAddr / 4)) >>> ((byteAddr % 4) * 8)).truncate 8

def dmemReadBytes (dmem : Dmem) (byteBase len : Nat) : List (BitVec 8) :=
  (List.range len).map (fun i => dmemGetByte dmem (byteBase + i))

structure State where
  pc : Nat := 0
  wregs : RegIdx → Word256 := fun _ => 0#256
  gprs : RegIdx → Word32 := fun _ => 0#32
  callStack : List Nat := []
  loopStack : List LoopFrame := []
  fg0 : Flags := {}
  fg1 : Flags := {}
  dmem : Dmem := fun _ => 0#32
  mai : MaiState := {}
  insnCnt : Nat := 0
  urndIdx : Nat := 0
  halted : Bool := false
  faulted : Bool := false

@[inline] def setW (wregs : RegIdx → Word256) (idx : RegIdx) (val : Word256) : RegIdx → Word256 :=
  fun i => if i = idx then val else wregs i

@[inline] def setX (gprs : RegIdx → Word32) (idx : RegIdx) (val : Word32) : RegIdx → Word32 :=
  if idx.val = 0 then gprs
  else fun i => if i = idx then val else gprs i

@[inline] def shiftWord256 (w : Word256) (dir : ShiftDir) (shamt : Nat) : Word256 :=
  match dir with
  | .left => w <<< shamt
  | .right => w >>> shamt

/-- OTBN `bn.rshi wd, ws1, ws2 >> shamt`: (ws1 ++ ws2) >> shamt, low 256 bits. -/
@[inline] def bnRshiOp (ws1 ws2 : Word256) (shamt : Nat) : Word256 :=
  if shamt = 0 then ws2
  else if shamt ≥ 256 then ws1 >>> (shamt - 256)
  else (ws2 >>> shamt) ||| (ws1 <<< (256 - shamt))

/-- Read GPR with OTBN x0=0 and x1=callStack pop semantics. -/
def readGpr (s : State) (r : RegIdx) : Word32 × List Nat × Bool :=
  if r.val = 0 then (0#32, s.callStack, false)
  else if r.val = 1 then
    match s.callStack with
    | pc :: rest => (BitVec.ofNat 32 (pc * 4), rest, false)
    | [] => (0#32, [], true) -- call stack underflow fault
  else (s.gprs r, s.callStack, false)

/-- Write GPR with OTBN x0=ignore and x1=callStack push semantics. -/
def writeGpr (gprs : RegIdx → Word32) (cs : List Nat) (r : RegIdx) (v : Word32) :
    (RegIdx → Word32) × List Nat :=
  if r.val = 0 then (gprs, cs)
  else if r.val = 1 then (gprs, (v.toNat / 4) :: cs)
  else (setX gprs r v, cs)

/-- Cycle latency of an OTBN instruction (matching otbnsim).
    LW, BN.LID take 2 cycles; BEQ, BNE, JAL, JALR have a 1-cycle fetch stall (2 cycles total);
    all other instructions in HKDF-SHA256 take 1 cycle. -/
def insnCycles : Insn → Nat
  | .lw .. | .bnLid .. | .beq .. | .bne .. | .jal .. | .jalr .. => 2
  | _ => 1

/-- MAI SECADD pipeline busy duration (cycles) from the start commit cycle.
    In otbnsim: 8 dispatch cycles + 7 adder/writeback cycles = 15 cycles total;
    since MAI steps at the start of each cycle, busy is 1 for 14 cycles and clears on cycle 15. -/
def maiSecAddBusyCycles : Nat := 15

def advanceMai (m : MaiState) (cycles : Nat) : MaiState :=
  { m with busyCycles := m.busyCycles - cycles }

def setFlags (s : State) (fg : FlagGroup) (f : Flags) : State :=
  match fg with
  | .fg0 => { s with fg0 := f }
  | .fg1 => { s with fg1 := f }

def getFlags (s : State) (fg : FlagGroup) : Flags :=
  match fg with
  | .fg0 => s.fg0
  | .fg1 => s.fg1

/-- Apply hardware loop stack end-of-body check after instruction at `curPc` sets `nextPc`. -/
def finishPc (curPc nextPc : Nat) (ls : List LoopFrame) : Nat × List LoopFrame :=
  match ls with
  | top :: rest =>
    if curPc = top.endPc then
      if top.itersLeft > 1 then
        (top.startPc, { top with itersLeft := top.itersLeft - 1 } :: rest)
      else
        (nextPc, rest)
    else
      (nextPc, ls)
  | [] => (nextPc, [])

def addrOffset (base : Word32) (off : Int) : Nat :=
  (base + BitVec.ofInt 32 off).toNat

/-- Single-instruction step of the OTBN machine. -/
abbrev Program := Nat → Option Insn

def step (prog : Program) (oracles : Oracles) (s : State) : State :=
  if s.halted || s.faulted then s
  else
    match prog s.pc with
    | none => { s with faulted := true }
    | some insn =>
      -- In otbnsim, MAI steps at the start of the cycle before the instruction reads MAI_STATUS.
      -- For 1-cycle insns: 1 MAI step before read; for 2-cycle insns: 1 step before, 1 after.
      let maiAtExec := advanceMai s.mai 1
      let s0 := { s with mai := maiAtExec }
      let extraCycles := insnCycles insn - 1
      let curPc := s0.pc
      let nextCnt := s0.insnCnt + 1
      let finalize (s' : State) (rawNextPc : Nat) (extraMai : Nat := extraCycles) : State :=
        let (finalPc, finalLoops) := finishPc curPc rawNextPc s'.loopStack
        { s' with
          pc := finalPc
          loopStack := finalLoops
          insnCnt := nextCnt
          mai := advanceMai s'.mai extraMai }
      match insn with
      | .ecall =>
        { s0 with halted := true, insnCnt := nextCnt }
      | .unimp =>
        { s0 with faulted := true }
      | .add rd rs1 rs2 =>
        let (v1, cs1, f1) := readGpr s0 rs1
        let (v2, cs2, f2) := readGpr { s0 with callStack := cs1 } rs2
        if f1 || f2 then { s0 with faulted := true }
        else
          let (g', cs') := writeGpr s0.gprs cs2 rd (v1 + v2)
          finalize { s0 with gprs := g', callStack := cs' } (curPc + 1)
      | .addi rd rs1 imm =>
        let (v1, cs1, f1) := readGpr s0 rs1
        if f1 then { s0 with faulted := true }
        else
          let (g', cs') := writeGpr s0.gprs cs1 rd (v1 + imm)
          finalize { s0 with gprs := g', callStack := cs' } (curPc + 1)
      | .lui rd imm =>
        let (g', cs') := writeGpr s0.gprs s0.callStack rd imm
        finalize { s0 with gprs := g', callStack := cs' } (curPc + 1)
      | .and_ rd rs1 rs2 =>
        let (v1, cs1, f1) := readGpr s0 rs1
        let (v2, cs2, f2) := readGpr { s0 with callStack := cs1 } rs2
        if f1 || f2 then { s0 with faulted := true }
        else
          let (g', cs') := writeGpr s0.gprs cs2 rd (v1 &&& v2)
          finalize { s0 with gprs := g', callStack := cs' } (curPc + 1)
      | .andi rd rs1 imm =>
        let (v1, cs1, f1) := readGpr s0 rs1
        if f1 then { s0 with faulted := true }
        else
          let (g', cs') := writeGpr s0.gprs cs1 rd (v1 &&& imm)
          finalize { s0 with gprs := g', callStack := cs' } (curPc + 1)
      | .or_ rd rs1 rs2 =>
        let (v1, cs1, f1) := readGpr s0 rs1
        let (v2, cs2, f2) := readGpr { s0 with callStack := cs1 } rs2
        if f1 || f2 then { s0 with faulted := true }
        else
          let (g', cs') := writeGpr s0.gprs cs2 rd (v1 ||| v2)
          finalize { s0 with gprs := g', callStack := cs' } (curPc + 1)
      | .xor_ rd rs1 rs2 =>
        let (v1, cs1, f1) := readGpr s0 rs1
        let (v2, cs2, f2) := readGpr { s0 with callStack := cs1 } rs2
        if f1 || f2 then { s0 with faulted := true }
        else
          let (g', cs') := writeGpr s0.gprs cs2 rd (v1 ^^^ v2)
          finalize { s0 with gprs := g', callStack := cs' } (curPc + 1)
      | .xori rd rs1 imm =>
        let (v1, cs1, f1) := readGpr s0 rs1
        if f1 then { s0 with faulted := true }
        else
          let (g', cs') := writeGpr s0.gprs cs1 rd (v1 ^^^ imm)
          finalize { s0 with gprs := g', callStack := cs' } (curPc + 1)
      | .slli rd rs1 shamt =>
        let (v1, cs1, f1) := readGpr s0 rs1
        if f1 then { s0 with faulted := true }
        else
          let (g', cs') := writeGpr s0.gprs cs1 rd (v1 <<< shamt)
          finalize { s0 with gprs := g', callStack := cs' } (curPc + 1)
      | .srli rd rs1 shamt =>
        let (v1, cs1, f1) := readGpr s0 rs1
        if f1 then { s0 with faulted := true }
        else
          let (g', cs') := writeGpr s0.gprs cs1 rd (v1 >>> shamt)
          finalize { s0 with gprs := g', callStack := cs' } (curPc + 1)
      | .lw rd rs1 offset =>
        let (v1, cs1, f1) := readGpr s0 rs1
        if f1 then { s0 with faulted := true }
        else
          let addr := addrOffset v1 offset
          let val := s0.dmem (addr / 4)
          let (g', cs') := writeGpr s0.gprs cs1 rd val
          finalize { s0 with gprs := g', callStack := cs' } (curPc + 1)
      | .sw rs2 rs1 offset =>
        let (v1, cs1, f1) := readGpr s0 rs1
        let (v2, cs2, f2) := readGpr { s0 with callStack := cs1 } rs2
        if f1 || f2 then { s0 with faulted := true }
        else
          let addr := addrOffset v1 offset
          let dm' := dmemWriteWord s0.dmem (addr / 4) v2
          finalize { s0 with dmem := dm', callStack := cs2 } (curPc + 1)
      | .beq rs1 rs2 target =>
        let (v1, cs1, f1) := readGpr s0 rs1
        let (v2, cs2, f2) := readGpr { s0 with callStack := cs1 } rs2
        if f1 || f2 then { s0 with faulted := true }
        else
          let nextPc := if v1 == v2 then target else curPc + 1
          finalize { s0 with callStack := cs2 } nextPc
      | .bne rs1 rs2 target =>
        let (v1, cs1, f1) := readGpr s0 rs1
        let (v2, cs2, f2) := readGpr { s0 with callStack := cs1 } rs2
        if f1 || f2 then { s0 with faulted := true }
        else
          let nextPc := if v1 != v2 then target else curPc + 1
          finalize { s0 with callStack := cs2 } nextPc
      | .jal rd target =>
        let (g', cs') := writeGpr s0.gprs s0.callStack rd (BitVec.ofNat 32 ((curPc + 1) * 4))
        finalize { s0 with gprs := g', callStack := cs' } target
      | .jalr rd rs1 offset =>
        let (v1, cs1, f1) := readGpr s0 rs1
        if f1 then { s0 with faulted := true }
        else
          let target := addrOffset v1 offset / 4
          let (g', cs') := writeGpr s0.gprs cs1 rd (BitVec.ofNat 32 ((curPc + 1) * 4))
          finalize { s0 with gprs := g', callStack := cs' } target
      | .csrrs rd csr rs1 =>
        let (v1, cs1, f1) := readGpr s0 rs1
        if f1 then { s0 with faulted := true }
        else
          let csrVal : Word32 := match csr with
            | .fg0 => flagsToWord32 s0.fg0
            | .insnCnt => BitVec.ofNat 32 s0.insnCnt
            | .maiCtrl => 0x2E#32
            | .maiStatus => if s0.mai.busyCycles > 0 then 1#32 else 0#32
          let _ := v1
          let (g', cs') := writeGpr s0.gprs cs1 rd csrVal
          finalize { s0 with gprs := g', callStack := cs' } (curPc + 1)
      | .csrrw rd csr rs1 =>
        let (v1, cs1, f1) := readGpr s0 rs1
        if f1 then { s0 with faulted := true }
        else
          let s1 := match csr with
            | .maiCtrl =>
              if v1 == 0x2F#32 then
                let sum := vecAdd32 (s0.mai.in0S0 ^^^ s0.mai.in0S1) (s0.mai.in1S0 ^^^ s0.mai.in1S1)
                let mask := oracles.maiRand s0.mai.randIdx
                let mai' : MaiState :=
                  { s0.mai with
                    resS0 := sum ^^^ mask
                    resS1 := mask
                    busyCycles := maiSecAddBusyCycles
                    randIdx := s0.mai.randIdx + 1 }
                { s0 with mai := mai' }
              else
                { s0 with faulted := true }
            | _ => s0
          let (g', cs') := writeGpr s1.gprs cs1 rd 0#32
          finalize { s1 with gprs := g', callStack := cs' } (curPc + 1) (extraMai := 0)
      | .loop rs bodysize =>
        let (v, cs1, f1) := readGpr s0 rs
        if f1 || v.toNat = 0 then { s0 with faulted := true }
        else
          let frame : LoopFrame := { startPc := curPc + 1, endPc := curPc + bodysize, itersLeft := v.toNat }
          finalize { s0 with callStack := cs1, loopStack := frame :: s0.loopStack } (curPc + 1)
      | .loopi iters bodysize =>
        if iters = 0 then { s0 with faulted := true }
        else
          let frame : LoopFrame := { startPc := curPc + 1, endPc := curPc + bodysize, itersLeft := iters }
          finalize { s0 with loopStack := frame :: s0.loopStack } (curPc + 1)
      | .bnAnd wd ws1 ws2 dir shamt fg =>
        let res := s0.wregs ws1 &&& shiftWord256 (s0.wregs ws2) dir shamt
        let s1 := setFlags { s0 with wregs := setW s0.wregs wd res } fg (updateMLZ (getFlags s0 fg) res)
        finalize s1 (curPc + 1)
      | .bnOr wd ws1 ws2 dir shamt fg =>
        let res := s0.wregs ws1 ||| shiftWord256 (s0.wregs ws2) dir shamt
        let s1 := setFlags { s0 with wregs := setW s0.wregs wd res } fg (updateMLZ (getFlags s0 fg) res)
        finalize s1 (curPc + 1)
      | .bnXor wd ws1 ws2 dir shamt fg =>
        let res := s0.wregs ws1 ^^^ shiftWord256 (s0.wregs ws2) dir shamt
        let s1 := setFlags { s0 with wregs := setW s0.wregs wd res } fg (updateMLZ (getFlags s0 fg) res)
        finalize s1 (curPc + 1)
      | .bnNot wd ws dir shamt fg =>
        let res := ~~~(shiftWord256 (s0.wregs ws) dir shamt)
        let s1 := setFlags { s0 with wregs := setW s0.wregs wd res } fg (updateMLZ (getFlags s0 fg) res)
        finalize s1 (curPc + 1)
      | .bnRshi wd ws1 ws2 shamt =>
        let res := bnRshiOp (s0.wregs ws1) (s0.wregs ws2) shamt
        finalize { s0 with wregs := setW s0.wregs wd res } (curPc + 1)
      | .bnCmp ws1 ws2 dir shamt fg =>
        let a := s0.wregs ws1
        let b := shiftWord256 (s0.wregs ws2) dir shamt
        let res := a - b
        let borrow := a.toNat < b.toNat
        let f' : Flags := { c := borrow, m := res.msb, l := res.getLsbD 0, z := res == 0#256 }
        finalize (setFlags s0 fg f') (curPc + 1)
      | .bnMov wd ws =>
        finalize { s0 with wregs := setW s0.wregs wd (s0.wregs ws) } (curPc + 1)
      | .bnMovr grd grs incD incS =>
        let (vd, cs1, f1) := readGpr s0 grd
        let (vs, cs2, f2) := readGpr { s0 with callStack := cs1 } grs
        if f1 || f2 then { s0 with faulted := true }
        else
          let wd : RegIdx := ⟨vd.toNat % 32, Nat.mod_lt _ (by decide)⟩
          let ws : RegIdx := ⟨vs.toNat % 32, Nat.mod_lt _ (by decide)⟩
          let w' := setW s0.wregs wd (s0.wregs ws)
          let (g1, cs3) := if incD then writeGpr s0.gprs cs2 grd (vd + 1#32) else (s0.gprs, cs2)
          let (g2, cs4) := if incS then writeGpr g1 cs3 grs (vs + 1#32) else (g1, cs3)
          finalize { s0 with wregs := w', gprs := g2, callStack := cs4 } (curPc + 1)
      | .bnLid grd grs offset incD incS =>
        let (vd, cs1, f1) := readGpr s0 grd
        let (vs, cs2, f2) := readGpr { s0 with callStack := cs1 } grs
        if f1 || f2 then { s0 with faulted := true }
        else
          let wd : RegIdx := ⟨vd.toNat % 32, Nat.mod_lt _ (by decide)⟩
          let addr := addrOffset vs offset
          let val := dmemReadWdr s0.dmem (addr / 4)
          let w' := setW s0.wregs wd val
          let (g1, cs3) := if incD then writeGpr s0.gprs cs2 grd (vd + 1#32) else (s0.gprs, cs2)
          let (g2, cs4) := if incS then writeGpr g1 cs3 grs (vs + 32#32) else (g1, cs3)
          finalize { s0 with wregs := w', gprs := g2, callStack := cs4 } (curPc + 1)
      | .bnSid grs2 grs1 offset incS2 incS1 =>
        let (v2, cs1, f1) := readGpr s0 grs2
        let (v1, cs2, f2) := readGpr { s0 with callStack := cs1 } grs1
        if f1 || f2 then { s0 with faulted := true }
        else
          let ws : RegIdx := ⟨v2.toNat % 32, Nat.mod_lt _ (by decide)⟩
          let addr := addrOffset v1 offset
          let dm' := dmemWriteWdr s0.dmem (addr / 4) (s0.wregs ws)
          let (g1, cs3) := if incS2 then writeGpr s0.gprs cs2 grs2 (v2 + 1#32) else (s0.gprs, cs2)
          let (g2, cs4) := if incS1 then writeGpr g1 cs3 grs1 (v1 + 32#32) else (g1, cs3)
          finalize { s0 with dmem := dm', gprs := g2, callStack := cs4 } (curPc + 1)
      | .bnWsrr wd wsr =>
        match wsr with
        | .urnd =>
          let r := oracles.urnd s0.urndIdx
          finalize { s0 with wregs := setW s0.wregs wd r, urndIdx := s0.urndIdx + 1 } (curPc + 1)
        | .maiResS0 =>
          finalize { s0 with wregs := setW s0.wregs wd s0.mai.resS0 } (curPc + 1)
        | .maiResS1 =>
          finalize { s0 with wregs := setW s0.wregs wd s0.mai.resS1 } (curPc + 1)
        | _ => { s0 with faulted := true }
      | .bnWsrw wsr ws =>
        let v := s0.wregs ws
        let m' := match wsr with
          | .maiIn0S0 => { s0.mai with in0S0 := v }
          | .maiIn1S0 => { s0.mai with in1S0 := v }
          | .maiIn0S1 => { s0.mai with in0S1 := v }
          | .maiIn1S1 => { s0.mai with in1S1 := v }
          | _ => s0.mai
        finalize { s0 with mai := m' } (curPc + 1)

def runN (prog : Program) (oracles : Oracles) : Nat → State → State
  | 0, s => s
  | n + 1, s => runN prog oracles n (step prog oracles s)

theorem runN_add (prog : Program) (oracles : Oracles) (a b : Nat) (s : State) :
    runN prog oracles (a + b) s = runN prog oracles b (runN prog oracles a s) := by
  induction a generalizing s with
  | zero => simp [runN]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [runN]
    exact ih (step prog oracles s)

end OtbnHkdf.ISA
