# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

import random
from typing import List, Optional

from shared.insn_yaml import Insn, InsnsFile
from shared.operand import IsrOperandType, RegOperandType

from ..config import Config
from ..model import Model
from ..program import ProgInsn, Program
from ..snippet import ProgSnippet
from ..snippet_gen import GenCont, GenRet, SnippetGen

# The mask of the operation field of MAI_CTRL is [5:1] and START is bit 0.
_MAI_OPS = {
    'secadd': 23,
    'secaddmod': 12,
    'a2b': 11,
    'b2a': 16
}


class Mai(SnippetGen):
    '''A snippet that runs one operation on the masking accelerator (MAI)

    The MAI has a protocol that software must follow (see "MAI usage" in the
    OTBN theory of operation): MAI_CTRL may only be written when the MAI is not
    busy and the input WSRs only when the inputs have been taken over.
    Violating it is a software error. So random reads and writes of the MAI
    CSRs and WSRs would almost always kill the program.

    The generic code of RIG never touches the MAI CSRs and WSRs, because the
    model doesn't mark them as known. This snippet generates a complete and
    legal use of the MAI instead:

      - It sets MOD, writes the input WSRs, starts the operation, waits until
        the MAI is certainly idle again and reads back both result shares.
      - The MAI is idle again at the end of the snippet. There is no MAI state
        that carries across snippets, so the snippet can be placed anywhere.
      - It does not poll MAI_STATUS: RIG doesn't generate loops with a
        data-dependent exit. The wait is a fixed number of instructions. This
        needs an operation that has a deterministic latency. This is why MOD
        is 2^31 for the A2B and secAddMod operations and 0xffffffff for B2A: the
        B2A rejection sampling (which makes B2A latency data dependent) only
        rejects with probability 2^-32 with the latter.
      - All operands are legal (see the comments at each operation), whatever
        values the source WDRs hold. The inputs are constructed from the source
        WDRs with shifts and masks.

    The snippet doesn't use MAI_STATUS because polling would need a loop. Read
    results are architectural values that are unknown to the model.

    '''

    # The modulus of the modular operations: 2^31
    MOD_VAL = 1 << 31

    # Instructions between the start of the operation and the read of the
    # results. The longest latency is 23 cycles (B2A without a rejection).
    WAIT_INSNS = 30

    def __init__(self, cfg: Config, insns_file: InsnsFile) -> None:
        super().__init__()

        def get(mnemonic: str) -> Insn:
            return self._get_named_insn(insns_file, mnemonic)

        self.addi = get('addi')
        self.lui = get('lui')
        self.csrrw = get('csrrw')
        self.wsrw = get('bn.wsrw')
        self.wsrr = get('bn.wsrr')
        self.bn_xor = get('bn.xor')
        self.bn_not = get('bn.not')
        self.bn_and = get('bn.and')
        self.shv = get('bn.shv')
        self.addv = get('bn.addv')
        self.subv = get('bn.subv')

        # Look up the addresses of the CSRs and WSRs. If the instruction file
        # doesn't know about the MAI, disable the generator.
        wsr_type = self.wsrw.operands[0].op_type
        csr_type = self.csrrw.operands[1].op_type
        assert isinstance(wsr_type, IsrOperandType)
        assert isinstance(csr_type, IsrOperandType)
        wsrs = wsr_type.isrs.name_to_isr
        csrs = csr_type.isrs.name_to_isr
        needed_wsrs = ['mai_in0_s0', 'mai_in0_s1', 'mai_in1_s0', 'mai_in1_s1',
                       'mai_res_s0', 'mai_res_s1']
        if (any(n not in wsrs for n in needed_wsrs) or
                any(n not in csrs for n in ['mai_ctrl', 'mod0'])):
            self.disabled = True
            return

        self.wsr = {name: wsrs[name].address for name in needed_wsrs}
        self.csr_ctrl = csrs['mai_ctrl'].address
        self.csr_mod0 = csrs['mod0'].address

        # Enum values that we need
        self.elen_8s = self._enum_val(self.shv, 'elen', '.8s')
        self.shift_left = self._enum_val(self.shv, 'shift_type', '<<')
        self.shift_right = self._enum_val(self.shv, 'shift_type', '>>')

    @staticmethod
    def _enum_val(insn: Insn, operand_name: str, item: str) -> int:
        for operand in insn.operands:
            if operand.name == operand_name:
                return operand.op_type.items.index(item)  # type: ignore
        raise RuntimeError('No operand {} in {}'.format(operand_name,
                                                        insn.mnemonic))

    # Instruction constructors. Each returns a ProgInsn.

    def _addi(self, model: Model, grd: int, grs1: int, imm: int) -> ProgInsn:
        imm_op = self.addi.operands[2].op_type
        enc = imm_op.op_val_to_enc_val(imm, model.pc)
        assert enc is not None
        return ProgInsn(self.addi, [grd, grs1, enc], None)

    def _lui(self, model: Model, grd: int, imm: int) -> ProgInsn:
        imm_op = self.lui.operands[1].op_type
        enc = imm_op.op_val_to_enc_val(imm, model.pc)
        assert enc is not None
        return ProgInsn(self.lui, [grd, enc], None)

    def _csrrw(self, csr_addr: int, grs1: int) -> ProgInsn:
        return ProgInsn(self.csrrw, [0, csr_addr, grs1], ('csr', csr_addr))

    def _wsrw(self, wsr_name: str, wrs: int) -> ProgInsn:
        addr = self.wsr[wsr_name]
        return ProgInsn(self.wsrw, [addr, wrs], ('wsr', addr))

    def _wsrr(self, wrd: int, wsr_name: str) -> ProgInsn:
        addr = self.wsr[wsr_name]
        return ProgInsn(self.wsrr, [wrd, addr], ('wsr', addr))

    def _bn_xor(self, wrd: int, wrs1: int, wrs2: int) -> ProgInsn:
        return ProgInsn(self.bn_xor, [wrd, wrs1, wrs2, self.shift_left, 0, 0],
                        None)

    def _bn_and(self, wrd: int, wrs1: int, wrs2: int) -> ProgInsn:
        return ProgInsn(self.bn_and, [wrd, wrs1, wrs2, self.shift_left, 0, 0],
                        None)

    def _bn_not(self, wrd: int, wrs: int) -> ProgInsn:
        return ProgInsn(self.bn_not, [wrd, wrs, self.shift_left, 0, 0], None)

    def _shv(self, wrd: int, wrs: int, left: bool, bits: int) -> ProgInsn:
        shift_type = self.shift_left if left else self.shift_right
        return ProgInsn(self.shv,
                        [self.elen_8s, wrd, wrs, shift_type, bits],
                        None)

    def _addv(self, wrd: int, wrs1: int, wrs2: int) -> ProgInsn:
        return ProgInsn(self.addv, [self.elen_8s, wrd, wrs1, wrs2], None)

    def _subv(self, wrd: int, wrs1: int, wrs2: int) -> ProgInsn:
        return ProgInsn(self.subv, [self.elen_8s, wrd, wrs1, wrs2], None)

    # Operations. Each builds the instructions that write the input WSRs.
    #
    # src are WDRs with an architectural (but arbitrary) value. tmp are free
    # WDRs. The MAI idles before the first instruction and the modulus is
    # MOD_VAL for the modular operations (see the callers).

    def _build_secadd(self, model: Model, src: List[int],
                      tmp: List[int]) -> List[ProgInsn]:
        '''secAdd: any four values are legal shares of the two operands.'''
        return [self._wsrw('mai_in0_s0', src[0]),
                self._wsrw('mai_in0_s1', src[1]),
                self._wsrw('mai_in1_s0', src[2]),
                self._wsrw('mai_in1_s1', src[3])]

    def _build_a2b(self, model: Model, src: List[int],
                   tmp: List[int]) -> List[ProgInsn]:
        '''A2B: the arithmetic shares must be below MOD = 2^31.

        Shifting every element right by one gives values below 2^31. The sum
        of the two shares can be above MOD, so the conversion reduces then.

        '''
        return [self._shv(tmp[0], src[0], False, 1),
                self._shv(tmp[1], src[1], False, 1),
                self._wsrw('mai_in0_s0', tmp[0]),
                self._wsrw('mai_in0_s1', tmp[1])]

    def _build_b2a(self, model: Model, src: List[int],
                   tmp: List[int]) -> List[ProgInsn]:
        '''B2A: the secret (the XOR of the shares) must be below MOD = 2^31.

        If both shares are below 2^31 so is their XOR.

        '''
        return self._build_a2b(model, src, tmp)

    def _build_secaddmod(self, model: Model, src: List[int],
                         tmp: List[int]) -> List[ProgInsn]:
        '''secAddMod: needs inp1 + inp2 < MOD and the encoding

            a + b = inp1 + inp2 + 2^32 - MOD     (a, b are Boolean shared)

        With MOD = 2^31 this is a + b = inp1 + inp2 + 2^31. Construct:

          inp1, inp2 = src[0] >> 2, src[1] >> 2  (each below 2^30)
          w = inp1 + inp2 + 2^31                 (no overflow)
          a = w & src[2]                         (a <= w)
          b = w - a                              (a + b = w, no borrow)

        The Boolean shares of a and b use src[3] and src[4] as masks.

        '''
        inp1, inp2, zero, ones, const, wsum, a, b = tmp[:8]
        return [
            self._shv(inp1, src[0], False, 2),
            self._shv(inp2, src[1], False, 2),
            # The constant 0x80000000 in every element
            self._bn_xor(zero, src[0], src[0]),
            self._bn_not(ones, zero),
            self._shv(const, ones, True, 31),
            self._addv(wsum, inp1, inp2),
            self._addv(wsum, wsum, const),
            self._bn_and(a, wsum, src[2]),
            self._subv(b, wsum, a),
            # Boolean shares: (a ^ m0, m0) and (b ^ m1, m1)
            self._bn_xor(inp1, a, src[3]),
            self._bn_xor(inp2, b, src[4]),
            self._wsrw('mai_in0_s0', inp1),
            self._wsrw('mai_in0_s1', src[3]),
            self._wsrw('mai_in1_s0', inp2),
            self._wsrw('mai_in1_s1', src[4]),
        ]

    # Model updates

    @staticmethod
    def _update_model(model: Model, prog_insn: ProgInsn) -> None:
        '''Update the model for an instruction of the snippet.

        This is the same as model.update_for_insn, except for instructions that
        access a CSR or WSR. The generic update marks the accessed CSR / WSR as
        having a value. That would make the MAI CSRs and WSRs available to the
        random instruction generators, which must not use them, so we only
        update the registers here.

        '''
        if prog_insn.lsu_info is None:
            model.update_for_insn(prog_insn)
            return

        insn = prog_insn.insn
        for operand, op_val in zip(insn.operands, prog_insn.operands):
            op_type = operand.op_type
            if isinstance(op_type, RegOperandType) and not op_type.is_dest():
                model.read_reg(op_type.reg_type, op_val)
        for operand, op_val in zip(insn.operands, prog_insn.operands):
            op_type = operand.op_type
            if isinstance(op_type, RegOperandType) and op_type.is_dest():
                model.write_reg(op_type.reg_type, op_val, None, False)
        model.consume_fuel()

    # The generator

    def gen(self,
            cont: GenCont,
            model: Model,
            program: Program) -> Optional[GenRet]:
        op = random.choice(list(_MAI_OPS))
        modular = op != 'secadd'

        # Source WDRs: any register with an architectural value. They can
        # repeat, which only means that some operands are equal.
        src_type = self.bn_xor.operands[1].op_type
        src = []
        for _ in range(5):
            idx = model.pick_operand_value(src_type)
            if idx is None:
                return None
            src.append(idx)

        # Temporary WDRs: distinct, not const and not one of the sources.
        free = [idx for idx in range(32)
                if idx not in src and not model.is_const('wdr', idx)]
        if len(free) < 8:
            return None
        tmp = random.sample(free, 8)

        # A temporary GPR (not x0 or x1) for the MOD and MAI_CTRL values
        gpr = model.pick_operand_value(self.addi.operands[0].op_type,
                                       {0: 0, 1: 0})
        if gpr is None:
            return None

        insns: List[ProgInsn] = []

        if modular:
            # MOD := 2^31. Writing MOD0 sets bits 31:0, the only ones that the
            # MAI uses.
            if op == 'b2a':
                # MOD = 0xffffffff. B2A rejects a mask candidate when
                # (mask & smear(MOD)) >= MOD, which for 2^31 happens half of
                # the time and makes the latency data dependent. With this
                # MOD it only happens with probability 2^-32.
                insns.append(self._addi(model, gpr, 0, -1))
            else:
                insns.append(self._lui(model, gpr, self.MOD_VAL >> 12))
            insns.append(self._csrrw(self.csr_mod0, gpr))

        builder = getattr(self, '_build_' + op)
        insns += builder(model, src, tmp)

        # Start the operation: MAI_CTRL = (op << 1) | START
        insns.append(self._addi(model, gpr, 0, (_MAI_OPS[op] << 1) | 1))
        insns.append(self._csrrw(self.csr_ctrl, gpr))

        # Wait until the operation has certainly ended, then read the results.
        nop = self._addi(model, 0, 0, 0)
        insns += [nop] * self.WAIT_INSNS
        insns.append(self._wsrr(tmp[0], 'mai_res_s0'))
        insns.append(nop)  # a dummy instruction between the reads (SCA)
        insns.append(self._wsrr(tmp[1], 'mai_res_s1'))

        n = len(insns)
        if model.fuel < n:
            return None
        if program.space < n + 1:
            return None
        if program.get_insn_space_at(model.pc) < n + 2:
            return None

        snippet = ProgSnippet(model.pc, insns)
        snippet.insert_into_program(program)

        for prog_insn in insns:
            self._update_model(model, prog_insn)

        model.pc += 4 * n
        return (snippet, model)
