# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

import random
from typing import Dict, List, Optional

from shared.insn_yaml import Insn, InsnsFile
from shared.operand import IsrOperandType

from ..config import Config
from ..model import Model
from ..program import ProgInsn, Program
from ..snippet import ProgSnippet
from ..snippet_gen import GenCont, GenRet, SnippetGen

# The MAI operations that the snippet uses, as named by the values of the
# OPERATION field (MAI_CTRL[5:1]) in csr.yml. The snippet looks up the numeric
# codes there. They are the constants that go into that field (the field value,
# not the bit position of a bit that is set).
_MAI_OP_NAMES = {
    'secadd': 'secAdd',
    'secaddmod': 'secAddMod',
    'a2b': 'A2B',
    'b2a': 'B2A'
}

# MAI_CTRL: START is bit 0 and OPERATION is bits [5:1].
_MAI_CTRL_START = 1
_MAI_CTRL_OP_SHIFT = 1

# The number of temporary WDRs that each operation needs. The readback always
# uses two, and secAddMod uses eight.
_TMP_WDRS_NEEDED = {
    'secadd': 2,
    'secaddmod': 8,
    'a2b': 2,
    'b2a': 2
}


class MAI(SnippetGen):
    '''A snippet that runs one operation on the masking accelerator (MAI)

    The MAI has a protocol that software must follow (see "MAI usage" in the
    OTBN theory of operation): MAI_CTRL may only be written when the MAI is not
    busy and the input WSRs only when the inputs have been taken over.
    Violating this protocol is a software error. As such, random reads and writes of the MAI
    CSRs and WSRs would almost always kill the program.

    The other snippet generators don't emit instructions that access the MAI
    CSRs and WSRs, because they only pick CSRs and WSRs that the model knows
    about, and the MAI registers are not among them.
    This snippet generates a complete and legal use of the MAI instead:

      - It sets MOD, writes the input WSRs, starts the operation, waits until
        the MAI is certainly idle again, and reads back both result shares.
      - The MAI is idle again at the end of the snippet. There is no MAI state
        that carries across snippets, so the snippet can be placed anywhere.
      - The snippet does not poll MAI_STATUS: RIG doesn't generate loops with a
        data-dependent exit. The wait is a fixed number of instructions. This
        needs an operation that has a deterministic latency. This is why MOD
        is 2^31 for the A2B and secAddMod operations and 0xffffffff for B2A: the
        B2A rejection sampling (which makes B2A latency data dependent) only
        rejects with probability 2^-32 with the latter.
      - All operands are legal (see the comments at each operation), whatever
        values the source WDRs hold. The inputs are constructed from the source
        WDRs with shifts and masks.

    '''

    # The modulus of secAddMod and A2B: 2^31. B2A uses 0xffffffff, see gen().
    MOD_VAL = 1 << 31

    # Number of instructions between the start of the operation and the read of the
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

        # Look up the addresses of the CSRs and WSRs.
        wsr_type = self.wsrw.operands[0].op_type
        csr_type = self.csrrw.operands[1].op_type
        assert isinstance(wsr_type, IsrOperandType)
        assert isinstance(csr_type, IsrOperandType)
        wsrs = wsr_type.isrs.name_to_isr
        csrs = csr_type.isrs.name_to_isr
        needed_wsrs = ['mai_in0_s0', 'mai_in0_s1', 'mai_in1_s0', 'mai_in1_s1',
                       'mai_res_s0', 'mai_res_s1']
        for name in needed_wsrs:
            if name not in wsrs:
                raise RuntimeError('No {} WSR in the WSR file.'
                                   .format(name.upper()))
        for name in ['mai_ctrl', 'mod0']:
            if name not in csrs:
                raise RuntimeError('No {} CSR in the CSR file.'
                                   .format(name.upper()))

        # The numeric code of each operation is the value of the OPERATION
        # field of MAI_CTRL in csr.yml.
        ctrl_bits = csrs['mai_ctrl'].bits.get('5-1')
        op_values = None
        if isinstance(ctrl_bits, dict):
            op_values = ctrl_bits.get('values')
        self.op_codes: Dict[str, int] = {}
        if isinstance(op_values, dict):
            name_to_code = {str(name): int(code)
                            for code, name in op_values.items()}
            self.op_codes = {op: name_to_code[csr_name]
                             for op, csr_name in _MAI_OP_NAMES.items()
                             if csr_name in name_to_code}
        for op, csr_name in _MAI_OP_NAMES.items():
            if op not in self.op_codes:
                raise RuntimeError('No {} value for the OPERATION field of '
                                   'MAI_CTRL in the CSR file.'
                                   .format(csr_name))

        # The addresses of the WSRs and CSRs that the snippet uses.
        self.wsr_addr = {name: wsrs[name].address for name in needed_wsrs}
        self.csr_ctrl_addr = csrs['mai_ctrl'].address
        self.csr_mod0_addr = csrs['mod0'].address

        # Encoding values of enum operands, looked up from the instruction file.
        # The snippet uses the .8s element length and the << and >> shift types.
        self.elen_8s = self._enum_val(self.shv, 'elen', '.8s')
        self.shift_left = self._enum_val(self.shv, 'shift_type', '<<')
        self.shift_right = self._enum_val(self.shv, 'shift_type', '>>')

    @staticmethod
    def _enum_val(insn: Insn, operand_name: str, item: str) -> int:
        '''Get the encoded value of one choice of an enum operand

        Look up the operand called operand_name of insn and return the item
        encoding, which is its position in the operand's list of allowed values.
        For example, the "<<" and ">>" choices of bn.shv's shift_type operand
        encode as 0 and 1. Raise a RuntimeError if insn has no such operand.

        '''
        for operand in insn.operands:
            if operand.name == operand_name:
                return operand.op_type.items.index(item)  # type: ignore
        raise RuntimeError('No operand {} in {}'.format(operand_name,
                                                        insn.mnemonic))

    # Instruction constructors.

    def _addi(self, model: Model, grd: int, grs1: int, imm: int) -> ProgInsn:
        imm_op = self.addi.operands[2].op_type
        enc = imm_op.op_val_to_enc_val(imm, model.pc)
        # This only returns None if the operand has no known width or is PC
        # relative, which isn't true for the addi immediate. A value that
        # doesn't fit raises a ValueError instead.
        assert enc is not None
        return ProgInsn(self.addi, [grd, grs1, enc], None)

    def _lui(self, model: Model, grd: int, imm: int) -> ProgInsn:
        imm_op = self.lui.operands[1].op_type
        enc = imm_op.op_val_to_enc_val(imm, model.pc)
        # This only returns None if the operand has no known width or is PC
        # relative, which isn't true for the lui immediate. A value that
        # doesn't fit raises a ValueError instead.
        assert enc is not None
        return ProgInsn(self.lui, [grd, enc], None)

    def _csrrw(self, csr_addr: int, grs1: int) -> ProgInsn:
        return ProgInsn(self.csrrw, [0, csr_addr, grs1], ('csr', csr_addr))

    def _wsrw(self, wsr_name: str, wrs: int) -> ProgInsn:
        addr = self.wsr_addr[wsr_name]
        return ProgInsn(self.wsrw, [addr, wrs], ('wsr', addr))

    def _wsrr(self, wrd: int, wsr_name: str) -> ProgInsn:
        addr = self.wsr_addr[wsr_name]
        return ProgInsn(self.wsrr, [wrd, addr], ('wsr', addr))

    def _bn_xor(self, wrd: int, wrs1: int, wrs2: int) -> ProgInsn:
        return ProgInsn(self.bn_xor,
                        [wrd, wrs1, wrs2, self.shift_left, 0, 0],
                        None)

    def _bn_and(self, wrd: int, wrs1: int, wrs2: int) -> ProgInsn:
        return ProgInsn(self.bn_and,
                        [wrd, wrs1, wrs2, self.shift_left, 0, 0],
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

    def _build_secadd(self, model: Model, src: List[int],
                      tmp: List[int]) -> List[ProgInsn]:
        '''secAdd: any four values are legal shares of the two operands.

        src[0:4] are WDRs with an architectural (but arbitrary) value. tmp is
        not used. The MAI is idle on entry. MOD is not used by secAdd.

        '''
        writes = [self._wsrw('mai_in0_s0', src[0]),
                  self._wsrw('mai_in0_s1', src[1]),
                  self._wsrw('mai_in1_s0', src[2]),
                  self._wsrw('mai_in1_s1', src[3])]
        # Only the set of writes matters, not their order, so shuffle them.
        random.shuffle(writes)
        return writes

    def _build_a2b(self, model: Model, src: List[int],
                   tmp: List[int]) -> List[ProgInsn]:
        '''A2B: the arithmetic shares must be below MOD = 2^31.

        Shifting every element right by one gives values below 2^31. The sum
        of the two shares can be above MOD, so the conversion reduces then.

        src[0:2] are WDRs with an architectural (but arbitrary) value. tmp[0:2]
        are free WDRs. The MAI is idle on entry and MOD is already 2^31.

        '''
        shifts = [self._shv(tmp[0], src[0], False, 1),
                  self._shv(tmp[1], src[1], False, 1)]
        writes = [self._wsrw('mai_in0_s0', tmp[0]),
                  self._wsrw('mai_in0_s1', tmp[1])]
        # Only the set of writes matters, not their order, so shuffle them.
        # They stay after the shifts, which produce the values to write.
        random.shuffle(writes)
        return shifts + writes

    def _build_b2a(self, model: Model, src: List[int],
                   tmp: List[int]) -> List[ProgInsn]:
        '''B2A: the secret (the XOR of the shares) must be below MOD.

        MOD is 0xffffffff here. Both shares are below 2^31, so is their XOR.

        src[0:2] are WDRs with an architectural (but arbitrary) value. tmp[0:2]
        are free WDRs. The MAI is idle on entry and MOD is already 0xffffffff.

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

        src[0:5] are WDRs with an architectural (but arbitrary) value. tmp[0:8]
        are free WDRs. The MAI is idle on entry and MOD is already 2^31.

        '''
        inp1, inp2, zero, ones, const, wsum, a, b = tmp[:8]
        insns = [
            self._shv(inp1, src[0], False, 2),
            self._shv(inp2, src[1], False, 2),
            # Build const, the constant 2^32 - MOD = 0x80000000 in every
            # element of the WDR, in three steps:
            #   zero  = src[0] ^ src[0]       all bits clear
            #   ones  = ~zero                 all bits set (0xffffffff per element)
            #   const = ones << 31            per element, only bit 31 is left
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
        ]
        # The inputs of secAddMod are written in the same way as the inputs of
        # secAdd: the shares (a ^ m0, m0) and (b ^ m1, m1).
        return insns + self._build_secadd(model, [inp1, src[3], inp2, src[4]],
                                          tmp)

    def gen(self,
            cont: GenCont,
            model: Model,
            program: Program) -> Optional[GenRet]:
        # Source WDRs: any register with an architectural value. Each one is
        # picked independently, so the same register can be picked more than
        # once and then supplies several operation inputs.
        #
        # The sources are only read, as WDR source operands, so the type of any
        # such operand will do to pick them. We use the first source operand
        # of bn.xor.
        src_type = self.bn_xor.operands[1].op_type
        src = []
        for _ in range(5):
            idx = model.pick_operand_value(src_type)
            if idx is None:
                return None
            src.append(idx)

        # Temporary WDRs: the snippet needs distinct WDRs that it can overwrite
        # (see _TMP_WDRS_NEEDED for how many). They must not be one of the
        # sources, because the snippet still reads those later, and must not be
        # const (for example, loop counters).
        free = [idx for idx in range(32)
                if idx not in src and not model.is_const('wdr', idx)]

        # Pick an operation that fits in the free WDRs. If there are fewer than
        # 8, this leaves out secAddMod. If there are too few for any operation,
        # give up.
        fitting = [op for op in self.op_codes
                   if _TMP_WDRS_NEEDED[op] <= len(free)]
        if not fitting:
            return None
        op = random.choice(fitting)
        modular = op != 'secadd'
        tmp = random.sample(free, _TMP_WDRS_NEEDED[op])

        # A temporary GPR (not x0 or x1) for the MOD and MAI_CTRL values
        gpr = model.pick_operand_value(self.addi.operands[0].op_type,
                                       {0: 0, 1: 0})
        if gpr is None:
            return None

        insns: List[ProgInsn] = []

        if modular:
            # Set MOD. Writing MOD0 sets bits 31:0, the only ones that the MAI
            # uses. secAddMod and A2B use MOD = 2^31.
            #
            # B2A uses MOD = 0xffffffff instead. It rejects a mask candidate
            # when (mask & smear(MOD)) >= MOD, where smear is _mod_smear in the
            # simulator's mai.py (dv/otbnsim/sim/mai.py). It sets every bit
            # below the most significant set bit of MOD. For 2^31 the rejection
            # happens half of the time and makes the latency data dependent.
            # With 0xffffffff it only happens with probability 2^-32. addi with
            # -1 gives this value because the immediate is sign extended.
            if op == 'b2a':
                insns.append(self._addi(model, gpr, 0, -1))
            else:
                # lui puts its immediate in bits 31:12 of gpr, so pass
                # MOD_VAL >> 12 to get MOD_VAL in gpr. That is exact because
                # the low 12 bits of MOD_VAL (2^31) are zero.
                insns.append(self._lui(model, gpr, self.MOD_VAL >> 12))
            insns.append(self._csrrw(self.csr_mod0_addr, gpr))

        # Every operation in _MAI_OP_NAMES has a _build_<op> method that
        # writes the input WSRs.
        builder = getattr(self, '_build_' + op, None)
        assert builder is not None, 'No builder for the {} operation.'.format(op)
        insns += builder(model, src, tmp)

        # Start the operation: MAI_CTRL = (op << 1) | START
        ctrl_val = ((self.op_codes[op] << _MAI_CTRL_OP_SHIFT) |
                    _MAI_CTRL_START)
        insns.append(self._addi(model, gpr, 0, ctrl_val))
        insns.append(self._csrrw(self.csr_ctrl_addr, gpr))

        # Wait until the operation has certainly ended, then read the results.
        nop = self._addi(model, 0, 0, 0)
        insns += [nop] * self.WAIT_INSNS
        insns.append(self._wsrr(tmp[0], 'mai_res_s0'))
        # A dummy instruction between the reads of the two result shares avoids
        # leakage when reading them.
        insns.append(nop)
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
            model.update_for_insn(prog_insn)

        model.pc += 4 * n
        return (snippet, model)
