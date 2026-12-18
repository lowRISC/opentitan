# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

import io
import re
import unittest
from typing import Union

from reggen.gen_tock import gen_field_definitions
from reggen.ip_block import IpBlock
from reggen.register import Register

# A minimal block with representative auto_split field placements:
# at bit 0, above bit 0 following another field, and above bit 0 with the
# register's low bits unused. The interrupt list is auto_split too, since
# gen_field_definitions takes the IpBlock itself for interrupt registers.
BLOCK_HJSON = '''
{
  name: "split_test",
  cip_id: 99,
  version: "1.0.0",
  clocking: [{clock: "clk_i", reset: "rst_ni"}],
  bus_interfaces: [{protocol: "tlul", direction: "device"}],
  interrupt_list: [
    {name: "irq", width: 4, desc: "x", auto_split: "true"},
  ],
  registers: [
    {name: "AT_ZERO", desc: "x", swaccess: "rw", hwaccess: "hro",
     fields: [
       {bits: "7:0", name: "a", desc: "x", auto_split: "true"},
       {bits: "15:8", name: "b", desc: "x"},
     ]},
    {name: "AFTER_FIELD", desc: "x", swaccess: "rw", hwaccess: "hro",
     fields: [
       {bits: "3:0", name: "lo", desc: "x"},
       {bits: "11:4", name: "mid", desc: "x", auto_split: "true"},
     ]},
    {name: "ABOVE_GAP", desc: "x", swaccess: "rw", hwaccess: "hro",
     fields: [
       {bits: "15:8", name: "hi", desc: "x", auto_split: "true"},
     ]},
  ],
}
'''

# One generated Tock field: NAME OFFSET(n) NUMBITS(w) [
FIELD_RE = re.compile(r'^(\w+) OFFSET\((\d+)\) NUMBITS\((\d+)\) \[', re.M)


def generated_fields(reg_or_block: Union[Register, IpBlock],
                     name: str) -> list[tuple[str, int, int]]:
    out = io.StringIO()
    gen_field_definitions(out, reg_or_block, name, 32)
    return [(m.group(1), int(m.group(2)), int(m.group(3)))
            for m in FIELD_RE.finditer(out.getvalue())]


def expected_split(name: str, lsb: int, msb: int) -> list[tuple[str, int, int]]:
    return [(f'{name}_{bit}', bit, 1) for bit in range(lsb, msb + 1)]


class TestAutoSplit(unittest.TestCase):
    block: IpBlock
    regs: dict[str, Register]

    @classmethod
    def setUpClass(cls) -> None:
        cls.block = IpBlock.from_text(BLOCK_HJSON, [], 'gen_tock_test')
        regs = next(iter(cls.block.reg_blocks.values())).flat_regs
        cls.regs = {reg.name: reg for reg in regs}

    def test_split_field_at_bit_zero(self) -> None:
        self.assertEqual(generated_fields(self.regs['AT_ZERO'], 'AT_ZERO'),
                         expected_split('A', 0, 7) + [('B', 8, 8)])

    def test_split_field_after_another_field(self) -> None:
        self.assertEqual(generated_fields(self.regs['AFTER_FIELD'], 'AFTER_FIELD'),
                         [('LO', 0, 4)] + expected_split('MID', 4, 11))

    def test_split_field_above_unused_low_bits(self) -> None:
        self.assertEqual(generated_fields(self.regs['ABOVE_GAP'], 'ABOVE_GAP'),
                         expected_split('HI', 8, 15))

    def test_split_interrupts(self) -> None:
        self.assertEqual(generated_fields(self.block, 'INTR'),
                         expected_split('IRQ', 0, 3))


if __name__ == '__main__':
    unittest.main()
