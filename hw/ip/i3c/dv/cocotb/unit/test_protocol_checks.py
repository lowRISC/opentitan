# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Independent positive and negative vectors for controller protocol checks."""
from dataclasses import replace
from types import SimpleNamespace
import unittest

from monitor import Bit, Cond, Expect, check_frames, decode
from ccc import address_assignment, ccc_command
from ibi import check_ibi_frame


def bits(word, peer=False):
    for i in reversed(range(8)):
        value = word >> i & 1
        yield Bit(value, int(not peer and not value), 0, value if peer else 1)


class ProtocolCheckTest(unittest.TestCase):
    def test_owners(self):
        seq = [Cond("S"), *bits(0x36), Bit(0, 0, 1, 0, peers=(0, 1)), Cond("P")]
        expected = [Expect(0x1b, False, owners=frozenset({0}))]
        check_frames(decode(seq)[0], expected)
        for drives in [(0, 0), (1, 0)]:
            seq[-2] = replace(seq[-2], peers=drives)
            with self.assertRaisesRegex(AssertionError, "ACK pulled low by peers"):
                check_frames(decode(seq)[0], expected)

    def test_ibi_ack_direction(self):
        requester = SimpleNamespace(start_time=10, address=0x1b, mdb=None)
        events = [Cond("S", 10), *bits(0x37, True), Bit(0, 1, 0, 1), Cond("P")]
        check_ibi_frame(events, requester, acked=True)
        events[-2] = Bit(0, 0, 1, 0)
        with self.assertRaisesRegex(AssertionError, "requester pulls SDA low"):
            check_ibi_frame(events, requester, acked=True)

    def test_ccc_commands(self):
        self.assertEqual(ccc_command(1, 0, 0x8d, read=True, length=6), (0xe000c688, 0x60000))
        self.assertEqual(address_assignment(4, 0, 0x87), (0xc40043a2, 0))
