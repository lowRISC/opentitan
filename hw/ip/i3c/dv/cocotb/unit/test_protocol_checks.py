# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Independent positive and negative vectors for controller protocol checks."""
from dataclasses import replace
import unittest

from monitor import Bit, Cond, Expect, check_frames, decode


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
