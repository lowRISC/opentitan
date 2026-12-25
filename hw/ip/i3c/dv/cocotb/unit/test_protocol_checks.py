# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Independent positive and negative vectors for controller protocol checks."""
from dataclasses import replace
from types import SimpleNamespace
import unittest

from ibi import check_ibi_frame
from ccc import address_assignment, ccc_command
from hdr import Rec, check_hdr_write, crc5, parity2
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

    def test_hdr_write_lines(self):
        # A short reference trace. Index samples by the following SCL edge.
        recs = []

        def emit(scl, sda, en=1, peer=1):
            recs.append(Rec(40 * len(recs), scl, sda, en, sda, peer))

        emit(1, 1, 0)
        emit(1, 0)
        emit(0, 0)
        for i, bit in enumerate("11111100" "0" "00100000" "0"):
            for scl in (0, 1, 0):
                emit(scl, int(bit), int(i != 8), int(i != 8))

        # Command 0x2536, data 0xa50f and CRC 0x15, including setup.
        bits = ("01" "0010010100110110" "11"
                "10" "1010010100001111" "01"
                "01" "1100" "10101" "1")
        samples = []
        for i, bit in enumerate(bits):
            samples.append(len(recs))
            emit(i % 2, int(bit))
            emit(1 - i % 2, int(bit), int(i != len(bits) - 1))
        for bit in "0101010":
            emit(0, int(bit))
        emit(1, 0)
        emit(1, 1, 0)

        def check(trace):
            return check_hdr_write(trace, 0x1b, 0x25, bytes.fromhex("a50f"))

        self.assertEqual(check(recs), [])
        for i, change, msg in [(20, dict(en=0), "ownership"),
                               (21, dict(peer=0, en=0), "ownership"),
                               (21, dict(sda=1, drive=1), "preamble 11"),
                               (-1, dict(sda=0), "CRC setup")]:
            bad = recs.copy()
            k = samples[i]
            bad[k] = replace(bad[k], **change)
            self.assertTrue(any(msg in error for error in check(bad)), msg)
        bad = recs.copy()
        k = samples[-1] + 1
        bad[k] = replace(bad[k], en=1)
        self.assertTrue(any("not parked" in error for error in check(bad)))

    def test_hdr_check_polynomials(self):
        # Compare the shift implementation against polynomial long division.
        value = 0x2537a50f3cc3e17e
        polynomial = 0b100101
        remainder = (0x1f << 64) ^ (value << 5)
        while remainder.bit_length() > 5:
            remainder ^= polynomial << (remainder.bit_length() - 6)
        seq = [int(i) for i in f"{value:064b}"]
        self.assertEqual(crc5(seq), remainder)
        for i in range(len(seq)):
            bad = seq.copy()
            bad[i] ^= 1
            self.assertNotEqual(crc5(bad), remainder)
        self.assertEqual([parity2(x) for x in [0, 1, 2, 3, 0xffff]], [1, 0, 3, 2, 1])
