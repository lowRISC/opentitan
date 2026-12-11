# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Run with make check. No simulator required."""
from contextlib import redirect_stderr
from io import StringIO
from types import SimpleNamespace
import unittest
import xml.etree.ElementTree as ET

from registers import registers
from run import SMOKE_TESTS, check_results
from tti import Target, RxDescriptor


class ResultsTest(unittest.TestCase):
    def verdict(self, names, selected=SMOKE_TESTS, module="test_smoke", outcome=None):
        suite = ET.Element("testsuite")
        for name in names:
            case = ET.SubElement(suite, "testcase", classname=module, name=name)
            if outcome:
                ET.SubElement(case, outcome)
        with redirect_stderr(StringIO()):
            return check_results(StringIO(ET.tostring(suite, encoding="unicode")),
                                 "test_smoke", selected)["status"]

    def test_exact_identities(self):
        self.assertEqual(self.verdict(reversed(SMOKE_TESTS)), "pass")
        self.assertEqual(self.verdict(SMOKE_TESTS[:1], SMOKE_TESTS[:1]), "pass")
        self.assertEqual(self.verdict(SMOKE_TESTS[:1] * 5), "fail")
        self.assertEqual(self.verdict(SMOKE_TESTS[1:2], SMOKE_TESTS[:1]), "fail")
        self.assertEqual(self.verdict(SMOKE_TESTS, module="other"), "fail")
        self.assertEqual(self.verdict([]), "fail")

    def test_nonpasses(self):
        for outcome in ("skipped", "failure", "error"):
            with self.subTest(outcome=outcome):
                self.assertEqual(self.verdict(SMOKE_TESTS, outcome=outcome), "fail")


class RegisterTest(unittest.TestCase):
    def test_offsets(self):
        reg = registers()
        self.assertEqual(reg.HCI_VERSION, 0x180)
        self.assertEqual(reg.TARG_ADDR_0, 0x3ac)
        self.assertEqual(reg.TTI_PORTS, 0x440)


class RxTest(unittest.IsolatedAsyncioTestCase):
    def receiver(self, descriptors, words):
        reg = SimpleNamespace(TARG_QUEUE_STATUS_LEVEL=0, TARG_BUF_STATUS_LEVEL=4, TTI_PORTS=8)

        async def read(address):
            if address == reg.TARG_QUEUE_STATUS_LEVEL:
                return 0x100 | len(descriptors)
            if address == reg.TARG_BUF_STATUS_LEVEL:
                return 0x10000 | len(words)
            self.assertIn(address, (8, 12))
            return (descriptors if address == 8 else words).pop(0)

        return Target(SimpleNamespace(read=read), reg, clk=None)

    def test_descriptor(self):
        self.assertEqual(RxDescriptor.decode(0xD09B8003),
                         RxDescriptor(True, True, 2, 1, 0x1B, True, 3))

    async def test_split_then_combined(self):
        rx = self.receiver([0x809B0004, 0x409B0001, 0xC09B0001],
                           [0x04030201, 0xFFFFFF05, 0xAA])
        first = await rx.receive()
        self.assertEqual(first.data, bytes(range(1, 6)))
        self.assertEqual(len(first.descriptors), 2)
        self.assertEqual(await rx.levels(), (1, 1))
        self.assertEqual((await rx.receive()).data, bytes([0xAA]))
        self.assertEqual(await rx.levels(), (0, 0))

    async def test_invalid_order_and_missing_data(self):
        for descriptors in ([0x409B0000], [0x809B0000, 0xC09B0000]):
            with self.assertRaisesRegex(AssertionError, "Start"):
                await self.receiver(descriptors, []).receive()
        with self.assertRaisesRegex(AssertionError, "RX timeout"):
            await self.receiver([0xC09B0001], []).receive()
