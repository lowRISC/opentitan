# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Run with make check. No simulator required."""
from contextlib import redirect_stderr
from io import StringIO
from types import SimpleNamespace
import unittest
import xml.etree.ElementTree as ET

from checks import check_write
from registers import registers
from run import (CONTROLLER_TESTS, EXTENDED_TESTS, SMOKE_TESTS,
                 check_results, select_tests)
from tti import Target, RxDescriptor


class ResultsTest(unittest.TestCase):
    def verdict(self, cases, selected, outcome=None):
        suite = ET.Element("testsuite")
        for module, name in cases:
            case = ET.SubElement(suite, "testcase", classname=module, name=name)
            if outcome:
                ET.SubElement(case, outcome)
        with redirect_stderr(StringIO()):
            return check_results(StringIO(ET.tostring(suite, encoding="unicode")),
                                 selected)["status"]

    def test_selection(self):
        smoke = [("test_smoke", name) for name in SMOKE_TESTS]
        extended = [("test_extended", name) for name in EXTENDED_TESTS]
        controller = [("test_controller", name) for name in CONTROLLER_TESTS]
        self.assertEqual(len(smoke + extended), 13)
        self.assertEqual(select_tests("ctrl_basic"), controller)
        controller += [
            ("test_controller_extra", "ctrl_imm_wroc"),
            ("test_controller_extra", "ctrl_short_read"),
            ("test_controller_extra", "ctrl_word_boundaries"),
            ("test_controller_extra", "ctrl_repeated_start"),
            ("test_controller_extra", "ctrl_write_nack_retry"),
            ("test_controller_extra", "ctrl_wroc_error"),
            ("test_queues_reset", "ctrl_response_pressure"),
            ("test_queues_reset", "ctrl_active_reset"),
            ("test_queues_reset", "ctrl_queue_error"),
            ("test_halt", "ctrl_halt_write"),
            ("test_halt", "ctrl_halt_reset"),
            ("test_halt", "ctrl_halt_invalid"),
            ("test_halt", "ctrl_halt_masked"),
            ("test_retry", "ctrl_halt_retry"),
            ("test_nack_recovery", "ctrl_read_nack_recovery"),
            ("test_nack_recovery", "ctrl_halt_read"),
            ("test_length", "ctrl_read_nack_length"),
            ("test_ibi_diagnostics", "ctrl_ibi_payload"),
            ("test_ibi_diagnostics", "ctrl_ibi_no_payload"),
            ("test_ibi_diagnostics", "ctrl_ibi_full"),
            ("test_ccc", "ctrl_getpid"),
            ("test_ccc", "ctrl_setdasa"),
            ("test_ccc", "ctrl_ccc_refusal"),
            ("test_ccc", "ctrl_getpid_retry_zero"),
            ("test_ccc", "ctrl_getpid_retry_two"),
            ("test_ccc", "ctrl_setdasa_invalid"),
            ("test_hdr", "ctrl_hdr_write"),
        ]
        self.assertEqual(select_tests(), smoke)
        self.assertEqual(select_tests("extended"), extended)
        self.assertEqual(select_tests("target"), smoke + extended)
        self.assertEqual(select_tests("controller"), controller)
        self.assertEqual(select_tests("regression"), smoke + extended + controller)
        self.assertEqual(len(controller), 32)
        for module, name in smoke + extended + controller:
            self.assertEqual(select_tests(test=name), [(module, name)])

    def test_exact_identities(self):
        cases = select_tests("regression")
        self.assertEqual(self.verdict(reversed(cases), cases), "pass")
        self.assertEqual(self.verdict(cases[:1], cases[:1]), "pass")
        self.assertEqual(self.verdict(cases[:1] * len(cases), cases), "fail")
        self.assertEqual(self.verdict(cases[1:2], cases[:1]), "fail")
        self.assertEqual(self.verdict(cases[:-1], cases), "fail")
        wrong_module = cases[:-1] + [("test_smoke", cases[-1][1])]
        self.assertEqual(self.verdict(wrong_module, cases), "fail")
        self.assertEqual(self.verdict([], cases), "fail")

    def test_nonpasses(self):
        cases = select_tests("extended")
        for outcome in ("skipped", "failure", "error"):
            with self.subTest(outcome=outcome):
                self.assertEqual(self.verdict(cases, cases, outcome=outcome), "fail")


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

    async def test_virtual_target_routing(self):
        # VT1, private address 0x2b, one byte. Reject the right payload with
        # a wrong target bitmap, wrong address or group designation.
        word = 0xC12B0001
        transfer = await self.receiver([word], [0xAB]).receive()
        check_write(transfer, b"\xAB", vt=1)
        for mask in (1 << 23, 1 << 16, 1 << 15):
            with self.subTest(mask=mask):
                transfer = await self.receiver([word ^ mask], [0xAB]).receive()
                with self.assertRaises(AssertionError):
                    check_write(transfer, b"\xAB", vt=1)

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
