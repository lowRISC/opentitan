# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Runner selection and fault campaign plans. make check."""
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch
import unittest

import run
from run import ALL_TESTS, FAULTS, fault_plan, fault_selection, select_tests


def names(suite):
    return [name for _, name in select_tests(suite)]


class SelectionTest(unittest.TestCase):
    def test_counts_and_names(self):
        self.assertEqual(len(ALL_TESTS), 41)
        self.assertEqual(len(set(ALL_TESTS)), 41)
        self.assertEqual(sorted(names("regression")), sorted(ALL_TESTS))
        self.assertEqual(select_tests("ctrl_basic"), select_tests("controller")[:5])


class FaultPlanTest(unittest.TestCase):
    def test_plans(self):
        plan = fault_plan()
        clean = [(s, t) for _, s, t, f in plan if f is None]
        faults = [f for *_, f in plan if f]
        self.assertEqual(len(FAULTS), 23)
        self.assertEqual(sorted(faults), sorted(FAULTS))
        self.assertEqual(len(clean), len(set(clean)))
        # Independently list the expected clean controls for the fault campaign.
        hosts = {
            "ctrl_active_reset", "ctrl_addr_nack", "ctrl_halt_reset", "ctrl_halt_write",
            "ctrl_imm_wroc", "ctrl_queue_error", "ctrl_read_nack_length",
            "ctrl_read_nack_recovery", "ctrl_repeated_start", "ctrl_response_pressure",
            "ctrl_sdr_read", "ctrl_sdr_write", "ctrl_short_read", "ctrl_word_boundaries",
            "ctrl_write_nack_retry", "ctrl_wroc_error"
        }
        self.assertEqual(set(clean), {("ctrl_basic", None)} | {(None, t) for t in hosts})
        self.assertEqual([f for _, _, _, f in plan[len(clean):]], faults)
        self.assertEqual(len({case for case, *_ in plan}), len(plan))
        for fault in faults:
            self.assertIn(fault_selection(fault), clean)
            host = select_tests(*fault_selection(fault))
            self.assertTrue(host)
            self.assertIn(FAULTS[fault][1], [name for _, name in host])

    def test_campaign_verdict(self):
        plan = [("clean", None, "host", None), ("mutated", None, "host", "fault")]
        for clean, detected, expected in [
            ("pass", True, 0), ("pass", False, 1), ("fail", True, 1), ("error", True, 1)
        ]:
            result = [{"status": clean}, {"fault_detected": detected}]
            if clean == "error":
                result[0] = RuntimeError("simulator unavailable")
            with self.subTest(clean=clean, detected=detected), TemporaryDirectory() as root:
                with patch.object(run, "fault_plan", return_value=plan), patch.object(
                        run, "run_case", side_effect=result), patch("builtins.print"):
                    rc = run.run_faults(SimpleNamespace(faults=True), Path(root), None, {})
                self.assertEqual(rc, expected)
