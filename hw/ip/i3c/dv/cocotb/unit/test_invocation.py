# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""run.py and make invocations select exactly one suite or test. make check."""
from contextlib import redirect_stderr
from io import StringIO
import re
import shlex
import unittest

import run
from paths import ROOT

# Targets that run Python, with the command line after it.
MAKEFILE = (ROOT / "Makefile").read_text()
RECIPES = dict(re.findall(r"(?m)^([\w-]+):\n\t\$\(PYTHON\) (.*)$", MAKEFILE))


class SelectionTest(unittest.TestCase):
    """A repeated selection must fail instead of the last one silently winning."""

    def parse(self, argv):
        """Parse argv with run.py's parser."""
        return run.arguments().parse_args(argv)

    def rejects(self, argv, reason):
        """Check that parsing argv fails with reason in the error message."""
        stderr = StringIO()
        with redirect_stderr(stderr), self.assertRaises(SystemExit):
            self.parse(argv)
        self.assertIn(reason, stderr.getvalue())

    def test_one_selection(self):
        """Accept one suite or one test, in either option spelling."""
        self.assertIsNone(self.parse([]).suite)  # main() then selects smoke
        for argv in (["--suite", "extended"], ["--suite=extended"],
                     ["--waves", "--suite", "extended"]):
            with self.subTest(argv=argv):
                self.assertEqual(self.parse(argv).suite, "extended")
        self.assertEqual(self.parse(["--test", "smoke_sdr_read"]).test, "smoke_sdr_read")

    def test_repeats(self):
        """Reject a repeated selection and a suite combined with a test."""
        for argv in (["--suite", "extended", "--suite", "smoke"],
                     ["--suite=smoke", "--suite=smoke"],
                     ["--suite", "extended", "--suite=extended"],
                     ["--su", "extended", "--suite", "smoke"],
                     ["--test", "smoke_registers", "--test", "smoke_sdr_read"]):
            with self.subTest(argv=argv):
                self.rejects(argv, "may only be given once")
        self.rejects(["--suite", "smoke", "--test", "smoke_registers"], "not allowed with")

    def test_make_targets(self):
        """Make targets keep their own suite when ARGS selects another."""
        # make <target> ARGS="--suite smoke" must not replace the target's own selection.
        fault = min(getattr(run, "FAULTS", [""]))
        selecting = 0
        for target, command in RECIPES.items():
            argv = shlex.split(command.replace("$(FAULT)", fault))
            if argv[0] != "run.py":
                continue
            argv = [arg for arg in argv[1:] if arg != "$(ARGS)"]
            with self.subTest(target=target):
                if {"--suite", "--fault", "--faults"} & set(argv):
                    selecting += 1
                    for extra in (["--suite", "smoke"], ["--suite=smoke"]):
                        self.rejects(argv + extra, "argument --suite")
                else:
                    self.assertEqual(self.parse(argv + ["--suite", "smoke"]).suite, "smoke")
        self.assertGreaterEqual(selecting, 2)


if __name__ == "__main__":
    unittest.main()
