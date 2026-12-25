# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Make and run.py invocations: fresh bytecode caches and one selection. make check."""
from contextlib import redirect_stderr
from io import StringIO
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

import run

ROOT = Path(__file__).resolve().parents[1]
MAKEFILE = (ROOT / "Makefile").read_text()
# Targets that run the private interpreter, with the command line after it.
RECIPES = dict(re.findall(r"(?m)^([\w-]+):\n\t\$\(PY\) (.*)$", MAKEFILE))
# Settings of the calling process that must not leak into the commands under test.
ISOLATE = ("PYTHONPYCACHEPREFIX", "PYTHONDONTWRITEBYTECODE", "MAKEFLAGS", "MFLAGS",
           "MAKELEVEL", "ARGS")

# Stands in for the interpreter: compiles PROBE_SOURCE through the bytecode cache, as an
# import does, and reports which HCI version constant the code compares against.
PROBE = """\
import json
import os
import sys
from importlib.machinery import SourceFileLoader
from importlib.util import cache_from_source

source = os.environ["PROBE_SOURCE"]
fresh = not os.path.exists(cache_from_source(source))
stack, found = [SourceFileLoader("probe", source).get_code("probe")], []
while stack:
    for const in stack.pop().co_consts:
        if hasattr(const, "co_consts"):
            stack.append(const)
        elif const in (0x120, 0x121):
            found.append(const)
print(json.dumps({"prefix": os.environ.get("PYTHONPYCACHEPREFIX"), "fresh": fresh,
                  "sys_prefix": sys.pycache_prefix, "found": found}))
sys.exit(int(os.environ.get("PROBE_EXIT", "0")))
"""


class BytecodeTest(unittest.TestCase):
    """A same-size edit that keeps the mtime must still change the code that runs."""

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.source = self.tmp / "src" / "test_smoke.py"
        self.source.parent.mkdir()
        shutil.copy(ROOT / "tests" / "test_smoke.py", self.source)
        self.probe_path = self.tmp / "probe.py"
        self.probe_path.write_text(PROBE)
        self.user = self.tmp / "user-cache"  # a cache the caller chose; never removed
        self.user.mkdir()
        (self.user / "keep").touch()
        self.build = self.tmp / "build"
        self.build.mkdir()

    def probe(self, command, cache=None, **extra):
        env = {k: v for k, v in os.environ.items() if k not in ISOLATE}
        env.update(PROBE_SOURCE=str(self.source), **extra)
        if cache is not None:
            env["PYTHONPYCACHEPREFIX"] = str(cache)
        return subprocess.run(command, env=env, capture_output=True, text=True, timeout=120)

    def direct(self, cache=None):
        result = self.probe([sys.executable, str(self.probe_path)], cache)
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)

    def warm_then_edit(self):
        """Warm the in-tree and a user cache, then edit smoke_registers' version check."""
        for cache in (None, self.user):
            self.assertEqual(self.direct(cache)["found"], [0x120])
        stat = self.source.stat()
        text = self.source.read_text()
        self.assertEqual(text.count("== 0x120"), 1)
        self.source.write_text(text.replace("== 0x120", "== 0x121"))
        os.utime(self.source, ns=(stat.st_atime_ns, stat.st_mtime_ns))
        self.assertEqual(self.source.stat().st_size, stat.st_size)
        # Negative control: a reused cache still runs the old comparison.
        for cache in (None, self.user):
            self.assertEqual(self.direct(cache)["found"], [0x120])

    def make(self, *args, **extra):
        if not shutil.which("make"):
            self.skipTest("GNU Make not found")
        venv = self.tmp / "venv"
        shim = venv / "bin" / "python"
        if not shim.exists():
            shim.parent.mkdir(parents=True)
            shim.write_text(f"#!/bin/sh\nexec {shlex.quote(sys.executable)} "
                            f"{shlex.quote(str(self.probe_path))} \"$@\"\n")
            shim.chmod(0o755)
        command = ["make", "-s", "--no-print-directory", "-C", str(ROOT), *args,
                   f"BUILD={self.build}", f"VENV={venv}"]
        return self.probe(command, self.user, **extra)

    def test_make_targets(self):
        self.assertTrue({"check", "test", "regression"} <= RECIPES.keys(), RECIPES)
        self.assertNotRegex(MAKEFILE, r"(?m)^\t\$\(VENV\)/bin/python",
                            "Python run without a fresh bytecode cache")
        self.warm_then_edit()
        for target in RECIPES:
            with self.subTest(target=target):
                result = self.make(target)
                self.assertEqual(result.returncode, 0, result.stderr)
                record = json.loads(result.stdout.splitlines()[-1])
                self.assertEqual(record["found"], [0x121])
                self.assertTrue(record["fresh"])
                self.assertEqual(Path(record["prefix"]).parent, self.build)
                self.assertEqual(record["sys_prefix"], record["prefix"])
                self.assertEqual(list(self.build.iterdir()), [], "cache left behind")
        self.assertTrue((self.user / "keep").exists())

    def test_make_failure_and_setup(self):
        result = self.make("test", PROBE_EXIT="3")
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(list(self.build.iterdir()), [], "cache left behind after a failure")
        # Setup runs no tests and needs no cache. -n prints its commands without running them.
        result = self.make("-n", "setup")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotIn("pycache", result.stdout)
        self.assertEqual(list(self.build.iterdir()), [])

    def test_direct_run(self):
        self.warm_then_edit()
        saved = sys.pycache_prefix
        with mock.patch.dict(os.environ, {"PYTHONPYCACHEPREFIX": str(self.user)}):
            with run.fresh_bytecode(self.build) as cache:
                self.assertEqual(cache.parent, self.build)
                self.assertEqual(os.environ["PYTHONPYCACHEPREFIX"], str(cache))
                self.assertEqual(sys.pycache_prefix, str(cache))
                # The simulator's interpreter inherits this environment.
                record = self.direct(cache)
                self.assertEqual((record["found"], record["fresh"]), ([0x121], True))
            self.assertFalse(cache.exists())
            self.assertEqual(os.environ["PYTHONPYCACHEPREFIX"], str(self.user))
        self.assertEqual(sys.pycache_prefix, saved)
        self.assertTrue((self.user / "keep").exists())
        with mock.patch.dict(os.environ):
            os.environ.pop("PYTHONPYCACHEPREFIX", None)
            with self.assertRaises(RuntimeError), run.fresh_bytecode(self.build) as cache:
                raise RuntimeError("simulation failed")
            self.assertFalse(cache.exists())
            self.assertNotIn("PYTHONPYCACHEPREFIX", os.environ)
        self.assertEqual(sys.pycache_prefix, saved)


class SelectionTest(unittest.TestCase):
    """A repeated selection must fail instead of the last one silently winning."""

    def parse(self, argv):
        return run.arguments().parse_args(argv)

    def rejects(self, argv, reason):
        stderr = StringIO()
        with redirect_stderr(stderr), self.assertRaises(SystemExit):
            self.parse(argv)
        self.assertIn(reason, stderr.getvalue())

    def test_one_selection(self):
        self.assertIsNone(self.parse([]).suite)  # main() then selects smoke
        for argv in (["--suite", "extended"], ["--suite=extended"],
                     ["--waves", "--suite", "extended"]):
            with self.subTest(argv=argv):
                self.assertEqual(self.parse(argv).suite, "extended")
        self.assertEqual(self.parse(["--test", "smoke_sdr_read"]).test, "smoke_sdr_read")

    def test_repeats(self):
        for argv in (["--suite", "extended", "--suite", "smoke"],
                     ["--suite=smoke", "--suite=smoke"],
                     ["--suite", "extended", "--suite=extended"],
                     ["--su", "extended", "--suite", "smoke"],
                     ["--test", "smoke_registers", "--test", "smoke_sdr_read"]):
            with self.subTest(argv=argv):
                self.rejects(argv, "may only be given once")
        self.rejects(["--suite", "smoke", "--test", "smoke_registers"], "not allowed with")

    def test_make_targets(self):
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
