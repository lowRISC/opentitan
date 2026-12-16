# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Resolve the upstream RTL with FuseSoC, then build/run it with cocotb."""
import argparse
from collections import Counter
from contextlib import contextmanager
import fcntl
import hashlib
from importlib import metadata
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
import xml.etree.ElementTree as ET

import yaml
from cocotb.runner import get_runner
from cocotbext_i3c import common

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[4]
MODEL = Path(common.__file__).resolve().parents[2]
SMOKE_TESTS = (
    "smoke_registers", "smoke_sdr_write", "smoke_sdr_read",
    "smoke_wrong_address", "smoke_reset_recovery",
)

EXTENDED_TESTS = (
    "empty_then_ready", "wrong_read_preserves_data", "repeated_start", "tx_queue_order",
    "virtual_target_writes", "virtual_target_reads", "rx_interrupt", "concurrent_rx",
)
CONTROLLER_TESTS = (
    "ctrl_registers", "ctrl_sdr_write", "ctrl_sdr_read", "ctrl_addr_nack",
    "ctrl_resp_interrupt",
)
SUITES = {
    "smoke": SMOKE_TESTS,
    "extended": EXTENDED_TESTS,
    "controller": CONTROLLER_TESTS,
}
# Select whole modules so cocotb discovery still reports skips and unexpected cases.
GROUPS = {
    "target": ("smoke", "extended"),
    "controller": ("controller",),
    "ctrl_basic": ("controller",),
}
GROUPS["regression"] = GROUPS["target"] + GROUPS["controller"]
ALL_TESTS = tuple(name for names in SUITES.values() for name in names)


def select_tests(suite="smoke", test=None):
    """Return the exact (JUnit class, test name) pairs for this run."""
    if test is not None:
        return [(f"test_{group}", test) for group, names in SUITES.items() if test in names]
    groups = GROUPS.get(suite, (suite,))
    return [(f"test_{group}", name) for group in groups for name in SUITES[group]]


def checkout_info():
    if not (REPO / ".git").exists():
        return {"revision": None, "dirty": None}

    def git(*args):
        return subprocess.check_output(
            ["git", "--no-optional-locks", *args], cwd=REPO, text=True
        ).strip()

    return {"revision": git("rev-parse", "HEAD"), "dirty": bool(git("status", "--porcelain"))}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_results(path, selected):
    tests = list(ET.parse(path).iter("testcase"))
    expected = Counter(selected)
    actual = Counter((t.get("classname", ""), t.get("name", "")) for t in tests)
    failures = sum(t.find("failure") is not None or t.find("error") is not None for t in tests)
    skipped = sum(t.find("skipped") is not None for t in tests)
    if actual != expected:
        print(f"JUnit mismatch: missing {expected - actual}, unexpected {actual - expected}",
              file=sys.stderr)
    passed = bool(expected) and actual == expected and not failures and not skipped
    return {
        "status": "pass" if passed else "fail",
        "tests": len(tests), "failures": failures, "skipped": skipped,
        "skipped_tests": [f"{t.get('classname')}.{t.get('name')}" for t in tests
                          if t.find("skipped") is not None],
        "actual_tests": [f"{m}.{n}" for m, n in actual.elements()],
        "missing": sorted(f"{m}.{n}" for m, n in (expected - actual).elements()),
        "unexpected": sorted(f"{m}.{n}" for m, n in (actual - expected).elements()),
    }


@contextmanager
def fresh_bytecode(build):
    """Use a new bytecode cache here and in the simulator, and remove it afterwards.

    Python reuses bytecode while the source size and mtime match, so an edit that keeps
    both would otherwise run stale test code.
    """
    cache = tempfile.mkdtemp(prefix="pycache.", dir=build)
    saved = os.environ.get("PYTHONPYCACHEPREFIX"), sys.pycache_prefix
    os.environ["PYTHONPYCACHEPREFIX"] = sys.pycache_prefix = cache
    try:
        yield Path(cache)
    finally:
        environ, sys.pycache_prefix = saved
        if environ is None:
            del os.environ["PYTHONPYCACHEPREFIX"]
        else:
            os.environ["PYTHONPYCACHEPREFIX"] = environ
        shutil.rmtree(cache)


class Once(argparse.Action):
    """Reject a repeated selection: make targets put their own --suite before ARGS."""

    def __call__(self, parser, namespace, values, option_string=None):
        if getattr(namespace, self.dest) is not None:
            parser.error(f"argument {'/'.join(self.option_strings)}: may only be given once")
        setattr(namespace, self.dest, values)


def arguments():
    """Selections default to None so that a repeat is detectable."""
    parser = argparse.ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--suite", choices=tuple(SUITES | GROUPS), action=Once,
                           help="default: smoke")
    selection.add_argument("--test", choices=ALL_TESTS, action=Once,
                           help="Run one named test from any suite")
    parser.add_argument("--waves", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    return parser


def main():
    parser = arguments()
    args = parser.parse_args()
    args.suite = args.suite or "smoke"
    if not __debug__:
        parser.error("Enable Python assertions to run the I3C tests")
    if args.jobs < 1:
        parser.error("--jobs must be at least 1")
    build = REPO / "build/i3c-cocotb"
    build.mkdir(exist_ok=True)
    # The simulator and JUnit writer share paths within one working directory.
    with (build / "run.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            parser.error(f"Another simulation is using {build}")
        for name in ("results.xml", "run.json", "simulation.log"):
            (build / name).unlink(missing_ok=True)
        with fresh_bytecode(build):
            runner, base = prepare(args, build)
            manifest = run_case(args, build, runner, base, args.suite, args.test)
    if manifest["status"] != "pass":
        raise SystemExit(1)


def prepare(args, build):
    """Resolve and, if needed, compile the RTL. Returns (runner, manifest fields)."""
    packages = {dist.metadata["Name"].lower(): dist.version for dist in metadata.distributions()}
    os.environ["PATH"] = str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"]
    os.environ.setdefault("CCACHE_DIR", str(build / "ccache"))
    os.environ["MAKEFLAGS"] = f"-j{args.jobs}"
    with (build / "fusesoc.log").open("w") as log:
        subprocess.run([
            "fusesoc", "--cores-root=" + str(REPO),
            "run", "--target=sim",
            "--tool=verilator", "--setup", "--build-root=" + str(build / "fusesoc"),
            "--mapping=lowrisc:prim_generic:all:0.1",
            "--mapping=lowrisc:systems:top_earlgrey:0.1", "lowrisc:dv:i3c_cocotb:0.1",
        ], cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, check=True)
    core = "lowrisc_dv_i3c_cocotb_0.1"
    edam_path = build / "fusesoc" / core / "sim-verilator" / f"{core}.eda.yml"
    edam = yaml.safe_load(edam_path.read_text())
    if edam["toplevel"] != "i3c_smoke":
        raise ValueError(f"Unexpected toplevel in {edam_path}")
    sources, includes, waivers, fingerprints = [], set(), [], {}
    for entry in edam["files"]:
        path = (edam_path.parent / entry["name"]).resolve()
        fingerprints[os.path.relpath(path, REPO)] = sha256(path)
        if entry.get("is_include_file"):
            includes.add(path.parent)
        elif entry.get("file_type") in ("systemVerilogSource", "verilogSource"):
            sources.append(path)
        elif entry.get("file_type") == "vlt":
            waivers.append(str(path))
    runner = get_runner("verilator")
    build_args = ["--timing", "--assert", "-Wno-fatal", "-j", str(args.jobs)] + waivers
    fingerprint = {
        "files": fingerprints, "arguments": build_args, "waves": args.waves,
        "timescale": ["1ns", "1ps"], "python": sys.version,
        "packages": packages,
        "edam_sha256": sha256(edam_path),
        "verilator": subprocess.check_output(["verilator", "--version"], text=True).strip(),
    }
    stamp = build / "compile-fingerprint.json"
    if (not (build / "sim/i3c_smoke").exists() or not stamp.exists()
            or json.loads(stamp.read_text()) != fingerprint):
        stamp.unlink(missing_ok=True)
        runner.build(
            verilog_sources=sources, includes=sorted(includes), hdl_toplevel="i3c_smoke",
            build_dir=build / "sim", waves=args.waves, build_args=build_args,
            timescale=("1ns", "1ps"), log_file=build / "compile.log",
        )
        stamp.write_text(json.dumps(fingerprint, indent=2) + "\n")
    else:
        print("Reusing compiled RTL: source contents and build settings are unchanged.")
    return runner, {
        "opentitan": checkout_info(), "packages": packages,
        "model_revision": MODEL.name,
        "model_files": {str(p.relative_to(MODEL)): sha256(p)
                        for p in sorted((MODEL / "src").rglob("*.py"))},
        "test_files": {str(p.relative_to(ROOT)): sha256(p)
                       for p in sorted((ROOT / "tests").glob("*.py"))},
        "harness_files": {name: sha256(ROOT / name) for name in
                          ("run.py", "Makefile", "requirements.txt", "i3c_cocotb.core")},
        "registers_sha256": sha256(ROOT.parents[1] / "data/i3c.hjson"),
        "verilator": fingerprint["verilator"], "python": sys.version,
        "compile_fingerprint_sha256": sha256(stamp),
    }


def run_case(args, build, runner, base, suite, test):
    """Run one selection and record simulator errors before propagating them."""
    results = build / "results.xml"
    manifest_path = build / "run.json"
    # Never inherit a selection from the parent process.
    os.environ.pop("TESTCASE", None)
    selected = select_tests(suite, test)
    modules = list(dict.fromkeys(module for module, _ in selected))
    manifest = {
        "started_utc": datetime.now(timezone.utc).isoformat(),
        "status": "running", "seed": 1, "waves": args.waves,
        "suite": None if test else suite,
        "expected_tests": [f"{module}.{name}" for module, name in selected],
        **base,
    }
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    try:
        runner.test(
            hdl_toplevel="i3c_smoke", hdl_toplevel_lang="verilog",
            test_module=modules, testcase=test,
            build_dir=build / "sim", test_dir=build, results_xml=results, waves=args.waves,
            seed=1, log_file=build / "simulation.log",
        )
        manifest.update(check_results(results, selected))
    except (Exception, SystemExit) as error:
        manifest.update(status="error", error=str(error))
        manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
        raise
    print(f"{manifest['tests']} tests; {manifest['failures']} failures; "
          f"{manifest['skipped']} skipped. Results: {results}")
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    return manifest


if __name__ == "__main__":
    main()
