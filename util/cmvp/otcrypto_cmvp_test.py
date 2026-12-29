#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""CMVP testplan runner for OpenTitan Cryptolib (otcrypto).

Provides a CLI and interactive runner for OpenTitan CMVP testplan items.
"""

import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

from board_serial import get_board_serial
from otcrypto_cmvp_test_data import TEST_DATA

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
BAZELISK = str(REPO_ROOT / "bazelisk.sh")

DEFAULT_TARGET = "silicon_owner_gb_rom_ext"
GB_SIGNING_FLAGS = [
    "--//signing:token=@provisioning_exts//shared/tokens:cloud_kms_gb",
    "--//signing:appkey=@provisioning_exts//shared/rom_ext/gb/keys:keyset",
]

test_ids = list(TEST_DATA.keys())
current_test_index = -1


def default_interface_for_target(target: str) -> str:
    if "cw340" in target:
        return "hyper340"
    if "silicon" in target:
        return "teacup"
    return "hyper310"


def prepare_provisioning_exts(src_path: str) -> Path:
    """Return a Bzlmod-compatible `ot_provisioning_exts` directory for `src_path`.

    If `src_path` already contains a `MODULE.bazel`, it is returned as-is.
    Otherwise (legacy WORKSPACE provisioning-extensions layout), a
    lightweight symlink shim is created under `/tmp` referencing the repo's
    `sw/device/silicon_creator/manuf/extensions` Bzlmod wrapper files and
    adapting `shared/tokens/BUILD` from `ENV["HOME"]` to `HOME`.
    """
    src = Path(src_path).expanduser().resolve()
    if (src / "MODULE.bazel").is_file():
        return src
    if not src.is_dir():
        raise FileNotFoundError(
            f"Provisioning extensions directory not found: {src}"
        )

    ext_dir = REPO_ROOT / "sw/device/silicon_creator/manuf/extensions"
    shim = Path(tempfile.gettempdir()) / (
        f"ot_provisioning_exts_bzlmod_{os.getuid()}"
    )
    if shim.exists() or shim.is_symlink():
        if shim.is_symlink() or shim.is_file():
            shim.unlink()
        else:
            shutil.rmtree(shim)
    shim.mkdir(parents=True)
    for name in (
        "MODULE.bazel",
        "BUILD.bazel",
        "REPO.bazel",
        "extension.bzl",
        "hook.bzl",
        "extra",
    ):
        (shim / name).symlink_to(ext_dir / name)

    tokens_build = src / "shared/tokens/BUILD"
    needs_home_patch = (
        tokens_build.is_file() and 'ENV["HOME"]' in tokens_build.read_text()
    )
    repo = shim / "repo"
    if not needs_home_patch:
        repo.symlink_to(src)
        return shim

    repo.mkdir()
    for p in src.iterdir():
        if p.name != "shared":
            (repo / p.name).symlink_to(p)
    shared = repo / "shared"
    shared.mkdir()
    for p in (src / "shared").iterdir():
        if p.name != "tokens":
            (shared / p.name).symlink_to(p)
    tokens = shared / "tokens"
    tokens.mkdir()
    for p in (src / "shared/tokens").iterdir():
        if p.name != "BUILD":
            (tokens / p.name).symlink_to(p)
    patched = (
        tokens_build.read_text()
        .replace(
            'load("@nonhermetic//:env.bzl", "ENV")',
            'load("@nonhermetic//:env.bzl", "HOME")',
        )
        .replace('ENV["HOME"]', "HOME")
    )
    (tokens / "BUILD").write_text(patched)
    return shim


def build_test_cmd(
    raw_cmd: str,
    target: str,
    usb_serial: str | None,
    extra_args: list[str],
    stamp: bool,
    provisioning_exts: Path | None = None,
) -> list[str]:
    cmd = [
        BAZELISK,
        "test",
        "--config=crypto_fips_all",
        "--local_test_jobs=1",
        "--test_output=all",
    ]
    if target.startswith("silicon_owner_gb"):
        if provisioning_exts is not None:
            cmd.append(
                f"--override_module=ot_provisioning_exts={provisioning_exts}"
            )
        cmd.extend(GB_SIGNING_FLAGS)
        cmd.extend(["--spawn_strategy=local", "--test_strategy=standalone"])
    if stamp:
        cmd.append("--stamp")
    if usb_serial:
        cmd.append(f"--test_arg=--usb-serial={usb_serial}")
    cmd.extend(extra_args)
    cmd.extend(shlex.split(raw_cmd.format(target=target)))
    return cmd


def run_sub_tests(test_id: str, cfg: dict) -> int:
    """Find tests with id format <test_id>.<sub_id> and run them."""
    rc = 0
    for sub_id in TEST_DATA:
        if sub_id.startswith(f"{test_id}."):
            rc |= run_test(sub_id, cfg)
    return rc


def run_test(test_id: str, cfg: dict) -> int:
    """Run the test with id `test_id`."""
    if test_id not in TEST_DATA:
        print(
            f"Error: Test ID '{test_id}' not found; use --list to list tests."
        )
        return 1

    entry = TEST_DATA[test_id]
    print(f"Run test {test_id}: {entry['desc']}")
    raw_cmd = entry["cmd"]
    if raw_cmd == "SUB_ID":
        return run_sub_tests(test_id, cfg)
    if raw_cmd == "NULL":
        print(f"Missing/manual command for test id: {test_id}")
        return 0

    cmd = build_test_cmd(
        raw_cmd,
        target=cfg["target"],
        usb_serial=cfg["usb_serial"],
        extra_args=cfg["extra_args"],
        stamp=cfg["stamp"],
        provisioning_exts=cfg["provisioning_exts"],
    )
    print(f"<Executing: {shlex.join(cmd)}>")
    if cfg["dry_run"]:
        return 0
    res = subprocess.run(cmd, cwd=REPO_ROOT)
    return res.returncode


def list_tests() -> None:
    print("ID | Test description")
    for test_id, data in TEST_DATA.items():
        first_line = data["desc"].splitlines()[0]
        print(f"{test_id} | {first_line}")


def run_all(cfg: dict) -> int:
    rc = 0
    for test_id, data in TEST_DATA.items():
        if data["cmd"] != "SUB_ID":
            rc |= run_test(test_id, cfg)
    return rc


def run_next(cfg: dict) -> int:
    global current_test_index
    current_test_index += 1
    while current_test_index < len(test_ids):
        tid = test_ids[current_test_index]
        if TEST_DATA[tid]["cmd"] != "SUB_ID":
            return run_test(tid, cfg)
        current_test_index += 1
    print("No more tests to run.")
    current_test_index = -1
    return 0


def _run_opentitantool(exec_args: list[str], cfg: dict) -> int:
    cmd = [
        BAZELISK,
        "run",
        "//sw/host/opentitantool",
        "--",
        "--rcfile=",
        f"--interface={cfg['interface']}",
    ]
    if cfg["usb_serial"]:
        cmd.append(f"--usb-serial={cfg['usb_serial']}")
    cmd.extend(exec_args)
    print(f"<Executing: {shlex.join(cmd)}>")
    if cfg["dry_run"]:
        return 0
    return subprocess.run(cmd, cwd=REPO_ROOT).returncode


def reset_device(cfg: dict) -> int:
    print("Performing device reset...")
    return _run_opentitantool(
        [
            "--exec",
            "transport init",
            "--exec",
            "gpio write RESET false",
            "--exec",
            "gpio write RESET true",
            "no-op",
        ],
        cfg,
    )


def read_device_id(cfg: dict) -> int:
    print("Reading device id...")
    return _run_opentitantool(
        [
            "--exec",
            "transport init",
            "--exec",
            "rescue get-device-id",
            "no-op",
        ],
        cfg,
    )


def main() -> int:
    parser = argparse.ArgumentParser(
        description="OpenTitan Cryptolib CMVP Testplan Runner"
    )
    parser.add_argument("--all", action="store_true", help="Execute every test")
    parser.add_argument("--id", help="Trigger specific test ID (e.g. 12, 39.1)")
    parser.add_argument("--list", action="store_true", help="List all tests")
    parser.add_argument(
        "--reset", action="store_true", help="Perform device reset"
    )
    parser.add_argument(
        "--device-id", action="store_true", help="Read device details"
    )
    parser.add_argument(
        "--interactive", action="store_true", help="Run in interactive mode"
    )
    parser.add_argument(
        "--target",
        default=DEFAULT_TARGET,
        help=(
            "Execution environment suffix (default: %(default)s; "
            "e.g. fpga_cw340_sival_rom_ext)."
        ),
    )
    parser.add_argument(
        "--interface",
        default=None,
        help=(
            "opentitantool --interface (default: teacup for silicon, "
            "hyper340 for cw340, else hyper310)."
        ),
    )
    parser.add_argument(
        "--board",
        "--usb-serial",
        "-b",
        dest="board",
        default=None,
        help="Board alias (a2, silicon, fpga, cw340, ...) or raw USB serial.",
    )
    parser.add_argument(
        "--provisioning-exts",
        default=None,
        help=(
            "Path to ot_provisioning_exts module or legacy skus dir "
            "(default: $PROV_EXTS_DIR when targeting silicon_owner_gb*)."
        ),
    )
    parser.add_argument(
        "--stamp",
        action="store_true",
        help="Pass --stamp to Bazel (embeds real git hash & released=true).",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Print Bazel commands without executing them.",
    )
    parser.add_argument(
        "--extra-bazel-arg",
        action="append",
        default=[],
        help="Additional argument forwarded to bazelisk.sh test (repeatable).",
    )

    args = parser.parse_args()
    default_alias = "cw340" if "cw340" in args.target else None
    usb_serial = (
        get_board_serial(args.board or default_alias, warn=not args.list)
        if not args.list
        else None
    )
    interface = args.interface or default_interface_for_target(args.target)
    provisioning_exts: Path | None = None
    has_override_arg = any(
        a.startswith("--override_module=ot_provisioning_exts=")
        for a in args.extra_bazel_arg
    )
    if (not args.list and
            args.target.startswith("silicon_owner_gb") and
            not has_override_arg):
        prov_src = args.provisioning_exts or os.environ.get("PROV_EXTS_DIR")
        if prov_src:
            provisioning_exts = (
                Path(prov_src)
                if args.dry_run
                else prepare_provisioning_exts(prov_src)
            )
        else:
            sys.stderr.write(
                "Warning: PROV_EXTS_DIR and --provisioning-exts are unset; "
                "pass one (or --extra-bazel-arg=--override_module="
                "ot_provisioning_exts=...) for silicon_owner_gb* targets.\n"
            )

    cfg = {
        "target": args.target,
        "interface": interface,
        "usb_serial": usb_serial,
        "extra_args": args.extra_bazel_arg,
        "stamp": args.stamp,
        "dry_run": args.dry_run,
        "provisioning_exts": provisioning_exts,
    }

    if usb_serial:
        print(f"Targeting board serial: {usb_serial}")
    if not args.list:
        print(f"Execution target: {args.target} (interface: {interface})")

    rc = 0
    if args.list:
        list_tests()
    elif args.all:
        rc = run_all(cfg)
    elif args.id:
        rc = run_test(args.id, cfg)
    elif args.reset:
        rc = reset_device(cfg)
    elif args.device_id:
        rc = read_device_id(cfg)

    if args.interactive:
        while True:
            try:
                cmd = input(
                    "Enter command (all, next, <test_id>, list, reset, "
                    "device-id, help, exit):\n\n-> "
                ).strip()
            except (EOFError, KeyboardInterrupt):
                print("\nGoodbye!")
                break
            cmd_norm = cmd.lower().replace("--", "")
            if cmd_norm == "exit":
                print("Goodbye!")
                break
            elif cmd_norm == "list":
                list_tests()
            elif cmd_norm == "all":
                rc |= run_all(cfg)
            elif cmd_norm == "next":
                rc |= run_next(cfg)
            elif cmd_norm == "reset":
                rc |= reset_device(cfg)
            elif cmd_norm == "device-id":
                rc |= read_device_id(cfg)
            elif cmd_norm == "help":
                parser.print_help()
            elif cmd_norm.startswith("id="):
                rc |= run_test(cmd_norm.split("=", 1)[1], cfg)
            elif cmd_norm in TEST_DATA:
                rc |= run_test(cmd_norm, cfg)
            elif not cmd_norm:
                continue
            else:
                print(f"Unknown command: {cmd}")

    return 1 if rc else 0


if __name__ == "__main__":
    raise SystemExit(main())
