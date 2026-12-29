#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Resolve OpenTitan board USB serial numbers from env, boards.json, or .bazelrc."""

import json
import os
from pathlib import Path
import re
import sys
from typing import Optional

RAW_SERIAL_PATTERN = re.compile(r"^[0-9a-zA-Z_-]{8,}$")
RESERVED_ALIAS_PREFIXES = (
    "a1",
    "a2",
    "a3",
    "fpga",
    "cw310",
    "cw340",
    "silicon",
    "default",
)


def _lookup_direct(alias: str, prefix_match: bool = False) -> Optional[str]:
    """Looks up a serial number for `alias` from env, boards.json, or .bazelrc."""
    env_key = f"OPENTITAN_BOARD_{alias.upper()}"
    if os.environ.get(env_key, "").strip():
        return os.environ[env_key].strip()

    script_dir = Path(__file__).resolve().parent
    repo_root = script_dir.parent.parent

    json_paths = [
        Path(".boards.json"),
        script_dir / ".boards.json",
        repo_root / ".boards.json",
        Path.home() / ".config/opentitan/boards.json",
        Path.home() / ".boards.json",
        Path("/etc/opentitan/boards.json"),
    ]
    for path in json_paths:
        if not path.is_file():
            continue
        try:
            data = json.loads(path.read_text())
        except Exception:
            continue
        if alias in data and str(data[alias]).strip():
            return str(data[alias]).strip()
        if prefix_match:
            for k, v in data.items():
                if k.lower().startswith(f"{alias}_") and str(v).strip():
                    return str(v).strip()

    rc_paths = [
        Path("/etc/bazel.bazelrc"),
        Path.home() / ".bazelrc",
        Path(".bazelrc-site"),
        Path(".bazelrc"),
        repo_root / ".bazelrc-site",
        repo_root / ".bazelrc",
    ]
    exact_pattern = re.compile(
        rf"^\s*(?:build|test|run|common):{re.escape(alias)}\s+(.*)$"
    )
    prefix_pattern = re.compile(
        rf"^\s*(?:build|test|run|common):{re.escape(alias)}_[a-zA-Z0-9_-]+\s+(.*)$"
    )
    serial_pattern = re.compile(
        r"(?:--usb-serial=|--test_arg=--usb-serial=|"
        r"--test_env=OPENTITAN_USB_SERIAL=)[\"']?([a-zA-Z0-9_-]+)[\"']?"
    )

    for rc_path in rc_paths:
        if not rc_path.is_file():
            continue
        try:
            lines = rc_path.read_text().splitlines()
        except Exception:
            continue
        for line in lines:
            stripped = line.strip()
            if stripped.startswith("#"):
                continue
            m = exact_pattern.match(stripped)
            if m:
                s = serial_pattern.search(m.group(1))
                if s:
                    return s.group(1)
        if prefix_match:
            for line in lines:
                stripped = line.strip()
                if stripped.startswith("#"):
                    continue
                m = prefix_pattern.match(stripped)
                if m:
                    s = serial_pattern.search(m.group(1))
                    if s:
                        return s.group(1)

    return None


def get_board_serial(
    alias_or_serial: Optional[str] = None, warn: bool = True
) -> Optional[str]:
    """Resolves a board alias (e.g. 'fpga', 'a1', 'a2') to a USB serial."""
    if not alias_or_serial:
        alias_or_serial = os.environ.get(
            "OPENTITAN_BOARD", os.environ.get("OPENTITAN_USB_SERIAL", "a2")
        )

    cleaned = alias_or_serial.strip().lstrip("-")
    alias = cleaned.lower()

    res = _lookup_direct(alias, prefix_match=True)
    if res:
        return res

    fallbacks = {
        "a1": ("a2",),
        "a2": ("a1",),
        "cw340": ("fpga",),
        "fpga": ("cw340",),
        "silicon": ("a2", "a1"),
    }
    for fb in fallbacks.get(alias, ()):
        res = _lookup_direct(fb, prefix_match=True)
        if res:
            if warn and alias in ("a1", "a2"):
                sys.stderr.write(
                    f"Warning: Board alias '{alias}' not configured; "
                    f"falling back to '{fb}' (serial: {res}).\n"
                )
            return res

    if os.environ.get("OPENTITAN_USB_SERIAL", "").strip():
        return os.environ["OPENTITAN_USB_SERIAL"].strip()

    if RAW_SERIAL_PATTERN.match(cleaned) and not alias.startswith(
        RESERVED_ALIAS_PREFIXES
    ):
        return cleaned

    if warn:
        sys.stderr.write(
            f"Warning: No serial number configured for board '{alias}'. "
            "Relying on default USB device discovery.\n"
        )
    return None


def main() -> int:
    target = sys.argv[1] if len(sys.argv) > 1 else None
    if target:
        if target.startswith("--board="):
            target = target.split("=", 1)[1]
        elif target.startswith("--usb-serial="):
            target = target.split("=", 1)[1]
        elif target in ("--board", "-b", "--usb-serial") and len(sys.argv) > 2:
            target = sys.argv[2]
    serial = get_board_serial(target)
    if serial:
        print(serial)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
