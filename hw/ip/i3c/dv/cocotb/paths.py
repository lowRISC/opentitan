# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Bench locations, and the import path for the test modules.

cocotb passes this process's sys.path to the simulator's interpreter, so the test
modules see the same path.
"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[4]
BUILD = REPO / "build/i3c-cocotb"

if str(ROOT / "tests") not in sys.path:
    sys.path.insert(0, str(ROOT / "tests"))
