# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Bench locations, and the import path for the test modules and reggen.

The single definition of every path the bench uses. cocotb passes this process's
sys.path to the simulator's interpreter, so the test modules see the same path and can
import this module too.

util/ is appended rather than put on PYTHONPATH: its util/py package would otherwise
shadow the `py` package that pytest, imported by cocotb, needs.
"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[4]
BUILD = REPO / "build/i3c-cocotb"
CORE = ROOT / "i3c_cocotb.core"
REGISTERS = REPO / "hw/ip/i3c/data/i3c.hjson"
UTIL = REPO / "util"

if str(ROOT / "tests") not in sys.path:
    sys.path.insert(0, str(ROOT / "tests"))
if str(UTIL) not in sys.path:
    sys.path.append(str(UTIL))
