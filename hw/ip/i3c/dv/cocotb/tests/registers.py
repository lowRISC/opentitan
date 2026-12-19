# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Look up the I3C register and window offsets from this checkout."""
import sys
from functools import cache
from types import SimpleNamespace

from paths import REGISTERS, UTIL

# Append rather than put util/ on PYTHONPATH: util/py would shadow the `py`
# package that pytest (imported by cocotb) needs.
sys.path.append(str(UTIL))
from reggen.ip_block import IpBlock


@cache
def registers():
    block = IpBlock.from_path(str(REGISTERS), []).reg_blocks[None]
    offsets = {name.upper(): offset for name, offset in block.name_to_offset.items()}
    return SimpleNamespace(**offsets)
