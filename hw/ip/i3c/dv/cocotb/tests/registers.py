# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Look up the I3C register and window offsets from this checkout."""
from functools import cache
from pathlib import Path
from types import SimpleNamespace

from reggen.ip_block import IpBlock


@cache
def registers():
    path = Path(__file__).resolve().parents[3] / "data/i3c.hjson"
    block = IpBlock.from_path(str(path), []).reg_blocks[None]
    offsets = {name.upper(): offset for name, offset in block.name_to_offset.items()}
    return SimpleNamespace(**offsets)
