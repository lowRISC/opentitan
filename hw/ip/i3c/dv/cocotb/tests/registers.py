# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Look up the I3C register and window offsets from this checkout."""
from functools import cache
from types import SimpleNamespace

from paths import REGISTERS  # also puts util/ on sys.path for reggen
from reggen.ip_block import IpBlock


@cache
def registers():
    """Return the register and window offsets in i3c.hjson, as upper-case attributes."""
    block = IpBlock.from_path(str(REGISTERS), []).reg_blocks[None]
    offsets = {name.upper(): offset for name, offset in block.name_to_offset.items()}
    return SimpleNamespace(**offsets)
