# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""CCC command descriptors for HCI PIO.

Command fields follow TCRI 7.1.2.2 (CP, CMD) and HCI 1.2
Table 134 (Address Assignment).
"""
from hci import regular_command

CMD_ATTR_ADDR_ASSIGN = 0x2


def ccc_command(tid, dev, ccc, *, read, length):
    """CCC as a Regular Transfer Command: CP[15] = 1, CMD[14:7] (TCRI 7.1.2.2)."""
    if ccc not in range(256):
        raise ValueError(ccc)
    dw0, dw1 = regular_command(tid, dev, read=read, length=length)
    return dw0 | 1 << 15 | ccc << 7, dw1


def address_assignment(tid, dev, ccc, count=1):
    """HCI 8.4.1: TOC, WROC, DEV_COUNT[29:26], DEV_INDEX[20:16], CMD[14:7]. DWORD1 reserved."""
    if tid not in range(16) or dev not in range(32) or count not in range(1, 16) \
            or ccc not in range(256):
        raise ValueError((tid, dev, ccc, count))
    return (1 << 31 | 1 << 30 | count << 26 | dev << 16 | ccc << 7 | tid << 3
            | CMD_ATTR_ADDR_ASSIGN), 0
