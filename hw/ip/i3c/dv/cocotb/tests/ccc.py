# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""CCC command descriptors for HCI PIO.

Command fields follow TCRI 7.1.2.2 (CP, CMD).
"""
from hci import regular_command


def ccc_command(tid, dev, ccc, *, read, length):
    """CCC as a Regular Transfer Command: CP[15] = 1, CMD[14:7] (TCRI 7.1.2.2)."""
    if ccc not in range(256):
        raise ValueError(ccc)
    dw0, dw1 = regular_command(tid, dev, read=read, length=length)
    return dw0 | 1 << 15 | ccc << 7, dw1
