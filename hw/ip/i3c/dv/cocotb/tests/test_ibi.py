# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Unknown-address IBI rejection at the nominal request phase."""
import cocotb

from ibi import unknown_ibi


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_ibi_unknown(dut):
    """NACK an IBI from an address in no DAT entry, queue nothing, then transfer normally."""
    await unknown_ibi(dut, phase_ns=0)
