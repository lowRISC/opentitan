# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""External SDR target adapter for controller tests."""
from cocotb.triggers import Edge, FallingEdge, First, RisingEdge
from cocotbext_i3c.common import I3cState
from cocotbext_i3c.i3c_target import I3CTarget as BaseTarget


class I3CTarget(BaseTarget):
    async def handle_write(self):
        # The pinned model checks for repeated START immediately after parity,
        # while SCL is still low. Watch the next high period so a repeated
        # START is not mistaken for the first bit of another byte.
        while True:
            self.state = I3cState.DATA_WR
            await RisingEdge(self.scl_i)
            msb = int(self.sda)
            await First(Edge(self.sda_i), FallingEdge(self.scl_i))
            if self.scl:
                self.state = I3cState.STOP if self.sda else I3cState.RS
                if self.state == I3cState.RS:
                    await FallingEdge(self.scl_i)  # Finish Sr before receiving the header.
                return self.state
            byte = (msb << 7) | await self.recv(7)
            await self.verify_parity(byte)  # Independent monitor checks the ninth bit.
            self._mem.write([byte])
