# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# recv_addr_ack adapted from cocotbext-i3c.
# Copyright (c) 2024-2025 Antmicro <www.antmicro.com>
"""I3C controller for the single-target smoke tests."""
from cocotbext_i3c.common import I3C_RSVD_BYTE
from cocotbext_i3c.i3c_controller import I3cController


class Controller(I3cController):
    async def write_addr_header(self, addr, read=False):
        # Private transfers only return the ACK for the directed address.
        ack = await super().write_addr_header(addr, read)
        if addr == I3C_RSVD_BYTE and not read:
            assert ack, "Enabled target NACKed the 0x7e/W broadcast header"
        return ack

    async def recv_addr_ack(self):
        assert self.bus_active
        self.scl = 0
        # The upstream method releases SDA in the same simulation timestep as
        # lowering SCL. Preserve the configured hold interval for SCL-clocked RTL.
        await self.thd
        self.sda = 1
        await self.tdig_l_minus_thd
        nack = bool(self.sda)
        if not nack:
            self.sda = 0
        self.scl = 1
        await self.tdig_h
        self.hold_data = False
        return nack
