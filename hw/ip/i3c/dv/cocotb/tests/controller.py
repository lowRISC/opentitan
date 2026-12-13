# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# recv_addr_ack adapted from cocotbext-i3c.
# Copyright (c) 2024-2025 Antmicro <www.antmicro.com>
"""I3C controller for the target tests."""
from cocotbext_i3c.common import I3C_RSVD_BYTE
from cocotbext_i3c.i3c_controller import I3cController


class Controller(I3cController):
    """The cocotbext-i3c controller, with stricter checks and corrected ACK timing."""

    async def write_addr_header(self, addr, read=False):
        """Send an address header and return its ACK; the 0x7E/W broadcast must be ACKed.

        The model's private transfers only report the ACK of the directed address, so a
        NACK of the broadcast header would otherwise go unnoticed.
        """
        ack = await super().write_addr_header(addr, read)
        if addr == I3C_RSVD_BYTE and not read:
            assert ack, "Enabled target NACKed the 0x7e/W broadcast header"
        return ack

    async def recv_addr_ack(self):
        """Clock the address ACK bit and return True for a NACK."""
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
