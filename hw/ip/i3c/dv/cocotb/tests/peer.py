# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""External SDR target adapter for controller tests."""
from cocotb.triggers import Edge, FallingEdge, First, RisingEdge
from cocotbext_i3c.common import I3cState
from cocotbext_i3c.i3c_target import I3CTarget as BaseTarget


class I3CTarget(BaseTarget):
    refuse_getpid_once = False

    async def recv_ccc(self):
        code, state = await super().recv_ccc()
        if self.refuse_getpid_once and code == 0x8D and state == I3cState.CCC_DATA:
            # Consume just the first directed header. The pinned model then
            # handles the retry, including its normal address and PID checks.
            self.refuse_getpid_once = False
            condition = None
            while not condition:
                condition = await self.check_start_or_stop()
            assert condition == I3cState.RS
            assert await self.recv(8) == (self.address << 1 | 1)
            await self.nack()
        return code, state

    async def send_ddr(self, word, bits_num, msb=True, stop_on_mismath=False):
        # The pinned model tries to ACK every HDR write. Without ENDXFER
        # the target must leave the preamble to the controller (Basic 6.2.3.4).
        # Keep the model's parallel receiver, parity and CRC checks active.
        if self.state == I3cState.HDR_DDR_WRITE:
            assert bits_num == 2, "Unexpected target data during an HDR write"
            self.sda = 1
            return
        await super().send_ddr(word, bits_num, msb, stop_on_mismath)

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
