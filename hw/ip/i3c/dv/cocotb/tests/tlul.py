# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""TL-UL host for the flattened smoke wrapper interface."""
from cocotb.triggers import FallingEdge, RisingEdge, Timer


class TileLink:
    """One outstanding full-word transfer, with bounded waits and response checks."""

    def __init__(self, dut):
        self.dut = dut

    async def transfer(self, address, data=None):
        """Issue one full-word read (data is None) or write and return the response data.

        Waits at most 200 cycles each for the request to be accepted and for the response,
        and checks the response for errors, opcode, source and size.
        """
        d = self.dut
        assert address % 4 == 0
        await FallingEdge(d.clk_i)
        d.a_address.value = address
        d.a_data.value = 0 if data is None else data
        d.a_write.value = data is not None
        d.a_valid.value = 1
        d.d_ready.value = 0
        for _ in range(200):
            # Sample before the rising edge that accepts the request.
            await Timer(1, units="ns")
            accepted = int(d.a_ready.value)
            await RisingEdge(d.clk_i)
            await FallingEdge(d.clk_i)
            if accepted:
                d.a_valid.value = 0
                break
        else:
            raise AssertionError(f"TL request timeout at {address:#x}")
        for _ in range(200):
            await Timer(1, units="ns")
            if int(d.d_valid.value):
                assert not int(d.d_error.value), f"TL error at {address:#x}"
                assert not int(d.d_intg_error.value), f"TL integrity error at {address:#x}"
                assert int(d.d_opcode.value) == (1 if data is None else 0)
                assert int(d.d_source.value) == 0
                assert int(d.d_size.value) == 2
                result = int(d.d_data.value)
                d.d_ready.value = 1
                await RisingEdge(d.clk_i)
                await FallingEdge(d.clk_i)
                d.d_ready.value = 0
                return result
            await FallingEdge(d.clk_i)
        raise AssertionError(f"TL response timeout at {address:#x}")

    async def read(self, address):
        """Read and return the word at address."""
        return await self.transfer(address)

    async def write(self, address, data):
        """Write data to the word at address."""
        await self.transfer(address, data)
