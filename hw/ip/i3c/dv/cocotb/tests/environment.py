# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Clock, reset and connection of the controller and firmware interfaces."""
import cocotb
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles, FallingEdge
from cocotbext_i3c.common import I3cControllerTimings

from controller import Controller
from registers import registers
from tlul import TileLink
from tti import Target


class Environment:
    """The DUT with its clocks, a TL-UL host, the target's software view and an I3C bus.

    The I3C controller (bus) is created by start(), after reset.
    """

    def __init__(self, dut):
        self.dut = dut
        self.reg = registers()
        self.tl = TileLink(dut)
        self.target = Target(self.tl, self.reg, dut.clk_i)
        self.bus = None

    async def start(self):
        """Start the clocks, reset the DUT and attach the I3C controller to the bus."""
        self.dut.clk_i.value = 0
        self.dut.clk_aon_i.value = 0
        cocotb.start_soon(Clock(self.dut.clk_i, 20, units="ns").start())
        cocotb.start_soon(Clock(self.dut.clk_aon_i, 200, units="ns").start())
        await self.reset()
        self.bus = Controller(
            sda_i=self.dut.bus_sda, sda_o=self.dut.ctrl_sda,
            scl_i=self.dut.bus_scl, scl_o=self.dut.ctrl_scl,
            speed=12.5e6, timings=I3cControllerTimings(thd=6.0),
        )

    async def reset(self):
        """Reset both clock domains with the TL-UL and I3C inputs idle."""
        d = self.dut
        d.rst_ni.value = 0
        d.rst_aon_ni.value = 0
        d.a_valid.value = 0
        d.a_write.value = 0
        d.a_address.value = 0
        d.a_data.value = 0
        d.d_ready.value = 0
        d.ctrl_scl.value = 1
        d.ctrl_sda.value = 1
        await ClockCycles(d.clk_aon_i, 5)
        await FallingEdge(d.clk_i)
        d.rst_ni.value = 1
        d.rst_aon_ni.value = 1
        await ClockCycles(d.clk_i, 20)

    async def wait_target_irq(self, asserted):
        """Wait up to 50 clk_i cycles for the target interrupt pin to reach asserted."""
        for _ in range(50):
            await FallingEdge(self.dut.clk_i)
            if int(self.dut.intr_targ.value) == asserted:
                return
        raise AssertionError(f"Timed out waiting for intr_targ={int(asserted)}")

    def check_idle(self):
        """Check that the bus is released (SCL and SDA high) and no alert is active."""
        assert int(self.dut.bus_scl.value) == 1
        assert int(self.dut.bus_sda.value) == 1
        assert int(self.dut.alert_active.value) == 0


async def setup(dut, targets=1):
    """Start an Environment and enable the given number of virtual targets (0 for none)."""
    env = Environment(dut)
    await env.start()
    if targets:
        await env.target.enable(targets)
    return env
