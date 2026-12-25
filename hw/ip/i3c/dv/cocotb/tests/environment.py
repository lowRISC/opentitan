# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Clock, reset and connection of the controller and firmware interfaces."""
import cocotb
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles, FallingEdge
from cocotbext_i3c.common import I3cControllerTimings, I3cState

from controller import Controller
import faults
from hci import Hci
from monitor import BusMonitor, odd_parity_tbit
from registers import registers
from tlul import TileLink
from tti import Target

# Controller tests: the external I3C target model answers at PEER_ADDR. DAT
# entry 1 is unoccupied.
PEER_ADDR = 0x1B
ABSENT_ADDR = 0x2B
DEVICES = (PEER_ADDR, ABSENT_ADDR)


class Environment:
    """The DUT with its clocks, a TL-UL host, the target's software view and an I3C bus.

    The selected I3C peer is created by start(), after reset.
    """

    def __init__(self, dut):
        self.dut = dut
        self.reg = registers()
        self.tl = TileLink(dut)
        self.target = Target(self.tl, self.reg, dut.clk_i)
        self.hci = Hci(self.tl, self.reg)
        self.bus = None
        self.peer = None
        self.peers = []  # all external target models; peer is peers[0]
        self.monitor = None

    async def start(self, peer="controller"):
        """Start the clocks, reset the DUT and attach the selected peer, if any."""
        self.dut.clk_i.value = 0
        self.dut.clk_aon_i.value = 0
        cocotb.start_soon(Clock(self.dut.clk_i, 20, units="ns").start())
        cocotb.start_soon(Clock(self.dut.clk_aon_i, 200, units="ns").start())
        await self.reset()
        if peer == "controller":
            self.bus = Controller(
                sda_i=self.dut.bus_sda, sda_o=self.dut.ctrl_sda,
                scl_i=self.dut.bus_scl, scl_o=self.dut.ctrl_scl,
                speed=12.5e6, timings=I3cControllerTimings(thd=6.0),
            )
        elif peer == "target":
            from peer import I3CTarget
            # SCL stays released by this side; the model never drives SCL.
            self.peer = I3CTarget(
                sda_i=self.dut.bus_sda, sda_o=self.dut.ctrl_sda,
                scl_i=self.dut.bus_scl, scl_o=self.dut.ctrl_scl,
                address=PEER_ADDR,
            )
            self.peers = [self.peer]
        elif peer is not None:
            raise ValueError(peer)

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

    async def wait_hci_irq(self, asserted):
        """Wait up to 50 clk_i cycles for the HCI interrupt pin to reach asserted."""
        for _ in range(50):
            await FallingEdge(self.dut.clk_i)
            if int(self.dut.intr_hci.value) == asserted:
                return
        raise AssertionError(f"Timed out waiting for intr_hci={int(asserted)}")

    def check_idle(self):
        """Check that the bus is released (SCL and SDA high) and no alert is active."""
        assert int(self.dut.bus_scl.value) == 1
        assert int(self.dut.bus_sda.value) == 1
        assert int(self.dut.alert_active.value) == 0

    async def check_controller_idle(self, baseline):
        """No leftover bus traffic, responses, data or peer activity."""
        frames = await self.monitor.collect()
        assert not frames, f"Unexpected bus traffic: {[f.summary() for f in frames]}"
        levels = await self.hci.levels()
        assert levels == baseline, f"HCI levels {levels} != idle {baseline}"
        for i, peer in enumerate(self.peers):
            assert peer.state == I3cState.FREE, f"Peer {i} state {peer.state!r}"
            assert peer._mem.len == 0, f"Peer {i} holds {peer._mem.len} unread bytes"
        assert int(self.dut.intr_targ.value) == 0
        assert int(self.dut.intr_hci.value) == 0
        assert not (await self.tl.read(self.reg.BUFFER_STATUS)) & (1 << 31), "HCI queue error"
        assert not await self.monitor.collect(), "Bus traffic during final checks"
        self.check_idle()


async def setup(dut, targets=1):
    """Start an Environment and enable the given number of virtual targets (0 for none)."""
    env = Environment(dut)
    await env.start()
    if targets:
        await env.target.enable(targets)
    return env


async def setup_controller(dut, peer=True, enable=True):
    """Configure the DUT as Active Controller through the HCI.

    The bus monitor starts after reset, before any Controller configuration.
    """
    env = Environment(dut)
    await env.start(peer="target" if peer else None)

    def inverted_parity(byte):
        return 1 - odd_parity_tbit(byte)

    parity = inverted_parity if faults.active("chk_parity") else odd_parity_tbit
    env.monitor = BusMonitor(dut, parity)
    env.monitor.start()
    env.info = await env.hci.discover()
    await env.hci.configure(DEVICES)
    if enable:
        await env.hci.enable()
    return env
