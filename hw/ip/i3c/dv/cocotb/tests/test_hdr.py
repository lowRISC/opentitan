# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""DUT Controller HDR-DDR write, flow control off (testplan ctrl_hdr_ddr, first slice).

The line sampler and decoder below are independent of the DUT and of the pinned
I3CTarget, which only logs HDR-DDR errors; its log is also checked.
Assumptions (I3C Basic v1.2 with Errata 01, HCI v1.2 / TCRI v1.0):
- Regular Transfer Command with MODE=6 (HDR-DDR), CP=1, CMD = HDR Command Code
  (bit 7 = 0 for a write). The Controller sends S 7E/W ACK ENTHDR0 T itself; HDR-DDR
  bits start at the first SCL rise after the T-bit's falling edge, one per SCL edge.
- Each bit is the SDA level just before its SCL edge.
- Command Word = {Code, Address[6:0], Parity Adjust}, with PA chosen so that PA0 = 1.
- Parity: PA1 = ^D[15,13..1], PA0 = ^D[14,12..0] ^ 1. Data byte 0 goes in D[15:8].
- First Data Word preamble 10, later ones 11 (Table 79 and Figure 106). CRC Word =
  01, 1100, CRC5 (x^5+x^2+1, seed 0x1F, over the Command and Data Word payload bits
  in bus order, MSB first), then a high setup bit and parking interval.
- HDR Exit: 4 SDA falls while SCL is low, SCL rises with SDA low, then STOP. Each
  edge >= tDIG_H = 32 ns after the previous one. Setup and hold of HDR bits are not
  checked.
- A successful write responds with DATA_LENGTH 0 (as queue_write does for SDR).
"""
import logging

import cocotb
from cocotb.triggers import Edge, First, ReadOnly, Timer
from cocotb.utils import get_sim_time

from environment import PEER_ADDR, setup_controller
from hci import Ledger, regular_command
from hdr import Rec, check_hdr_write
from monitor import Expect
from scenario import PEER, check_private, idle_levels, peer_received, queue_write, service

MODE_HDR_DDR, HDR_CMD = 6, 0x25
PAYLOAD = bytes.fromhex("a50f3cc3e17e")  # even length: three Data Words


class LineSampler:
    """One record per timestep in which a line or an SDA driver changes."""

    def __init__(self, dut):
        self.sigs = (dut.bus_scl, dut.bus_sda, dut.dut_sda_en_o, dut.dut_sda_o, dut.ctrl_sda)
        self.recs = []
        self.task = cocotb.start_soon(self._run())

    async def _run(self):
        while True:
            await ReadOnly()
            self.recs.append(Rec(get_sim_time("ns"), *(int(s.value) for s in self.sigs)))
            await First(*(Edge(s) for s in self.sigs))

    async def stop_when_idle(self, quiet_ns=2000):
        for _ in range(100):
            await Timer(200, units="ns")
            last = self.recs[-1]
            if last.scl and last.sda and get_sim_time("ns") - last.t >= quiet_ns:
                break
        self.task.kill()
        return self.recs


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_hdr_write(dut):
    """6-byte HDR-DDR write: ENTHDR0, words, parity, CRC, HDR Exit, HCI, then SDR."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    logs = []
    handler = logging.Handler()
    handler.emit = logs.append
    env.peer.log.addHandler(handler)

    try:
        await check_transfer(env, dut, idle, logs)
    finally:
        env.peer.log.removeHandler(handler)


async def check_transfer(env, dut, idle, logs):
    sampler = LineSampler(dut)
    await env.hci.write_data(PAYLOAD)
    dw0, dw1 = regular_command(1, PEER, read=False, length=len(PAYLOAD), mode=MODE_HDR_DDR)
    await env.hci.submit((dw0 | 1 << 15 | HDR_CMD << 7, dw1))
    ledger = Ledger()
    ledger.expect(1, length=0)
    await service(env, ledger, 1)
    errs = check_hdr_write(await sampler.stop_when_idle(), PEER_ADDR, HDR_CMD, PAYLOAD)
    dut._log.info("HDR bus checker findings %s", errs)
    peer_received(env, PAYLOAD)
    assert not env.peer.hdr_mode, "Target model still in HDR mode"
    env.monitor.events.clear()  # the SDR decoder cannot read HDR-DDR; checked above

    follow = bytes.fromhex("5ac301")  # SDR again after HDR Exit
    await queue_write(env, ledger, 2, follow)
    await service(env, ledger, 1)
    check_private(await env.monitor.collect(), [Expect(PEER_ADDR, False, data=follow)])
    peer_received(env, follow)

    text = [r.getMessage() for r in logs]
    bad = [m for r, m in zip(logs, text) if r.levelno >= logging.WARNING]
    assert not bad, f"Target model reported: {bad}"
    decoded = f"command code {HDR_CMD:#x}, target address {PEER_ADDR:#x}"
    assert any(decoded in m for m in text), "Target model did not decode the Command Word"
    assert any("Detected HDR Exit Pattern" in m for m in text), "Target model saw no HDR Exit"
    await env.check_controller_idle(idle)
    assert not errs, f"HDR bus checker errors: {errs}"
