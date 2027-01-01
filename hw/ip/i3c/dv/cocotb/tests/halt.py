# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Error halt and interrupt pin observation shared by the Controller tests.

On an error the Controller reports PIO_INTR_STATUS.TRANSFER_ERR_STAT and halts command
processing until software resumes it (HCI 6.8.4, 6.13).
"""
import cocotb
from cocotb.triggers import Edge, ReadOnly
from cocotb.utils import get_sim_time

from hci import BUS_ENABLE, RESUME, TRANSFER_ERR
from scenario import peer_bytes


class PinLog:
    """Every edge of a 1-bit output, from construction on: [(ns, value)]."""

    def __init__(self, signal):
        self.signal = signal
        self.edges = [(get_sim_time("ns"), int(signal.value))]
        cocotb.start_soon(self._run())

    async def _run(self):
        while True:
            await Edge(self.signal)
            await ReadOnly()
            self.edges.append((get_sim_time("ns"), int(self.signal.value)))

    def rises(self, after=0):
        return [t for t, v in self.edges[1:] if v and t >= after]


async def halt_problems(env, responses, frames):
    """Discrepancies from a Controller halted with `responses` responses queued."""
    status = await env.tl.read(env.reg.PIO_INTR_STATUS)
    control = await env.tl.read(env.reg.HC_CONTROL)
    levels = await env.hci.levels()
    problems = []
    if not status & TRANSFER_ERR:
        problems.append(f"PIO_INTR_STATUS {status:#x}: TRANSFER_ERR_STAT clear")
    if not (control & RESUME and control & BUS_ENABLE):
        problems.append(f"HC_CONTROL {control:#x}: not halted with BUS_ENABLE set")
    if levels[1] != responses:
        problems.append(f"{levels[1]} responses queued != {responses}")
    if levels[2]:
        problems.append(f"{levels[2]} RX DWORDs")
    if frames[2:]:
        problems.append(f"bus frames before RESUME {[f.summary() for f in frames[2:]]}")
    if env.peer._mem.len:
        problems.append(f"peer received {peer_bytes(env.peer).hex()} before RESUME")
    return problems
