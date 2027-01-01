# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Directed Controller CCCs through HCI PIO: Direct GETPID.

The peer is the pinned Antmicro I3CTarget. The BusMonitor checks
framing, ACKs, write parity and read T-bits on every frame.
"""
import cocotb

from ccc import ccc_command
from environment import PEER_ADDR, setup_controller
from hci import Ledger
from monitor import Expect, check_frames
from scenario import (PEER, check_private, check_rx, idle_levels, no_late_response,
                      peer_received, queue_read, queue_write, service)

GETPID = 0x8D


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_getpid(dut):
    """GETPID: 7E/W 0x8D, Sr, dynamic address/R, six PID bytes ending T=0, then private SDR."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    pid = bytes.fromhex("5a00ffc381e7")  # Bus order, PID[47:40] first. Not a DWORD multiple.
    env.peer.pid = list(pid)
    ledger = Ledger()
    await env.hci.submit(ccc_command(1, PEER, GETPID, read=True, length=len(pid)))
    ledger.expect(1, length=len(pid))
    await service(env, ledger, 1)
    await no_late_response(env)
    await check_rx(env, pid)
    check_frames(await env.monitor.collect(), [
        Expect(0x7E, False, data=bytes([GETPID]), end="Sr"),
        Expect(PEER_ADDR, True, data=pid, start="Sr"),
    ])
    peer_received(env, b"")  # CCC traffic never reaches the private FIFO
    assert env.peer.address == PEER_ADDR, f"GETPID changed peer address {env.peer.address:#x}"

    # Distinct private traffic afterwards: the peer has left the CCC and loops data back.
    follow = bytes.fromhex("c0de17")
    await queue_write(env, ledger, 2, follow)
    await queue_read(env, ledger, 3, len(follow))
    await service(env, ledger, 2)
    await check_rx(env, follow)
    check_private(await env.monitor.collect(), [
        Expect(PEER_ADDR, False, data=follow), Expect(PEER_ADDR, True, data=follow),
    ])
    await env.check_controller_idle(idle)
