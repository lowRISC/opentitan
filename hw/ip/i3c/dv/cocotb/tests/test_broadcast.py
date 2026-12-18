# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Wire-level checks for the broadcast events command and return to private SDR."""
import cocotb

from ccc import ccc_command
from environment import PEER_ADDR, setup_controller
from faults import active as fault
from hci import Ledger
from monitor import Expect, check_frames
from scenario import PEER, check_private, idle_levels, peer_received, queue_write, service


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_broadcast_disec(dut):
    """Broadcast DISEC with the IBI mask. Only check the controller side of the CCC."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    ledger = Ledger()
    await env.hci.write_data(b"\x01")
    await env.hci.submit(ccc_command(8, PEER, 0x01, read=False, length=1))
    ledger.expect(8)
    await service(env, ledger, 1)
    message = b"\x00\x01" if fault("chk_disec") else b"\x01\x01"
    check_frames(await env.monitor.collect(), [Expect(0x7e, False, data=message)])
    peer_received(env, b"")
    data = bytes.fromhex("d153ec")
    await queue_write(env, ledger, 9, data)
    await service(env, ledger, 1)
    check_private(await env.monitor.collect(), [Expect(PEER_ADDR, False, data=data)])
    peer_received(env, data)
    await env.check_controller_idle(idle)
