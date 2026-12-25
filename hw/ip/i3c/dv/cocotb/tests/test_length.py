# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Response DATA_LENGTH for read address NACKs (HCI 1.2 Table 146, TCRI 1.0 Table 11)."""

import cocotb

from environment import ABSENT_ADDR, PEER_ADDR, setup_controller
from faults import active as fault
from halt import halt_problems
from hci import ERR_NACK, RESUME, TRANSFER_ERR, Ledger
from monitor import Expect
from scenario import (ABSENT, check_private, check_rx, idle_levels, no_late_response,
                      queue_read, service)

# Successful reads from PEER, none a DWORD multiple; one precedes each refusal and follows each
# RESUME, so a stale received-byte count or leftover RX data would surface.
CLEAN_READS = tuple(bytes.fromhex(h) for h in (
    "3c5aa5c396", "e1d2c3", "4b5a69788796", "0f1e2d3c4b5a69"))


async def clean_read(env, ledger, tid, payload):
    """Read from PEER: data, DATA_LENGTH, waveform; no error status and no halt."""
    env.peer._mem.write(list(payload), len(payload))
    await queue_read(env, ledger, tid, len(payload))
    await service(env, ledger, 1)
    await check_rx(env, payload)
    check_private(await env.monitor.collect(), [Expect(PEER_ADDR, True, data=payload)])
    status = await env.tl.read(env.reg.PIO_INTR_STATUS)
    control = await env.tl.read(env.reg.HC_CONTROL)
    assert not (status & TRANSFER_ERR or control & RESUME), (
        f"Read TID {tid}: PIO_INTR_STATUS {status:#x}, HC_CONTROL {control:#x}")


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_read_nack_length(dut):
    """Reads of 1, 4 and 9 bytes refused at ABSENT report DATA_LENGTH 0 (bytes received),
    ERR_NACK with their TID, TRANSFER_ERR and a halt, with no RX data or extra response."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    tl, r, hci = env.tl, env.reg, env.hci
    await tl.write(r.PIO_INTR_STATUS_ENABLE, TRANSFER_ERR)
    ledger = Ledger()
    await clean_read(env, ledger, 1, CLEAN_READS[0])
    for tid, length, after in zip((2, 4, 6), (1, 4, 9), CLEAN_READS[1:], strict=True):
        # Mutation rec_nack_len: expect the requested count instead of the bytes received.
        await queue_read(env, ledger, tid, length, dev=ABSENT, status=ERR_NACK,
                         got=length if fault("rec_nack_len") else 0)
        await service(env, ledger, 1)
        await no_late_response(env)
        frames = await env.monitor.collect()
        check_private(frames[:2], [Expect(ABSENT_ADDR, True, ack=False)])
        problems = await halt_problems(env, 0, frames)
        assert not problems, f"Read TID {tid} NACK: " + "; ".join(problems)

        await tl.write(r.PIO_INTR_STATUS, TRANSFER_ERR)
        status = await tl.read(r.PIO_INTR_STATUS)
        assert not status & TRANSFER_ERR, f"PIO_INTR_STATUS {status:#x}: W1C did not clear"
        assert await hci.recover_after_error(), f"Halt not reported at RESUME after TID {tid}"
        await idle_levels(env)
        await clean_read(env, ledger, tid + 1, after)

    await no_late_response(env)
    await env.check_controller_idle(idle)
