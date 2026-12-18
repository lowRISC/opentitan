# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Baseline HCI PIO scenario helpers shared by the Controller tests.

Queueing, servicing and checking of private SDR transfers to the external peer,
idle and reset expectations, and the bounded quiet interval after service.
Baseline regression and diagnostics may both use this module. It must not
depend on test modules or on diagnostic-only helpers.
"""
from dataclasses import replace

from cocotb.triggers import Timer

import hci
from hci import RESP_READY, regular_command
from monitor import Expect, check_frames, target_ends_read

PEER, ABSENT = 0, 1  # DAT indices
# registers.md reset defaults. PIO_INTR_STATUS_ENABLE resets to 0, so no status is live.
RESET_VALUES = {
    "HC_CONTROL": 0x40, "PIO_CONTROL": 0x1, "INTR_STATE": 0, "INTR_ENABLE": 0,
    "PIO_INTR_STATUS": 0, "PIO_INTR_STATUS_ENABLE": 0, "PIO_INTR_SIGNAL_ENABLE": 0,
    "BUFFER_STATUS": 0, "QUEUE_SIZE": 0x06061410, "QUEUE_STATUS_LEVEL": 0x10,
    "DATA_BUFFER_STATUS_LEVEL": 0x80, "COMMAND_QUEUE_STATE": 0x01000100,
    "RESPONSE_QUEUE_STATE": 0x01200120,
}


def check_private(frames, expected, read_tbits=target_ends_read):
    """IBA_INCLUDE adds an ACKed broadcast header before the directed address."""
    sequence = []
    for transfer in expected:
        sequence.append(Expect(0x7E, False, end="Sr"))
        sequence.append(replace(transfer, start="Sr"))
    check_frames(frames, sequence, read_tbits)


async def idle_levels(env):
    # Free command slots, no responses, no RX data, the whole configured TX buffer.
    levels = await env.hci.levels()
    assert levels == (hci.CR_QUEUE_SIZE, 0, 0, hci.TX_WORDS), f"Idle HCI levels {levels}"
    return levels


async def queue_write(env, ledger, tid, payload, dev=PEER):
    await env.hci.write_data(payload)
    await env.hci.submit(regular_command(tid, dev, read=False, length=len(payload)))
    # A successful write reports no remaining data.
    ledger.expect(tid, length=0)


async def queue_read(env, ledger, tid, length, dev=PEER, status=hci.ERR_SUCCESS, got=None):
    await env.hci.submit(regular_command(tid, dev, read=True, length=length))
    ledger.expect(tid, status, length if got is None else got)


async def service(env, ledger, count):
    # Check each response as it arrives so an early error is reported as itself,
    # not as a timeout waiting for later responses.
    for _ in range(count):
        await env.hci.wait_responses(1)
        ledger.check(await env.hci.pop_response())
    ledger.done()


async def check_rx(env, expected):
    actual = await env.hci.read_data(len(expected))
    assert actual == expected, f"Read data {actual.hex()} != expected {expected.hex()}"


def peer_received(env, expected):
    mem = env.peer._mem
    actual = bytes(mem.read(mem.len)) if mem.len else b""
    assert actual == expected, f"Peer received {actual.hex()} != {expected.hex()}"


def peer_bytes(peer):
    """Bytes the peer holds, without consuming them."""
    mem = peer._mem
    return bytes(mem._mem[mem.read_ptr:mem.write_ptr])


async def no_late_response(env):
    """Observe a bounded quiet interval after service with DAT retries disabled.

    Neither the response level nor PIO_INTR_STATUS.RESP_READY_STAT may report a
    response. The status only reads set while enabled, so RESP_READY is enabled
    for the interval and the caller's PIO_INTR_STATUS_ENABLE is restored after.
    """
    tl, r = env.tl, env.reg
    enabled = await tl.read(r.PIO_INTR_STATUS_ENABLE)
    if not enabled & RESP_READY:
        await tl.write(r.PIO_INTR_STATUS_ENABLE, enabled | RESP_READY)
    try:
        assert await tl.read(r.PIO_INTR_STATUS_ENABLE) & RESP_READY, "RESP_READY enable failed"
        await Timer(10, units="us")
        levels = await env.hci.levels()
        status = await tl.read(r.PIO_INTR_STATUS)
    finally:
        if not enabled & RESP_READY:
            await tl.write(r.PIO_INTR_STATUS_ENABLE, enabled)
    assert levels[1] == 0, f"{levels[1]} late or duplicate responses"
    assert not status & RESP_READY, (
        f"PIO_INTR_STATUS {status:#x}: RESP_READY_STAT set with no response queued")
