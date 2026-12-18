# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Extra controller transfers. The peer FIFO loops written bytes back on a read."""
from dataclasses import replace

import cocotb

from faults import active as fault
from environment import ABSENT_ADDR, PEER_ADDR, setup_controller
from hci import ERR_NACK, Ledger, TX_FIFO_RST, TX_WORDS, immediate_write, regular_command
from monitor import Expect, check_frames
from scenario import (ABSENT, PEER, check_private, check_rx, idle_levels, no_late_response,
                      peer_received, queue_read, queue_write, service)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_imm_wroc(dut):
    """Immediate (1/4/3 bytes) and regular writes. Only WROC=1 successes respond."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    plan = [(1, b"\xa1", True, False), (2, bytes.fromhex("0102fe80"), True, True),
            (3, bytes.fromhex("c3d4e5"), True, False),
            (4, bytes.fromhex("1122334455"), False, False), (5, b"\x7e\x81", False, True)]
    ledger = Ledger()
    for tid, payload, immediate, wroc in plan:  # (TID, payload, immediate, WROC)
        if immediate:
            await env.hci.submit(immediate_write(tid, PEER, payload, wroc=wroc))
        else:
            await env.hci.write_data(payload)
            await env.hci.submit(regular_command(tid, PEER, read=False,
                                                 length=len(payload), wroc=wroc))
        if wroc or fault("x_wroc"):
            ledger.expect(tid, length=0)
    # The final command requests a response, so suppressed responses cannot hide.
    await service(env, ledger, 2)
    await no_late_response(env)
    expected = [Expect(PEER_ADDR, False, data=p) for _, p, _, _ in plan]
    check_private(await env.monitor.collect(), expected)
    peer_received(env, b"".join(p for _, p, _, _ in plan))
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_short_read(dut):
    """An allowed short read ends at the Target's T-bit, including before the last DWORD."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    ledger = Ledger()
    follow = bytes.fromhex("424344")
    for requested, count in ((8, 5), (5, 3), (9, 4), (12, 1)):
        supplied = bytes.fromhex("5a0f3cc3a5")[:count]
        if fault("x_short_full"):
            supplied += bytes.fromhex("112233")
        env.peer._mem.write(list(supplied), len(supplied))
        await queue_read(env, ledger, 9, requested, got=count)
        await service(env, ledger, 1)
        await check_rx(env, supplied)

        # Residual data or a stale response would corrupt the next read.
        env.peer._mem.write(list(follow), len(follow))
        await queue_read(env, ledger, 10, len(follow))
        await service(env, ledger, 1)
        await check_rx(env, follow)
        check_private(await env.monitor.collect(), [
            Expect(PEER_ADDR, True, data=supplied), Expect(PEER_ADDR, True, data=follow),
        ])
        await env.check_controller_idle(idle)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_word_boundaries(dut):
    """Queued W/R pairs of 3, 4 and 5 bytes: exact TIDs, no padding on bus or RX."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    payloads = (bytes.fromhex("e1e2e3"), bytes.fromhex("f1f2f3f4"), bytes.fromhex("0102030405"))
    tids = iter((0xA, 0x3, 0xF, 0x0, 0x7, 0xC))
    ledger, expected = Ledger(), []
    for payload in payloads:
        await queue_write(env, ledger, next(tids), payload)
        await queue_read(env, ledger, next(tids), len(payload))
        expected += [Expect(PEER_ADDR, False, data=payload), Expect(PEER_ADDR, True, data=payload)]
    await service(env, ledger, 2 * len(payloads))
    for payload in payloads:
        await check_rx(env, payload)
    if fault("x_pad"):
        expected[0] = Expect(PEER_ADDR, False, data=payloads[0] + b"\0")
    check_private(await env.monitor.collect(), expected)
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_repeated_start(dut):
    """Write with TOC=0, then read: one START, Sr between, 7E only after the START."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    payload, ledger = bytes.fromhex("deadbeef"), Ledger()
    await env.hci.write_data(payload)
    await env.hci.submit(regular_command(1, PEER, read=False, length=len(payload), toc=False))
    ledger.expect(1, length=0)
    await queue_read(env, ledger, 2, len(payload))
    await service(env, ledger, 2)
    await check_rx(env, payload)
    expected = [Expect(0x7E, False, end="Sr"),
                Expect(PEER_ADDR, False, data=payload, start="Sr", end="Sr"),
                Expect(PEER_ADDR, True, data=payload, start="Sr")]
    if fault("x_rs_stop"):
        expected[1] = replace(expected[1], end="P")
    check_frames(await env.monitor.collect(), expected)
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_write_nack_retry(dut):
    """Write address NACK: full length remains, no data. TX_FIFO_RST, then retry succeeds."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    r, tl = env.reg, env.tl
    payload, ledger = bytes.fromhex("0badf00d1234"), Ledger()
    env.peer.errors.nack_directed = not fault("x_peer_ack")
    await env.hci.write_data(payload)
    await env.hci.submit(regular_command(1, PEER, read=False, length=len(payload)))
    ledger.expect(1, ERR_NACK, len(payload))
    await service(env, ledger, 1)
    await no_late_response(env)
    env.peer.errors.nack_directed = False
    assert env.peer._mem.len == 0, f"Peer accepted {env.peer._mem.len} bytes after NACK"
    await tl.write(r.RESET_CONTROL, TX_FIFO_RST)
    await env.hci.recover_after_error()
    await env.hci.poll(r.DATA_BUFFER_STATUS_LEVEL, 0xFF, TX_WORDS)
    levels = await env.hci.levels()
    assert levels == idle, f"HCI levels after TX_FIFO_RST {levels} != idle {idle}"
    await queue_write(env, ledger, 2, payload)
    await service(env, ledger, 1)
    check_private(await env.monitor.collect(), [
        Expect(PEER_ADDR, False, ack=False), Expect(PEER_ADDR, False, data=payload),
    ])
    peer_received(env, payload)
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_wroc_error(dut):
    """WROC=0 write that fails still responds. After recovery a WROC=0 success does not."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    rejected, written = bytes.fromhex("e7d6c5b4a3"), bytes.fromhex("19283a4b")
    ledger = Ledger()
    await env.hci.write_data(rejected)
    await env.hci.submit(regular_command(2, ABSENT, read=False, length=len(rejected), wroc=False))
    ledger.expect(2, ERR_NACK, len(rejected))
    await service(env, ledger, 1)
    await no_late_response(env)
    await env.tl.write(env.reg.RESET_CONTROL, TX_FIFO_RST)
    await env.hci.recover_after_error()
    await env.hci.poll(env.reg.DATA_BUFFER_STATUS_LEVEL, 0xFF, TX_WORDS)
    await idle_levels(env)

    # TID 3 succeeds silently; the read of the looped-back bytes is the next response.
    await env.hci.write_data(written)
    await env.hci.submit(regular_command(3, PEER, read=False, length=len(written), wroc=False))
    if fault("rec_wroc_follow"):
        ledger.expect(3)
    await queue_read(env, ledger, 4, len(written))
    await service(env, ledger, len(ledger.pending))
    await check_rx(env, written)
    await no_late_response(env)
    check_private(await env.monitor.collect(), [
        Expect(ABSENT_ADDR, False, ack=False), Expect(PEER_ADDR, False, data=written),
        Expect(PEER_ADDR, True, data=written)])
    await env.check_controller_idle(idle)
