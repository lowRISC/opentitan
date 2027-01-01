# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Directed queue and reset cases: response backpressure, reset during a transfer, HCI queue errors.

Directed examples for ctrl_responses, ctrl_pio_queues and reset_config.
An empty response read checks only that access for stale data.
"""
from itertools import accumulate
import re

import cocotb
from cocotb.triggers import FallingEdge, Timer
from cocotbext_i3c.common import I3cState
from cocotbext_i3c.i3c_target import I3cHeader

from environment import DEVICES, PEER_ADDR, setup_controller
from faults import active as fault
from hci import (CR_QUEUE_SIZE, INTR_HCI, RESP_READY, TX_WORDS, Ledger, Response,
                 immediate_write, pack, regular_command)
from monitor import BusMonitor, Cond, Expect, check_frames, decode
from peer import I3CTarget
from scenario import (PEER, RESET_VALUES, check_private, check_rx, idle_levels,
                      no_late_response, peer_bytes, peer_received, queue_read, queue_write,
                      service)

HCIQ_ERR, TTIQ_ERR = 1 << 31, 1 << 30  # BUFFER_STATUS, rw1c
QUEUE_FULL = 1 << 31                   # COMMAND/RESPONSE_QUEUE_STATE.FULL
SLOTS = CR_QUEUE_SIZE                  # RESPONSE_QUEUE_CONFIG.SIZE_VAL = 16 responses
EXTRA = 3                              # commands posted beyond the response slots


class StoppablePeer(I3CTarget):
    """The pinned peer, with handles on the tasks it starts so a test can stop it.

    The model starts _run and two HDR detectors with cocotb.start_soon and keeps
    no handles. Stopping is safe only inside the adapter's handle_write, which
    starts no sub-tasks (wait_header and handle_read do).
    """

    def __init__(self, *args, **kwargs):
        self.tasks = []
        super().__init__(*args, **kwargs)

    async def _run(self):
        self.tasks.append(cocotb.start_soon(super()._run()))

    async def _detect_hdr_rstart(self):
        self.tasks.append(cocotb.start_soon(super()._detect_hdr_rstart()))

    async def _detect_hdr_exit(self):
        self.tasks.append(cocotb.start_soon(super()._detect_hdr_exit()))

    def stop(self):
        assert self.header == I3cHeader.WRITE and self.state in (
            I3cState.DATA_WR, I3cState.TBIT_WR), (
            f"Peer not inside a private write: {self.header!r} {self.state!r}")
        for task in self.tasks:
            task.kill()
        self.sda = 1
        assert len(self.tasks) == 3 and all(t.done() for t in self.tasks), "Stale peer task"


def attach_peer(env):
    d = env.dut
    env.peer = StoppablePeer(sda_i=d.bus_sda, sda_o=d.ctrl_sda, scl_i=d.bus_scl,
                             scl_o=d.ctrl_scl, address=PEER_ADDR)
    env.peers = [env.peer]
    return env.peer


async def wait_until(env, predicate, what, cycles=5000):
    for _ in range(cycles):
        await FallingEdge(env.dut.clk_i)
        if predicate():
            return
    raise AssertionError(f"Timed out waiting for {what}")


async def wait_command_space(env, attempts=2000):
    for _ in range(attempts):
        if await env.tl.read(env.reg.QUEUE_STATUS_LEVEL) & 0xFF:
            return
    raise AssertionError("Command queue stayed full")


def check_cut_write(events, before, payload):
    """Frames up to the reset. A synthetic STOP closes the cut frame so that the
    checker still verifies every complete byte; only the byte in flight may be
    partial. Returns the number of complete payload bytes on the bus."""
    *done, cut = decode(events + [Cond("P")])[0]
    check_frames(done, [Expect(0x7E, False, end="Sr"),
                        Expect(PEER_ADDR, False, data=before, start="Sr"),
                        Expect(0x7E, False, end="Sr")])
    n = len(cut.data)
    errors = [e for e in cut.errors
              if not re.fullmatch(rf"framing: [1-8] trailing bits in byte {n}", e)]
    assert not errors and (cut.start, cut.address, cut.rnw, cut.ack) == (
        "Sr", PEER_ADDR, False, True), f"Write cut by reset: {cut.summary()} {cut.errors}"
    assert 0 < n < len(payload) and bytes(cut.data) == payload[:n], (
        f"Write cut by reset carried {bytes(cut.data).hex()}, "
        f"not a proper prefix of {payload.hex()}")
    return n


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_response_pressure(dut):
    """Fill all 16 response slots with WROC immediate writes while 3 more are posted,
    hold the queue full, then drain slowly: each response once, in order, TIDs wrap."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    r, tl = env.reg, env.tl
    total = SLOTS + EXTRA
    # Unique first byte per command; lengths 1-4; TIDs wrap from 15 to 0 and repeat.
    plan = [((i + 9) % 16, bytes((0x40 + i, 0xA5 ^ i, 0x3C + i, 0xC3 ^ i))[:1 + i % 4])
            for i in range(total)]
    ledger = Ledger()
    for tid, payload in plan:
        await wait_command_space(env)  # never write to a full command queue
        await env.hci.submit(immediate_write(tid, PEER, payload, wroc=True))
        ledger.expect(tid)

    # Saturation: all slots hold a response and stay full while work is outstanding.
    await env.hci.wait_responses(SLOTS, attempts=4000)
    await Timer(20, units="us")  # several transfer times
    levels = await env.hci.levels()
    state = await tl.read(r.RESPONSE_QUEUE_STATE)
    assert levels[1] == SLOTS and state & QUEUE_FULL, (
        f"Response queue not held full: levels {levels}, RESPONSE_QUEUE_STATE {state:#x}")
    assert not await tl.read(r.BUFFER_STATUS) & HCIQ_ERR, "HCI queue error while posting"
    stream, got = b"".join(p for _, p in plan), peer_bytes(env.peer)
    assert stream.startswith(got), f"Peer bytes {got.hex()} not a prefix of {stream.hex()}"
    complete = sum(end <= len(got) for end in accumulate(len(p) for _, p in plan))
    dut._log.info("Full response queue, levels %s, %d of %d writes received",
                  levels, complete, total)
    assert complete >= SLOTS and len(got) < len(stream), (
        f"{complete} of {total} writes complete ({len(got)} of {len(stream)} bytes) "
        "while the response queue is full")

    # Slow drain. Outstanding writes refill each freed slot: one response per command.
    for popped in range(1, total + 1):
        await Timer(2, units="us")
        ledger.check(await env.hci.pop_response())
        expected = min(SLOTS, total - popped)
        await env.hci.poll(r.QUEUE_STATUS_LEVEL, 0xFF00, expected << 8)
    ledger.done()
    await no_late_response(env)

    expected = [Expect(PEER_ADDR, False, data=p) for _, p in plan]
    if fault("x_resp_order"):
        expected[SLOTS], expected[SLOTS + 1] = expected[SLOTS + 1], expected[SLOTS]
    check_private(await env.monitor.collect(), expected)
    peer_received(env, stream)
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_active_reset(dut):
    """Reset both domains mid private write with a response pending and work queued;
    check reset state, then reconfigure and run distinct traffic."""
    env = await setup_controller(dut, peer=False)
    peer = attach_peer(env)
    await idle_levels(env)
    r, tl = env.reg, env.tl
    await tl.write(r.INTR_ENABLE, INTR_HCI)
    await tl.write(r.PIO_INTR_STATUS_ENABLE, RESP_READY)
    await tl.write(r.PIO_INTR_SIGNAL_ENABLE, RESP_READY)

    first, long = bytes.fromhex("31323334"), bytes(range(0x80, 0x80 + 40))
    await env.hci.write_data(first)
    await env.hci.submit(regular_command(1, PEER, read=False, length=len(first)))
    await env.hci.wait_responses(1)
    await env.wait_hci_irq(1)  # response left pending
    await env.hci.write_data(long)
    await env.hci.submit(regular_command(2, PEER, read=False, length=len(long)))
    await wait_until(env, lambda: len(peer_bytes(peer)) >= len(first) + 2, "the long write")
    free_before = (await env.hci.levels())[0]
    assert free_before in (CR_QUEUE_SIZE, CR_QUEUE_SIZE - 1), free_before
    queued = bytes.fromhex("c1c2c3c4c5")
    await env.hci.write_data(queued)
    await env.hci.submit(regular_command(3, PEER, read=False, length=len(queued)))
    await env.hci.submit(immediate_write(4, PEER, b"\xd1\xd2", wroc=True))
    free, responses, rx, tx_free = await env.hci.levels()
    # Account for the in-flight command separately from the two queued commands.
    assert free == free_before - 2 and (responses, rx) == (1, 0), (
        f"Before reset: command free {free}, responses {responses}, RX {rx}")
    assert tx_free <= TX_WORDS - len(pack(queued)), f"Queued write data missing: {tx_free}"
    assert int(dut.intr_hci.value) == 1, "intr_hci low with a response pending"

    # Proven active: the bus is between START and STOP and the peer is in the payload.
    dut._log.info("Reset during payload with %d pending response and %d newly queued commands",
                  responses, free_before - free)
    assert env.monitor.active, "Bus idle: the long write is not in progress"
    events = list(env.monitor.events)
    env.monitor._task.kill()
    peer.stop()
    await env.reset()  # rst_ni and rst_aon_ni together

    cut = check_cut_write(events, first, long)
    assert peer_bytes(peer) == first + long[:cut], (
        f"Peer received {peer_bytes(peer).hex()} != {(first + long[:cut]).hex()}")
    env.check_idle()  # both lines released, no alert
    assert int(dut.intr_hci.value) == 0 and int(dut.intr_targ.value) == 0, "IRQ across reset"
    expected = dict(RESET_VALUES)
    if fault("x_reset_queue"):
        expected["QUEUE_STATUS_LEVEL"] |= 1 << 8
    for name, value in expected.items():
        actual = await tl.read(getattr(r, name))
        assert actual == value, f"{name} after reset {actual:#x} != {value:#x}"

    peer = attach_peer(env)
    env.monitor = BusMonitor(dut)
    env.monitor.start()
    env.info = await env.hci.discover()
    await env.hci.configure(DEVICES)
    await env.hci.enable()
    idle = await idle_levels(env)
    await Timer(10, units="us")  # nothing queued before the reset may run now
    assert not await env.monitor.collect(), "Stale transfer after reset"
    assert await env.hci.levels() == idle and not peer_bytes(peer), "Stale work after reset"

    reply, written = bytes.fromhex("5c5d5e"), bytes.fromhex("e7e6e5e4e3e2")
    peer._mem.write(list(reply), len(reply))
    ledger = Ledger()
    await queue_read(env, ledger, 5, len(reply))
    await queue_write(env, ledger, 6, written)
    await service(env, ledger, 2)
    await check_rx(env, reply)
    check_private(await env.monitor.collect(), [
        Expect(PEER_ADDR, True, data=reply), Expect(PEER_ADDR, False, data=written),
    ])
    peer_received(env, written)
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_queue_error(dut):
    """A read of the empty response queue sets BUFFER_STATUS.HCIQ_ERR (rw1c) and
    changes no queue; valid traffic is unaffected and returns no stale response."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    r, tl = env.reg, env.tl
    assert await tl.read(r.BUFFER_STATUS) == 0, "BUFFER_STATUS set before any queue access"
    await tl.read(env.hci.resp_port)  # illegal: the response queue is empty
    status = await tl.read(r.BUFFER_STATUS)
    expected = 0 if fault("x_hciq_set") else HCIQ_ERR
    assert status == expected, (
        f"BUFFER_STATUS {status:#x} after empty response read != {expected:#x}")
    assert await env.hci.levels() == idle, "Empty response read changed a queue level"
    for value in (0, TTIQ_ERR):  # writing 0, or 1 to the TTI flag, keeps HCIQ_ERR
        await tl.write(r.BUFFER_STATUS, value)
        status = await tl.read(r.BUFFER_STATUS)
        assert status == HCIQ_ERR, f"BUFFER_STATUS {status:#x} after writing {value:#x}"
    await tl.write(r.BUFFER_STATUS, HCIQ_ERR)
    status = await tl.read(r.BUFFER_STATUS)
    assert status == 0, f"BUFFER_STATUS {status:#x} after W1C of HCIQ_ERR"

    # Valid activity: a write and its loopback read, through legal queue accesses.
    payload, ledger, words = bytes.fromhex("9e8d7c6b5a"), Ledger(), []
    await queue_write(env, ledger, 0xA, payload)
    await queue_read(env, ledger, 0x5, len(payload))
    for _ in range(2):
        await env.hci.wait_responses(1)
        words.append(await tl.read(env.hci.resp_port))
        ledger.check(Response.decode(words[-1]))
    ledger.done()
    await check_rx(env, payload)
    status = await tl.read(r.BUFFER_STATUS)
    assert status == 0, f"BUFFER_STATUS {status:#x} after valid queue accesses"
    check_private(await env.monitor.collect(), [
        Expect(PEER_ADDR, False, data=payload), Expect(PEER_ADDR, True, data=payload),
    ])

    # Drained again: the flag sets once more and no earlier response comes back.
    stale = await tl.read(env.hci.resp_port)
    assert stale not in words, f"Empty response read returned earlier response {stale:#010x}"
    status = await tl.read(r.BUFFER_STATUS)
    assert status == HCIQ_ERR, f"BUFFER_STATUS {status:#x} after second empty response read"
    await tl.write(r.BUFFER_STATUS, HCIQ_ERR)
    await env.check_controller_idle(idle)  # includes HCIQ_ERR clear
