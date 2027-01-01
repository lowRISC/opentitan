# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Two independent external targets on one bus, the DUT as Active Controller.

Peer 0 is a target model at PEER_ADDR (DAT entry 0), peer 1 a second instance at
SECOND_ADDR (DAT entry 1). Each instance drives its own SDA input and the wrapper
resolves all drivers by AND. A non-addressed instance does not ACK and listens
for Sr/P bit by bit (reference I3CTarget, NON_APPLICABLE header). Both ACK the
0x7E broadcast. The BusMonitor records each peer's drive per bit, so a second
ACK or read bit that the resolved bus would hide fails the ownership check.
"""
import cocotb

import faults
from environment import DEVICES, setup_controller
import hci
from hci import ERR_NACK, TX_FIFO_RST, Ledger, regular_command
from monitor import Expect, check_frames
from scenario import check_rx, idle_levels, no_late_response, queue_read, queue_write

BOTH = frozenset((0, 1))


def directed(dev, rnw, data=b"", ack=True):
    """IBA_INCLUDE broadcast (ACKed by both peers), Sr, then one directed transfer."""
    owners = frozenset((dev,)) if ack else frozenset()
    return [Expect(0x7E, False, end="Sr", owners=BOTH),
            Expect(DEVICES[dev], rnw, ack=ack, data=data, start="Sr", owners=owners)]


def delivered(env, dev, expected):
    """Consume and compare what one peer received."""
    mem = env.peers[dev]._mem
    actual = bytes(mem.read(mem.len)) if mem.len else b""
    assert actual == expected, f"Peer {dev} received {actual.hex()} != {expected.hex()}"


def preload(env, dev, data):
    env.peers[dev]._mem.write(list(data), len(data))


async def complete(env, ledger, count, frames):
    """Wait for all responses, check the bus record, then each response in order.

    The bus is checked first because cross-talk leaves both the resolved bus and
    the responses intact. The per-peer ownership check must report it.
    """
    await env.hci.wait_responses(count, attempts=500 * count)
    check_frames(await env.monitor.collect(), frames)
    for _ in range(count):
        ledger.check(await env.hci.pop_response())
    ledger.done()


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_two_targets(dut):
    """Alternating writes and reads on DAT 0 and 1: delivery, order, data, ACK owner."""
    env = await setup_controller(dut, two_targets=True)
    idle = await idle_levels(env)
    if faults.active("mp_peer_crosstalk"):
        # Protocol fault: peer 1 also answers peer 0's address. The two ACKs
        # resolve to one clean ACK; only the per-peer attribution shows it.
        env.peers[1].address = env.peers[0].address
    writes = ({0: bytes.fromhex("a0a1a2"), 1: bytes.fromhex("b0b1b2b3b4")},
              {0: b"\xa5", 1: bytes.fromhex("5b5c5d5e")})
    reads = ({0: bytes.fromhex("c0c1c2c3c4"), 1: b"\xd0"},
             {0: bytes.fromhex("e0e1e2e3"), 1: bytes.fromhex("f0f1f2")})
    tids = iter(range(1, 9))
    # Round 0 addresses peer 0 first, round 1 peer 1 first.
    for rnd, order in enumerate(((0, 1), (1, 0))):
        ledger, frames = Ledger(), []
        for dev in order:
            await queue_write(env, ledger, next(tids), writes[rnd][dev], dev=dev)
            frames += directed(dev, False, writes[rnd][dev])
        await complete(env, ledger, 2, frames)
        for dev in (0, 1):
            delivered(env, dev, writes[rnd][dev])

        # Both peers hold a reply while the other one is read.
        for dev in order:
            preload(env, dev, reads[rnd][dev])
        ledger, frames = Ledger(), []
        for dev in order:
            await queue_read(env, ledger, next(tids), len(reads[rnd][dev]), dev=dev)
            frames += directed(dev, True, reads[rnd][dev])
        await complete(env, ledger, 2, frames)
        for dev in order:
            await check_rx(env, reads[rnd][dev])
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_peer_refusal(dut):
    """Peer 1 NACKs its address while peer 0 keeps answering; then peer 1 recovers."""
    env = await setup_controller(dut, two_targets=True)
    idle = await idle_levels(env)
    if faults.active("mp_chk_owner_swap"):
        # Checker mutation: the monitor attributes each SDA drive to the other peer.
        env.monitor.drives = env.monitor.drives[::-1]
    r, tl = env.reg, env.tl

    # 1. Peer 0 write succeeds, then peer 1 refuses its write (address NACK).
    first, refused = bytes.fromhex("1a2b3c"), b"nope!"
    env.peers[1].errors.nack_directed = True
    ledger = Ledger()
    await queue_write(env, ledger, 1, first, dev=0)
    await env.hci.write_data(refused)
    await env.hci.submit(regular_command(2, 1, read=False, length=len(refused)))
    ledger.expect(2, ERR_NACK, len(refused))
    await complete(env, ledger, 2, directed(0, False, first) + directed(1, False, ack=False))
    await no_late_response(env)
    delivered(env, 0, first)
    delivered(env, 1, b"")
    assert (await env.hci.levels())[2] == 0, "NACK generated RX data"
    # Discard the untransferred payload, then resume.
    await tl.write(r.RESET_CONTROL, TX_FIFO_RST)
    await env.hci.recover_after_error()
    await env.hci.poll(r.DATA_BUFFER_STATUS_LEVEL, 0xFF, hci.TX_WORDS)
    await idle_levels(env)

    # 2. Peer 1 still refuses; peer 0 answers a read and a write unaffected.
    reply, second = bytes.fromhex("9a8b7c6d5e"), bytes.fromhex("0f1e2d3c")
    preload(env, 0, reply)
    ledger = Ledger()
    await queue_read(env, ledger, 3, len(reply), dev=0)
    await queue_write(env, ledger, 4, second, dev=0)
    await complete(env, ledger, 2, directed(0, True, reply) + directed(0, False, second))
    await check_rx(env, reply)
    delivered(env, 0, second)
    delivered(env, 1, b"")

    # 3. Peer 1 accepts again: its write and a loop-back read, around a peer 0 read.
    env.peers[1].errors.nack_directed = False
    accepted, back = bytes.fromhex("c3c4c5c6c7c8"), b"\x77"
    preload(env, 0, back)
    ledger = Ledger()
    await queue_write(env, ledger, 5, accepted, dev=1)
    await queue_read(env, ledger, 6, len(back), dev=0)
    await queue_read(env, ledger, 7, len(accepted), dev=1)
    await complete(env, ledger, 3, directed(1, False, accepted) + directed(0, True, back)
                   + directed(1, True, accepted))
    await check_rx(env, back)
    await check_rx(env, accepted)
    await env.check_controller_idle(idle)
