# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Directed Controller CCCs through HCI PIO: Direct GETPID and SETDASA.

The peer is the pinned Antmicro I3CTarget, which handles GETPID (0x8D) and
SETDASA (0x87). Its address starts as PEER_ADDR, which SETDASA treats as the
static address. Command fields follow TCRI 7.1.2.2 (CP, CMD) and HCI 1.2 Table 134
(Address Assignment). The BusMonitor checks
framing, ACKs, write parity and read T-bits on every frame.
"""
import cocotb

from ccc import address_assignment, ccc_command
from environment import PEER_ADDR, setup_controller
from hci import (ERR_NACK, RESUME, TRANSFER_ERR, TX_FIFO_RST, TX_WORDS, Ledger,
                 dat_entry, regular_command)
from monitor import Expect, check_frames
from scenario import (PEER, check_private, check_rx, idle_levels, no_late_response,
                      peer_received, queue_read, queue_write, service)

GETPID, SETDASA = 0x8D, 0x87  # I3C Basic 1.2 sections 4.3.7.3.12 and 4.3.7.3.10
OLD = 2          # DAT entry that addresses the peer's former (static) address
NEW_ADDR = 0x35  # Free, non-reserved, odd-parity bit set in DAT: raw field 0xb5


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


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_setdasa(dut):
    """SETDASA Address Assignment moves the peer from its static address to NEW_ADDR."""
    env = await setup_controller(dut, enable=False)
    dat = env.hci.dat + 8 * PEER
    # DAT[PEER]: STATIC_ADDRESS[6:0] = peer static, DYNAMIC_ADDRESS[23:16] = parity | NEW_ADDR.
    entry = (dat_entry(NEW_ADDR)[0] | PEER_ADDR, 0)
    for offset, word in zip((0, 4), entry):
        await env.tl.write(dat + offset, word)
    await env.hci.write_dat(OLD, PEER_ADDR)
    assert await env.hci.read_dat(PEER) == entry, "DAT readback before SETDASA"
    await env.hci.enable()
    idle = await idle_levels(env)

    ledger = Ledger()
    await env.hci.submit(address_assignment(4, PEER, SETDASA))
    ledger.expect(4, length=0)  # HCI 8.4.1.2: DATA_LENGTH = DAT entries left unassigned
    await env.hci.wait_responses(1)
    response = await env.hci.pop_response()
    frames = await env.monitor.collect()
    dut._log.info("SETDASA response %s, peer address %#x, frames %s",
                  response, env.peer.address, [f.summary() for f in frames])
    ledger.check(response)
    ledger.done()
    await no_late_response(env)
    assigned = NEW_ADDR << 1
    check_frames(frames, [
        Expect(0x7E, False, data=bytes([SETDASA]), end="Sr"),
        Expect(PEER_ADDR, False, data=bytes([assigned]), start="Sr"),
    ])
    assert env.peer.address == NEW_ADDR, f"Peer address {env.peer.address:#x} after SETDASA"
    peer_received(env, b"")
    after = await env.hci.read_dat(PEER)
    assert after == entry, f"DAT[{PEER}] {after} != {entry} after SETDASA"
    await idle_levels(env)

    # The new address answers, the old one is retired, and the new one still answers.
    payload, stale = bytes.fromhex("da5a01"), b"\xa7"
    await queue_write(env, ledger, 5, payload)
    await service(env, ledger, 1)
    await env.hci.write_data(stale)
    await env.hci.submit(regular_command(6, OLD, read=False, length=len(stale)))
    ledger.expect(6, ERR_NACK, len(stale))
    await service(env, ledger, 1)
    await no_late_response(env)
    await env.tl.write(env.reg.RESET_CONTROL, TX_FIFO_RST)
    await env.hci.recover_after_error()
    await env.hci.poll(env.reg.DATA_BUFFER_STATUS_LEVEL, 0xFF, TX_WORDS)
    await idle_levels(env)
    await queue_read(env, ledger, 7, len(payload))
    await service(env, ledger, 1)
    await check_rx(env, payload)
    check_private(await env.monitor.collect(), [
        Expect(NEW_ADDR, False, data=payload), Expect(PEER_ADDR, False, ack=False),
        Expect(NEW_ADDR, True, data=payload),
    ])
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_ccc_refusal(dut):
    """Reject a dynamic GETPID header or static SETDASA header, then recover."""
    env = await setup_controller(dut, enable=False)
    r, tl, hci = env.reg, env.tl, env.hci
    # Keep a responding peer on the bus for the broadcast header and recovery.
    addresses = (0x30, 0x31, 0x32, 0x33, 0x34)
    for retry, absent in enumerate(addresses[:4]):
        await hci.write_dat(1 + retry, absent, nack_retry=retry)
        assert await hci.read_dat(1 + retry) == dat_entry(absent, retry)
    assignment = (dat_entry(NEW_ADDR)[0] | addresses[4], 0)
    for offset, word in zip((0, 4), assignment):
        await tl.write(hci.dat + 8 * 5 + offset, word)
    assert await hci.read_dat(5) == assignment
    await hci.enable()
    idle = await idle_levels(env)
    await tl.write(r.PIO_INTR_STATUS_ENABLE, TRANSFER_ERR)
    ledger = Ledger()

    # HCI 6.10.1 applies the DAT retry field to Dynamic Addresses. SETDASA
    # instead stops at the first unassigned static address (HCI 8.4.1.2).
    for tid, retries in enumerate((1, 1, 2, 3, 0), start=1):
        get = tid != 5
        absent = addresses[tid - 1]
        if get:
            await hci.submit(ccc_command(tid, tid, GETPID, read=True, length=6))
        else:
            await hci.submit(address_assignment(tid, tid, SETDASA))
        ledger.expect(tid, ERR_NACK, 0 if get else 1)
        await service(env, ledger, 1)
        await no_late_response(env)
        header = bytes([GETPID if get else SETDASA])
        check_frames(await env.monitor.collect(), [
            Expect(0x7E, False, data=header, end="Sr"),
            *[Expect(absent, get, ack=False, start="Sr", end="Sr")] * retries,
            Expect(absent, get, ack=False, start="Sr"),
        ])
        assert env.peer.address == PEER_ADDR
        assert await hci.levels() == idle
        assert await tl.read(r.PIO_INTR_STATUS) & TRANSFER_ERR
        await tl.write(r.PIO_INTR_STATUS, TRANSFER_ERR)
        assert await hci.recover_after_error()
        assert not await tl.read(r.PIO_INTR_STATUS) & TRANSFER_ERR
        payload = bytes([0xD0 + tid])
        await queue_write(env, ledger, 8 + tid, payload)
        await service(env, ledger, 1)
        check_private(await env.monitor.collect(), [Expect(PEER_ADDR, False, data=payload)])
        peer_received(env, payload)
        await env.check_controller_idle(idle)


async def getpid_retry(dut, retries):
    """Basic 4.3.7.2.3. A single refused header followed by a successful GETPID."""
    env = await setup_controller(dut, enable=False)
    await env.hci.write_dat(PEER, PEER_ADDR, nack_retry=retries)
    assert await env.hci.read_dat(PEER) == dat_entry(PEER_ADDR, retries)
    await env.hci.enable()
    await env.tl.write(env.reg.PIO_INTR_STATUS_ENABLE, TRANSFER_ERR)
    idle = await idle_levels(env)
    pid = bytes([0x6C, 0x5A, 0xEA, 0x33, 0xCA, retries])
    env.peer.pid = list(pid)
    env.peer.refuse_getpid_once = True
    ledger = Ledger()
    await env.hci.submit(ccc_command(1, PEER, GETPID, read=True, length=len(pid)))
    ledger.expect(1, length=len(pid))
    await service(env, ledger, 1)
    await no_late_response(env)
    await check_rx(env, pid)
    frames = await env.monitor.collect()
    dut._log.info("GETPID retry count %d, frames %s", retries, [f.summary() for f in frames])
    check_frames(frames, [
        Expect(0x7E, False, data=bytes([GETPID]), end="Sr"),
        Expect(PEER_ADDR, True, ack=False, start="Sr", end="Sr"),
        Expect(PEER_ADDR, True, data=pid, start="Sr"),
    ])
    assert not await env.tl.read(env.reg.HC_CONTROL) & RESUME
    assert not await env.tl.read(env.reg.PIO_INTR_STATUS) & TRANSFER_ERR
    follow = bytes([0xDA])
    await queue_write(env, ledger, 2, follow)
    await service(env, ledger, 1)
    check_private(await env.monitor.collect(), [Expect(PEER_ADDR, False, data=follow)])
    peer_received(env, follow)
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_getpid_retry_zero(dut):
    """One mandatory retry when the DAT count is zero."""
    await getpid_retry(dut, 0)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_getpid_retry_two(dut):
    """Stop on the first success with another retry available."""
    await getpid_retry(dut, 2)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_setdasa_invalid(dut):
    """Reject malformed single-device SETDASA before any bus activity (HCI 8.4.1.2)."""
    env = await setup_controller(dut, enable=False)
    entry = (dat_entry(NEW_ADDR)[0] | PEER_ADDR, 0)
    for offset, word in zip((0, 4), entry):
        await env.tl.write(env.hci.dat + 8 * PEER + offset, word)
    assert await env.hci.read_dat(PEER) == entry
    await env.hci.enable()
    idle = await idle_levels(env)
    # Clear WROC, clear TOC, then set a reserved bit in DWORD1.
    for tid, (clear, high) in enumerate(((1 << 30, 0), (1 << 31, 0), (0, 1)), start=1):
        low, _ = address_assignment(tid, PEER, SETDASA)
        await env.hci.submit((low & ~clear, high))
        await env.hci.wait_responses(1)
        response = await env.hci.pop_response()
        assert (response.tid, response.status) == (tid, 0xA), response
        await no_late_response(env)
        assert not env.monitor.events, "Bus activity for malformed SETDASA"
        assert env.peer.address == PEER_ADDR
        assert await env.hci.read_dat(PEER) == entry
        await env.check_controller_idle(idle)
    # The DAT names the proposed new address. Assign it before using it.
    ledger = Ledger()
    await env.hci.submit(address_assignment(4, PEER, SETDASA))
    ledger.expect(4, length=0)
    await service(env, ledger, 1)
    await no_late_response(env)
    check_frames(await env.monitor.collect(), [
        Expect(0x7E, False, data=bytes([SETDASA]), end="Sr"),
        Expect(PEER_ADDR, False, data=bytes([NEW_ADDR << 1]), start="Sr"),
    ])
    assert env.peer.address == NEW_ADDR
    payload = bytes([0x57])
    await queue_write(env, ledger, 5, payload)
    await service(env, ledger, 1)
    check_private(await env.monitor.collect(), [Expect(NEW_ADDR, False, data=payload)])
    peer_received(env, payload)
    await env.check_controller_idle(idle)
