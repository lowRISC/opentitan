# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Directed checks of the DUT as Active Controller, driven through HCI PIO.

The external peer is the pinned Antmicro I3CTarget at PEER_ADDR. The passive
BusMonitor decodes every frame; software responses go through a Ledger. The
DUT Target side stays disabled.
"""
import cocotb
from cocotb.triggers import Timer

import faults
from environment import DEVICES, PEER_ADDR, setup_controller
import hci
from hci import (BUS_ENABLE, ERR_NACK, INTR_HCI, MODE_SELECTOR, PIO_ENABLE, PIO_RS,
                 RESP_READY, RESUME, Ledger, regular_command)
from monitor import Expect, target_ends_read
from scenario import (ABSENT, PEER, check_private, check_rx, idle_levels, no_late_response,
                      peer_received, queue_read, queue_write, service)
from watch import Steady

AC_CURRENT_OWN = 1 << 2


def flip_first(payload):
    return bytes([payload[0] ^ 0xFF]) + payload[1:]


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_registers(dut):
    """Discover capabilities, configure buffers and the DAT, then enable the controller."""
    env = await setup_controller(dut, peer=False, enable=False)
    info, r, tl = env.info, env.reg, env.tl
    assert info["version"] == 0x120, f"HCI_VERSION {info['version']:#x}"
    assert info["control"] & MODE_SELECTOR, "HC_CONTROL.MODE_SELECTOR must report PIO"
    assert not info["control"] & BUS_ENABLE, "Controller enabled out of reset"
    assert (info["caps"] >> 20) & 3 == 0, f"CMD_SIZE {info['caps']:#x}: need 2-DWORD commands"
    assert info["ctrl_status"] >> 31, "CTRL_STATUS.PRESENT"
    assert env.hci.dat == r.DAT, f"DAT section {env.hci.dat:#x} != window {r.DAT:#x}"
    assert env.hci.cmd_port == r.HCI_PORTS, f"PIO section {env.hci.cmd_port:#x}"
    assert info["dat_entries"] == 32 and info["dat_entry_size"] == 0, info
    assert info["queue_size"] & 0xFF == hci.CR_QUEUE_SIZE, f"QUEUE_SIZE {info['queue_size']:#x}"

    for name, value in hci.BUFFER_CONFIG.items():
        actual = await tl.read(getattr(r, name))
        assert actual == value, f"{name} {actual:#x} != {value:#x}"
    queue_size = await tl.read(r.QUEUE_SIZE)
    assert queue_size >> 24 == 5, f"QUEUE_SIZE.TX_DATA_BUFFER_SIZE after config {queue_size:#x}"
    for index, address in enumerate(DEVICES):
        entry = await env.hci.read_dat(index)
        assert entry == hci.dat_entry(address), f"DAT[{index}] {entry}"

    await env.hci.enable()
    control = await tl.read(r.HC_CONTROL)
    assert control & BUS_ENABLE and not control & RESUME, f"HC_CONTROL {control:#x}"
    assert await tl.read(r.PIO_CONTROL) == PIO_ENABLE | PIO_RS
    state = await tl.read(r.PRESENT_STATE)
    assert state & AC_CURRENT_OWN, f"PRESENT_STATE {state:#x}: not Active Controller"
    await idle_levels(env)
    await Timer(5, units="us")  # enabling alone must not start bus traffic
    await env.check_controller_idle(await idle_levels(env))

    await env.reset()
    assert not await tl.read(r.HC_CONTROL) & BUS_ENABLE
    reset_size = await tl.read(r.QUEUE_SIZE)
    assert reset_size >> 24 == 6, f"QUEUE_SIZE after reset {reset_size:#x}"
    assert not await env.monitor.collect(), "Bus traffic across reset"
    env.check_idle()


@cocotb.test(timeout_time=500, timeout_unit="us",
             skip=faults.active("skip"))
async def ctrl_sdr_write(dut):
    """Check responses, framing and payloads of two queued private writes."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    if faults.active("peer_nack"):
        env.peer.errors.nack_directed = True
    payloads = (bytes.fromhex("0123456789abcdef55aafe"), b"\x96")
    ledger = Ledger()
    # Both transfers are queued before software services any response.
    for payload in payloads:
        await env.hci.write_data(payload)
    for tid, payload in enumerate(payloads, start=1):
        await env.hci.submit(regular_command(tid, PEER, read=False, length=len(payload)))
        ledger.expect(tid, length=0)
    await service(env, ledger, len(payloads))

    expected = [Expect(PEER_ADDR, False, data=p) for p in payloads]
    if faults.active("chk_payload"):
        expected[0] = Expect(PEER_ADDR, False, data=flip_first(payloads[0]))
    check_private(await env.monitor.collect(), expected)
    peer_received(env, b"".join(payloads))
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_sdr_read(dut):
    """Check read data, response length and RX order against the peer FIFO."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)

    def inverted_tbits(n):
        return [1 - t for t in target_ends_read(n)]

    tbits = inverted_tbits if faults.active("chk_tbit") else target_ends_read
    for tid, payload in enumerate((bytes.fromhex("fedcba9876543210aa5501"), b"\x69"), 3):
        supplied = payload
        if faults.active("peer_corrupt"):
            supplied = flip_first(payload)
        if faults.active("peer_short"):
            supplied = payload[:-1]
        env.peer._mem.write(list(supplied), len(supplied))
        if faults.active("peer_short"):
            dut._log.info("Fault peer_short: peer holds %d of %d bytes for TID %d",
                          env.peer._mem.len, len(payload), tid)
        ledger = Ledger()
        await queue_read(env, ledger, tid, len(payload))
        if faults.active("chk_tid"):
            ledger.pending[0] = hci.Expected(tid + 1, hci.ERR_SUCCESS, len(payload))
        await service(env, ledger, 1)
        await check_rx(env, payload)
        check_private(await env.monitor.collect(), [Expect(PEER_ADDR, True, data=payload)], tbits)
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_addr_nack(dut):
    """Check NACK and TX recovery at an absent address and a refusing peer."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    expected = []
    for tid, dev in enumerate((ABSENT, PEER), start=1):
        env.peer.errors.nack_directed = dev == PEER
        rejected = b"fault"
        await env.hci.write_data(rejected)
        await env.hci.submit(regular_command(tid, dev, read=False, length=len(rejected)))
        ledger = Ledger()
        ledger.expect(tid, ERR_NACK, len(rejected))
        await service(env, ledger, 1)
        await no_late_response(env)
        expected.append(Expect(DEVICES[dev], False, ack=False))
        peer_received(env, b"")
        assert (await env.hci.levels())[2] == 0, "NACK generated RX data"
        # Discard the untransferred payload before issuing another command.
        await env.tl.write(env.reg.RESET_CONTROL, hci.TX_FIFO_RST)
        await env.hci.recover_after_error()
        await idle_levels(env)

    env.peer.errors.nack_directed = False
    kept = b"keep"
    env.peer._mem.write(list(kept), len(kept))
    ledger = Ledger()
    await queue_read(env, ledger, 3, len(kept))
    await service(env, ledger, 1)
    await check_rx(env, kept)
    written = bytes.fromhex("a5a55a5a01020304")
    await queue_write(env, ledger, 4, written)
    await service(env, ledger, 1)
    expected += [Expect(PEER_ADDR, True, data=kept), Expect(PEER_ADDR, False, data=written)]
    if faults.active("chk_frame_count"):
        expected = expected[1:]
    check_private(await env.monitor.collect(), expected)
    peer_received(env, written)
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_resp_interrupt(dut):
    """Check masked RESP_READY status and the interrupt pin before and after service."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    r, tl = env.reg, env.tl
    await tl.write(r.INTR_ENABLE, INTR_HCI)
    await tl.write(r.PIO_INTR_STATUS_ENABLE, RESP_READY)
    await tl.write(r.PIO_INTR_SIGNAL_ENABLE, 0)
    masked = Steady(dut.intr_hci, 0, "intr_hci asserted while signal enable is clear").start()
    assert not await tl.read(r.PIO_INTR_STATUS) & RESP_READY, "RESP_READY before any work"

    reply, written = bytes.fromhex("1122334455"), bytes.fromhex("c0ffee0102030405")
    env.peer._mem.write(list(reply), len(reply))
    ledger = Ledger()
    await queue_read(env, ledger, 6, len(reply))
    await queue_write(env, ledger, 7, written)
    await env.hci.wait_responses(2)
    status = await tl.read(r.PIO_INTR_STATUS)
    assert status & RESP_READY, f"PIO_INTR_STATUS {status:#x}: RESP_READY not set"
    await tl.write(r.PIO_INTR_STATUS, RESP_READY)  # ro: writing 1 must not clear it
    assert await tl.read(r.PIO_INTR_STATUS) & RESP_READY, "RESP_READY cleared by write"
    masked.stop()

    await tl.write(r.PIO_INTR_SIGNAL_ENABLE, RESP_READY)
    await env.wait_hci_irq(1)
    pending = Steady(dut.intr_hci, 1, "intr_hci dropped with a response left").start()
    assert await tl.read(r.INTR_STATE) & INTR_HCI, "INTR_STATE.hci clear while pin asserted"
    ledger.check(await env.hci.pop_response())
    # One response left: still at or above RESP_BUF_THLD = 1.
    assert await tl.read(r.PIO_INTR_STATUS) & RESP_READY, "RESP_READY with one response left"
    pending.stop()
    ledger.check(await env.hci.pop_response())
    ledger.done()
    await env.wait_hci_irq(0)
    assert not await tl.read(r.PIO_INTR_STATUS) & RESP_READY, "RESP_READY after draining"

    await check_rx(env, reply)
    check_private(await env.monitor.collect(), [
        Expect(PEER_ADDR, True, data=reply), Expect(PEER_ADDR, False, data=written),
    ])
    peer_received(env, written)
    await env.check_controller_idle(idle)


if faults.active("missing"):
    # Runner fault: the case disappears from the run, which must then fail.
    del ctrl_resp_interrupt
