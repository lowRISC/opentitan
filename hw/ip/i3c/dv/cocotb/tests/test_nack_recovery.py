# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Controller error recovery (testplan ctrl_responses; HCI 6.5, 6.13, 7.4.2).

HCI 1.2 Table 146 and TCRI 1.0 Table 11 count bytes received on reads
and bytes remaining on writes, including when the address is refused.
"""
import cocotb
from cocotb.triggers import Timer
from cocotb.utils import get_sim_time

from faults import active as fault
from environment import ABSENT_ADDR, PEER_ADDR, setup_controller
from halt import PinLog
from hci import (BUS_ENABLE, ERR_NACK, INTR_HCI, RESUME, TRANSFER_ERR,
                 Ledger, regular_command)
from monitor import Expect
from scenario import (ABSENT, PEER, check_private, check_rx, idle_levels,
                      no_late_response, peer_received, queue_read, service)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_read_nack_recovery(dut):
    """Absent-address read: NACK, no data anywhere. A fresh read then returns only new bytes."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    await env.hci.submit(regular_command(9, ABSENT, read=True, length=4))
    await env.hci.wait_responses(1)
    nack = await env.hci.pop_response()
    assert nack.tid == 9, f"NACK response TID {nack.tid} != expected 9"
    assert nack.status == ERR_NACK, f"NACK response status {nack.status:#x} != {ERR_NACK:#x}"
    assert nack.length == 0, f"Read address NACK with no received bytes: {nack}"
    await no_late_response(env)
    rx = (await env.hci.levels())[2]
    want_rx = 1 if fault("rec_nack_rx") else 0
    assert rx == want_rx, f"RX DWORDs after read NACK {rx} != expected {want_rx}"
    peer_received(env, b"")
    await env.hci.recover_after_error()
    await idle_levels(env)

    fresh = bytes.fromhex("5ec3a7192d")  # distinct bytes, across a DWORD boundary
    env.peer._mem.write(list(fresh), len(fresh))
    ledger = Ledger()
    await queue_read(env, ledger, 6, len(fresh))
    await service(env, ledger, 1)
    await check_rx(env, fresh)
    await no_late_response(env)
    check_private(await env.monitor.collect(), [
        Expect(ABSENT_ADDR, True, ack=False), Expect(PEER_ADDR, True, data=fresh)])
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_halt_read(dut):
    """A read NACK halts the queued write until RESUME, even after W1C."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    tl, r = env.tl, env.reg
    await tl.write(r.INTR_ENABLE, INTR_HCI)
    await tl.write(r.PIO_INTR_STATUS_ENABLE, TRANSFER_ERR)
    await tl.write(r.PIO_INTR_SIGNAL_ENABLE, TRANSFER_ERR)
    status = await tl.read(r.PIO_INTR_STATUS)
    assert status == 0 and int(dut.intr_hci.value) == 0, f"Error status before work {status:#x}"
    pin = PinLog(dut.intr_hci)

    payload = bytes.fromhex("3ce1a75b")
    await env.hci.write_data(payload)
    await env.hci.submit(regular_command(1, ABSENT, read=True, length=4))
    await env.hci.submit(regular_command(2, PEER, read=False, length=len(payload)))
    assert (await env.hci.levels())[1] == 0, "Read completed before the write was queued"
    await env.hci.wait_responses(1)
    first = await env.hci.pop_response()
    assert (first.tid, first.status, first.length) == (1, ERR_NACK, 0), f"First response {first}"
    await Timer(20, units="us")  # Allow a complete second transfer if the DUT fails to halt.

    status = await tl.read(r.PIO_INTR_STATUS)
    state = await tl.read(r.INTR_STATE)
    control = await tl.read(r.HC_CONTROL)
    levels = await env.hci.levels()
    frames = await env.monitor.collect()
    check_private(frames[:2], [Expect(ABSENT_ADDR, True, ack=False)])
    problems = []
    if not status & TRANSFER_ERR:
        problems.append(f"PIO_INTR_STATUS {status:#x}: TRANSFER_ERR_STAT clear")
    if not state & INTR_HCI:
        problems.append(f"INTR_STATE {state:#x}: hci clear")
    if not pin.rises():
        problems.append(f"intr_hci never asserted, edges {pin.edges}")
    elif not int(dut.intr_hci.value):
        problems.append(f"intr_hci dropped before W1C, edges {pin.edges}")
    if not control & RESUME:
        problems.append(f"HC_CONTROL {control:#x}: RESUME clear (no halt)")
    if levels[2]:
        problems.append(f"{levels[2]} RX DWORDs after read NACK")
    premature = [f"response {await env.hci.pop_response()}" for _ in range(levels[1])]
    if len(frames) > 2:
        premature.append(f"bus frames {[f.summary() for f in frames[2:]]}")
    if env.peer._mem.len:
        premature.append(f"peer holds {env.peer._mem.len} bytes")
    if premature:
        problems.append("work before RESUME: " + ", ".join(premature))
    assert not problems, "Error halt discrepancies: " + "; ".join(problems)

    await tl.write(r.PIO_INTR_STATUS, 0xFFFFFFFF ^ TRANSFER_ERR)
    status = await tl.read(r.PIO_INTR_STATUS)
    assert status & TRANSFER_ERR, f"PIO_INTR_STATUS {status:#x}: cleared by other bits"
    assert int(dut.intr_hci.value) == 1, "intr_hci dropped by writing other bits"
    await tl.write(r.PIO_INTR_STATUS, TRANSFER_ERR)
    status = await tl.read(r.PIO_INTR_STATUS)
    assert not status & TRANSFER_ERR, f"PIO_INTR_STATUS {status:#x}: W1C did not clear"
    await env.wait_hci_irq(0)
    cleared = get_sim_time("ns")
    assert not await tl.read(r.INTR_STATE) & INTR_HCI, "INTR_STATE.hci set after W1C"
    await Timer(5, units="us")
    control = await tl.read(r.HC_CONTROL)
    assert control & RESUME and control & BUS_ENABLE, f"HC_CONTROL {control:#x}: halt left by W1C"
    assert not await env.monitor.collect(), "Bus traffic after W1C before RESUME"
    assert (await env.hci.levels())[1] == 0, "Response after W1C before RESUME"
    peer_received(env, b"")

    assert await env.hci.recover_after_error(), "Halt not reported at RESUME"
    ledger = Ledger()
    ledger.expect(2)
    await service(env, ledger, 1)
    await no_late_response(env)
    check_private(await env.monitor.collect(), [Expect(PEER_ADDR, False, data=payload)])
    peer_received(env, payload)
    assert not pin.rises(after=cleared), f"intr_hci reasserted after W1C, edges {pin.edges}"
    await env.check_controller_idle(idle)
