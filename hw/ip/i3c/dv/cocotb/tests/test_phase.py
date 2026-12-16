# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Unknown-address IBI across request phases (testplan ctrl_ibi).

Request offsets are relative to the current test's IP clock. Pair each
offset with a second request one clock later in the two-clock period.
"""
import cocotb
from cocotb.triggers import Timer
from cocotb.utils import get_sim_time

from environment import PEER_ADDR, setup_controller
from faults import active as fault
from hci import BUS_ENABLE, IBA_INCLUDE, Ledger
from ibi import (unknown_ibi, IBI_STATUS_THLD, NOTIFY_IBI_REJECTED, UNKNOWN_ADDR, IbiRequester,
                 bus_available, check_ibi_frame, ibi_events, ibi_levels)
from monitor import Cond, Expect
from peer import I3CTarget
from scenario import (check_private, idle_levels, no_late_response, peer_received,
                      queue_write, service)

PERIOD_PS = 40_000
PHASES = (30, 10, 35, 15, 0, 20, 5, 25)  # ns modulo 40 ns, starting with the regression pair
REPEATS = 2  # The NACKed requester raises the same IBI again.
GAP_US = 3   # Bus Available (tAVAL, 1 us) before each request, with margin.


async def nothing_queued(env, idle, where):
    levels = await ibi_levels(env)
    assert levels == (0, 0), f"{where}: IBI (status count, buffer level) {levels} != (0, 0)"
    status = await env.tl.read(env.reg.PIO_INTR_STATUS)
    assert not status & IBI_STATUS_THLD, f"{where}: PIO_INTR_STATUS {status:#x} IBI_STATUS_THLD"
    hci_levels = await env.hci.levels()
    assert hci_levels == idle, f"{where}: HCI levels {hci_levels} != idle {idle}"


async def phased_request(env, offset_ns, attempt, origin_ps):
    """START request at offset_ns modulo 40 ns: clocked, header by the requester,
    ninth bit released by the requester and not ACKed by the DUT, then STOP."""
    await Timer(GAP_US, units="us")
    assert not env.monitor.events, f"Bus activity before the IBI: {env.monitor.events}"
    wait = (origin_ps + offset_ns * 1000 - round(get_sim_time("ps"))) % PERIOD_PS
    if wait:
        await Timer(wait, units="ps")
    requester = IbiRequester(env.dut, UNKNOWN_ADDR)
    try:
        acked = await requester.request()  # Bound the entire header, including the ninth bit.
        check_ibi_frame(await ibi_events(env), requester, acked=fault("x_ibi_phase_ack"))
    except AssertionError as error:
        raise AssertionError(f"IBI phase {offset_ns} ns, request {attempt} at "
                             f"{requester.start_time} ns: {error}") from None
    assert not acked, f"IBI phase {offset_ns} ns, request {attempt}: requester sampled an ACK"


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_ibi_unknown_offset(dut):
    """Repeat ctrl_ibi_unknown one IP clock later, with the same checks."""
    await unknown_ibi(dut, phase_ns=20)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_ibi_phase(dut):
    """Unknown-address IBI at eight phases, twice each: clocked, NACKed by the DUT, STOP,
    nothing queued. A START request while disabled is not clocked or serviced later, and
    a private write follows."""
    origin_ps = get_sim_time("ps")
    env = await setup_controller(dut, peer=False)
    idle = await idle_levels(env)
    r, tl = env.reg, env.tl
    assert not await tl.read(r.IBI_NOTIFY_CTRL) & NOTIFY_IBI_REJECTED, "NOTIFY_IBI_REJECTED"
    await tl.write(r.PIO_INTR_STATUS_ENABLE, IBI_STATUS_THLD)
    await bus_available(env)
    for idx in range(env.info["dat_entries"]):
        address = (await env.hci.read_dat(idx))[0] >> 16 & 0x7F
        assert address != UNKNOWN_ADDR, f"DAT[{idx}] holds {UNKNOWN_ADDR:#04x}"

    for offset in PHASES:
        for attempt in range(REPEATS):
            await phased_request(env, offset, attempt, origin_ps)
        await nothing_queued(env, idle, f"After phase {offset} ns")

    # Disabled: the START request is neither clocked nor serviced once re-enabled.
    await tl.write(r.HC_CONTROL, IBA_INCLUDE)  # BUS_ENABLE clear
    await Timer(GAP_US, units="us")
    assert not await tl.read(r.HC_CONTROL) & BUS_ENABLE, "Controller still enabled"
    assert not env.monitor.events, f"Bus activity after disabling: {env.monitor.events}"
    dut.ctrl_sda.value = 0
    await Timer(10, units="us")
    scl = int(dut.bus_scl.value)
    dut.ctrl_sda.value = 1
    await Timer(1, units="us")
    events, env.monitor.events = env.monitor.events, []
    shape = [e.kind if isinstance(e, Cond) else "b" for e in events]
    assert scl and shape == ["S", "P"], (
        f"Disabled Controller answered a START request: SCL {scl}, events {events}")
    await nothing_queued(env, idle, "With BUS_ENABLE clear")
    await env.hci.enable()
    await bus_available(env)  # Stale: no late IBI cycle for the abandoned request.

    env.peer = I3CTarget(sda_i=dut.bus_sda, sda_o=dut.ctrl_sda, scl_i=dut.bus_scl,
                         scl_o=dut.ctrl_scl, address=PEER_ADDR)
    env.peers = [env.peer]
    ledger, payload = Ledger(), bytes.fromhex("c35a0ff01e")
    await queue_write(env, ledger, 3, payload)
    await service(env, ledger, 1)
    await no_late_response(env)
    check_private(await env.monitor.collect(), [Expect(PEER_ADDR, False, data=payload)])
    peer_received(env, payload)
    await nothing_queued(env, idle, "After recovery")  # No stale or duplicate IBI status.
    await env.check_controller_idle(idle)
