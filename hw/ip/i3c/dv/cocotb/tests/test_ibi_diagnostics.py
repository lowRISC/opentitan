# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Check accepted IBIs with and without a Mandatory Data Byte."""
import cocotb
from cocotb.triggers import Timer

from environment import PEER_ADDR, setup_controller
from hci import check_pio_ibi_status, dat_entry
from ibi import (IBI_STATUS_THLD, IbiRequester,
                 bus_available, check_ibi_frame, ibi_events, ibi_levels)
from monitor import Bit
from scenario import PEER, idle_levels

DAT_IBI_PAYLOAD, DAT_IBI_REJECT = 1 << 12, 1 << 13


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_ibi_payload(dut):
    """Receive a Mandatory Data Byte from a known target, then drain both queue words."""
    env = await setup_controller(dut, peer=False, enable=False)
    idle = await idle_levels(env)
    r, tl = env.reg, env.tl
    low, _ = dat_entry(PEER_ADDR)
    await tl.write(env.hci.dat + 8 * PEER, low | DAT_IBI_PAYLOAD)
    await env.hci.enable()
    entry = await env.hci.read_dat(PEER)
    assert entry == (low | DAT_IBI_PAYLOAD, 0) and not entry[0] & DAT_IBI_REJECT, (
        f"DAT[{PEER}] {entry}: must accept IBIs with payload")
    await tl.write(r.PIO_INTR_STATUS_ENABLE, IBI_STATUS_THLD)
    assert await ibi_levels(env) == (0, 0), "IBI queue not empty before the IBI"
    assert not await tl.read(r.PIO_INTR_STATUS) & IBI_STATUS_THLD
    await bus_available(env)

    mdb = 0xa3
    requester = IbiRequester(dut, PEER_ADDR, mdb=mdb)
    acked = await requester.request()
    raw = await ibi_events(env)
    dut._log.info("Observed IBI levels %s", await ibi_levels(env))
    assert acked, "Requester sampled a NACK"

    # IBI_STATUS_THLD is 1 (QUEUE_THLD_CTRL in hci.configure).
    await env.hci.poll(r.QUEUE_STATUS_LEVEL, 0x1F << 24, 1 << 24, attempts=500)
    levels = await ibi_levels(env)
    # One status descriptor followed by the mandatory byte.
    assert levels == (1, 1), f"IBI (status count, buffer level) {levels} != (1, 1)"
    assert await tl.read(r.PIO_INTR_STATUS) & IBI_STATUS_THLD, "IBI_STATUS_THLD_STAT clear"
    status = await tl.read(env.hci.cmd_port + 0xC)  # IBI_PORT
    check_pio_ibi_status(status, PEER_ADDR, length=1)
    data = await tl.read(env.hci.cmd_port + 0xC)
    assert data & 0xff == mdb, f"MDB {data:#x} != {mdb:#x}"
    levels = await ibi_levels(env)
    assert levels == (0, 0), f"IBI queue {levels} after reading the status"
    assert not await tl.read(r.PIO_INTR_STATUS) & IBI_STATUS_THLD, "IBI_STATUS_THLD_STAT set"
    await env.check_controller_idle(idle)
    check_ibi_frame(raw, requester, acked=True)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_ibi_no_payload(dut):
    """Known DAT device without an MDB. No data clocks should follow the ACK."""
    env = await setup_controller(dut, peer=False)
    idle = await idle_levels(env)
    assert await env.hci.read_dat(PEER) == dat_entry(PEER_ADDR)
    await bus_available(env)
    await Timer(20, units="ns")  # Offset the request by one IP clock.
    requester = IbiRequester(dut, PEER_ADDR)
    assert await requester.request(), "No ACK to a known requester"
    # Wait for the STOP and diagnose any extra clocks independently of software.
    await Timer(3, units="us")
    samples = sum(isinstance(e, Bit) for e in env.monitor.events)
    assert samples == 9, f"No-payload IBI expected 9 bits, saw {samples} before service"
    check_ibi_frame(await ibi_events(env), requester, acked=True)
    assert await ibi_levels(env) == (1, 0)
    status = await env.tl.read(env.hci.cmd_port + 12)
    check_pio_ibi_status(status, PEER_ADDR, length=0)
    assert await ibi_levels(env) == (0, 0)
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=700, timeout_unit="us")
async def ctrl_ibi_full(dut):
    """HCI PIO admission when no further IBI status descriptor can be stored."""
    env = await setup_controller(dut, peer=False, enable=False)
    r, tl = env.reg, env.tl
    # Use the first eight slots in the default status allocation.
    cfg = (0x1B7 << 12) | 0x1B0
    await tl.write(r.IBI_STAT_CONFIG, cfg)
    assert await tl.read(r.IBI_STAT_CONFIG) == cfg
    await env.hci.enable()

    for i in range(10):
        await bus_available(env)
        full = bool(await tl.read(r.IBI_STAT_STATE) & (1 << 31))
        before = i if i < 9 else 0
        assert full == (i == 8)
        assert await ibi_levels(env) == (before, 0)
        requester = IbiRequester(dut, PEER_ADDR)
        # The status read after draining adds an extra TL access.
        if i == 9:
            await Timer(20, units="ns")
        dut._log.info("IBI request %d, full=%s, status count=%d", i + 1, full, before)
        ack = await requester.request()
        await Timer(3, units="us")
        check_ibi_frame(await ibi_events(env), requester, acked=not full)
        assert ack == (not full), f"Request {i + 1}, full={full}, ACK={ack}"
        count = before + int(not full)
        assert await ibi_levels(env) == (count, 0)
        if i >= 8:
            for _ in range(count):
                status = await tl.read(env.hci.cmd_port + 12)
                check_pio_ibi_status(status, PEER_ADDR, length=0)
            assert await ibi_levels(env) == (0, 0)
