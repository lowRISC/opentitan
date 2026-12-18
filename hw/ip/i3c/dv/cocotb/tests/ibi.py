# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""IBI requester, raw-event IBI frame checker and IBI queue observation.

The pinned I3CTarget.send_ibi() is not used. It sends its address with
send_byte(), which drives the ninth bit itself: without an MDB the Target pulls
SDA low and ACKs its own IBI. It also ignores arbitration. IbiRequester raises
START on a Bus Available condition, drives its address open-drain and leaves
the ninth bit to the Controller. BusMonitor assigns every header bit to the
Controller, so the IBI frame is decoded here from the raw monitor events.
"""
from cocotb.result import SimTimeoutError
from cocotb.triggers import FallingEdge, RisingEdge, Timer, with_timeout
from cocotb.utils import get_sim_time

from environment import PEER_ADDR, setup_controller
from faults import active as fault
from hci import Ledger
from monitor import Bit, Cond, Expect
from peer import I3CTarget
from scenario import check_private, idle_levels, peer_received, queue_write, service

UNKNOWN_ADDR = 0x3A  # In no DAT entry and not reserved (I3C Basic Table 10).
HOLD_NS = 6  # Requester SDA hold after SCL falls, as in controller.py.
IBI_STATUS_THLD = 1 << 2  # PIO_INTR_STATUS and PIO_INTR_STATUS_ENABLE
NOTIFY_IBI_REJECTED = 1 << 3  # IBI_NOTIFY_CTRL


async def ibi_levels(env):
    """(IBI_STATUS_CNT, IBI_BUFFER_LVL) from QUEUE_STATUS_LEVEL."""
    level = await env.tl.read(env.reg.QUEUE_STATUS_LEVEL)
    return level >> 24 & 0x1F, level >> 16 & 0xFF


class IbiRequester:
    """Single IBI with optional MDB from an external SDR Target on ctrl_sda."""

    def __init__(self, dut, address, self_ack=False, mdb=None):
        self.mdb = mdb
        self.dut, self.address, self.self_ack = dut, address, self_ack
        self.start_time = None
        self.lost = False

    async def request(self, timeout_us=50):
        """Return True if the ninth bit was low."""
        try:
            return await with_timeout(self._request(), timeout_us, "us")
        except SimTimeoutError:
            raise AssertionError(f"IBI from {self.address:#04x} not clocked within "
                                 f"{timeout_us} us") from None
        finally:
            self.dut.ctrl_sda.value = 1

    async def _drive(self, level):
        await Timer(HOLD_NS, units="ns")
        self.dut.ctrl_sda.value = level

    async def _request(self):
        sda, scl = self.dut.bus_sda, self.dut.bus_scl
        assert int(scl.value) and int(sda.value), "IBI request without Bus Available"
        self.dut.ctrl_sda.value = 0  # START request
        self.start_time = get_sim_time("ns")
        await FallingEdge(scl)  # The Controller completes the START.
        header = self.address << 1 | 1
        for i in range(8):
            bit = header >> (7 - i) & 1
            await self._drive(1 if bit or self.lost else 0)
            await RisingEdge(scl)
            # Open-drain arbitration: a released bit read back low loses.
            self.lost |= bool(bit) and not int(sda.value)
            await FallingEdge(scl)
        # Ninth bit belongs to the Controller. Fault x_ibi_self_ack imitates send_ibi().
        await self._drive(0 if self.self_ack and not self.lost else 1)
        await RisingEdge(scl)
        acked = not self.lost and not int(sda.value)
        await FallingEdge(scl)
        if acked and self.mdb is not None:
            for bit in range(7, -1, -1):
                await self._drive(self.mdb >> bit & 1)
                await RisingEdge(scl)
                await FallingEdge(scl)
            await self._drive(0)  # terminal T bit
            await RisingEdge(scl)
            await FallingEdge(scl)
        await self._drive(1)
        return acked


async def ibi_events(env, timeout_ns=10_000):
    """Raw monitor events up to the STOP that ends the IBI."""
    for _ in range(timeout_ns // 100):
        if not env.monitor.active:
            break
        await Timer(100, units="ns")
    assert not env.monitor.active, f"No STOP within {timeout_ns} ns of the IBI"
    events, env.monitor.events = env.monitor.events, []
    return events


def check_ibi_frame(events, requester, acked):
    """START by the requester, its header, Controller-owned ninth bit, then STOP."""
    errors = [f"sampling: {e.note} at {e.time} ns" for e in events
              if isinstance(e, Cond) and e.kind == "X"]
    seq = [e for e in events if not (isinstance(e, Cond) and e.kind == "X")]
    shape = " ".join("b" if isinstance(e, Bit) else e.kind for e in seq)
    count = 18 if requester.mdb is not None else 9
    want = " ".join(["S"] + ["b"] * count + ["P"])
    if shape != want:
        errors.append(f"framing: {shape} != {want}")
    else:
        if seq[0].time != requester.start_time:
            errors.append(f"START at {seq[0].time} ns not raised by the requester")
        header = requester.address << 1 | 1
        for i, b in enumerate(seq[1:9]):
            bit = header >> (7 - i) & 1
            if b.value != bit:
                errors.append(f"header bit {i}: SDA {b.value} != {bit}")
            elif not bit and b.peer:
                errors.append(f"header bit {i}: low without the requester")
            if b.dut_en and b.dut_o and not b.peer:
                errors.append(f"header bit {i}: DUT drives SDA high against the requester")
        if requester.mdb is not None:
            for i, b in enumerate(seq[10:18]):
                bit = requester.mdb >> (7 - i) & 1
                if b.value != bit or b.dut_en or b.peer != bit:
                    errors.append(f"MDB bit {i}: {b}")
            if seq[18].value or seq[18].peer:
                errors.append("Expected MDB terminal T=0")
        ack = seq[9]
        if not ack.peer:
            errors.append("ACK bit: requester pulls SDA low")
        if bool(ack.dut_en and not ack.dut_o) != acked:
            errors.append(f"ACK bit: DUT {'does not ACK' if acked else 'ACKs'}")
    assert not errors, f"IBI checker errors: {errors} [{shape}]"


async def bus_available(env):
    # Bus Available (tAVAL, 1 us) after BUS_ENABLE, with margin.
    await Timer(5, units="us")
    assert not await env.monitor.collect(), "Bus traffic before the IBI"


async def unknown_ibi(dut, phase_ns):
    """Vary only the start request offset from the last DAT read."""
    env = await setup_controller(dut, peer=False)
    idle = await idle_levels(env)
    r, tl = env.reg, env.tl
    assert not await tl.read(r.IBI_NOTIFY_CTRL) & NOTIFY_IBI_REJECTED, "NOTIFY_IBI_REJECTED"
    await tl.write(r.PIO_INTR_STATUS_ENABLE, IBI_STATUS_THLD)
    await bus_available(env)

    for idx in range(env.info["dat_entries"]):
        entry = await env.hci.read_dat(idx)
        assert (entry[0] >> 16) & 0x7f != UNKNOWN_ADDR, (idx, entry)
    if phase_ns:
        await Timer(phase_ns, units="ns")
    requester = IbiRequester(dut, UNKNOWN_ADDR, self_ack=fault("x_ibi_self_ack"))
    acked = await requester.request()
    check_ibi_frame(await ibi_events(env), requester, acked=False)
    assert not acked, "Requester sampled an ACK"
    # OpenTitan ctrl_ibi requires NACK and no queued data. There is no
    # matching DAT entry with IBI_REJECT (HCI 1.2 Table 130) and no
    # credit policy here. Quiet after STOP is a local traffic guard.
    await Timer(10, units="us")
    levels = await ibi_levels(env)
    assert levels == (0, 0), f"IBI (status count, buffer level) {levels} after a NACK"
    assert not await tl.read(r.PIO_INTR_STATUS) & IBI_STATUS_THLD, "IBI_STATUS_THLD_STAT set"
    frames = await env.monitor.collect()
    assert not frames, f"Bus traffic after the NACK: {[f.summary() for f in frames]}"

    # Ordinary follow-up: the pinned target adapter joins the idle bus at DAT[PEER].
    env.peer = I3CTarget(sda_i=dut.bus_sda, sda_o=dut.ctrl_sda, scl_i=dut.bus_scl,
                         scl_o=dut.ctrl_scl, address=PEER_ADDR)
    env.peers = [env.peer]
    ledger, payload = Ledger(), bytes.fromhex("5aa5c33c01")
    await queue_write(env, ledger, 1, payload)
    await service(env, ledger, 1)
    check_private(await env.monitor.collect(), [Expect(PEER_ADDR, False, data=payload)])
    peer_received(env, payload)
    await env.check_controller_idle(idle)
