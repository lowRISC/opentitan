# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Hardware NACK retry from DAT DEV_NACK_RETRY_CNT (bits 30:29), then error halt."""
from dataclasses import dataclass

import cocotb
from cocotb.triggers import Timer
from cocotb.utils import get_sim_time

from environment import ABSENT_ADDR, PEER_ADDR, setup_controller
from halt import PinLog
from hci import (ERR_NACK, INTR_HCI, RESUME, TRANSFER_ERR, Ledger, dat_entry,
                 immediate_write)
from monitor import Bit, Cond, Expect
from scenario import (ABSENT, PEER, check_private, idle_levels, no_late_response,
                      peer_received, service)

RETRIES = 1  # one hardware retry: two attempts on the bus


@dataclass(frozen=True)
class Sample:
    begin: float  # ns before the first read of the sample
    end: float    # ns after the last read of the sample
    status: int   # PIO_INTR_STATUS
    control: int  # HC_CONTROL
    responses: int


async def watch(env, attempts=240):
    """Sample error status, halt and response level until a response is queued.

    Poll every microsecond plus three TL reads. The independent pin log
    catches pulses between polls.
    """
    tl, r = env.tl, env.reg
    samples = []
    for _ in range(attempts):
        begin = get_sim_time("ns")
        status = await tl.read(r.PIO_INTR_STATUS)
        control = await tl.read(r.HC_CONTROL)
        responses = (await tl.read(r.QUEUE_STATUS_LEVEL) >> 8) & 0xFF
        samples.append(Sample(begin, get_sim_time("ns"), status, control, responses))
        if responses:
            return samples
        await Timer(1, units="us")
    raise AssertionError(f"No response after {attempts} samples, last {samples[-1]}")


def frame_times(events):
    """(START time, ACK-bit SCL rise time) of each frame, in bus order."""
    times, start, count = [], None, None
    for ev in events:
        if isinstance(ev, Cond) and ev.kind in ("S", "Sr"):
            start, count = ev.time, 0
        elif isinstance(ev, Cond) and ev.kind == "P":
            count = None
        elif isinstance(ev, Bit) and count is not None:
            count += 1
            if count == 9:
                times.append((start, ev.time))
    return times


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_halt_retry(dut):
    """DAT[ABSENT] with one NACK retry: two refused attempts, then one error response.

    Error status, interrupt pin and halt must stay clear until the second NACK.
    W1C, explicit RESUME, then a nominal write to the peer.
    """
    env = await setup_controller(dut, enable=False)
    tl, r, hci = env.tl, env.reg, env.hci
    await hci.write_dat(ABSENT, ABSENT_ADDR, nack_retry=RETRIES)
    entry = await hci.read_dat(ABSENT)
    assert entry == dat_entry(ABSENT_ADDR, RETRIES), f"DAT[{ABSENT}] {entry}"
    assert (entry[0] >> 29) & 3 == RETRIES, f"DEV_NACK_RETRY_CNT in {entry[0]:#010x}"
    # INTERVAL_TIME1.COMMAND_RETRY is a signed adjustment in 256-clock units.
    # At 50 MHz, 800 us minus 128 * 256 clocks gives 144.64 us.
    await tl.write(r.INTERVAL_TIME1, 0x80)
    assert await tl.read(r.INTERVAL_TIME1) == 0x80
    await hci.enable()
    idle = await idle_levels(env)

    await tl.write(r.INTR_ENABLE, INTR_HCI)
    await tl.write(r.PIO_INTR_STATUS_ENABLE, TRANSFER_ERR)
    await tl.write(r.PIO_INTR_SIGNAL_ENABLE, TRANSFER_ERR)
    status = await tl.read(r.PIO_INTR_STATUS)
    control = await tl.read(r.HC_CONTROL)
    assert not status & TRANSFER_ERR, f"PIO_INTR_STATUS {status:#x} before work"
    assert not control & RESUME, f"HC_CONTROL {control:#x}: halted before work"
    assert int(dut.intr_hci.value) == 0, "intr_hci asserted before work"
    pin = PinLog(dut.intr_hci)

    refused = bytes.fromhex("e7193c")
    await hci.submit(immediate_write(1, ABSENT, refused, wroc=True))
    samples = await watch(env)
    response = await hci.pop_response()
    assert (response.tid, response.status) == (1, ERR_NACK), f"Refusal response {response}"
    assert response.length == len(refused), f"Expected all write bytes remaining: {response}"

    # Leave room for a third attempt or a second response, should either occur.
    await Timer(20, units="us")
    events = env.monitor.events  # collect() replaces the list after decoding this one
    frames = await env.monitor.collect()
    check_private(frames, [Expect(ABSENT_ADDR, False, ack=False)] * (RETRIES + 1))
    times = frame_times(events)
    assert len(times) == 4, f"Frame times {times}"
    first_nack, retry_start, second_nack = times[1][1], times[2][0], times[3][1]
    # No competing bus traffic. Allow 5 us for STOP and bus turnaround
    # as a test progress bound, not a protocol maximum.
    delay = retry_start - first_nack
    assert 144_640 <= delay <= 149_640, f"Retry delay {delay} ns outside the test window"
    dut._log.info("NACKs at %.0f ns and %.0f ns, retry START at %.0f ns",
                  first_nack, second_nack, retry_start)

    # Only classify samples completed before the final refusal. The pin log
    # covers edges even when the last TL read straddles the NACK.
    early = [s for s in samples if s.end < second_nack and (
        s.status & TRANSFER_ERR or s.control & RESUME or s.responses)]
    assert not early, f"Error, halt or response before the second NACK ({second_nack} ns): {early}"
    between = [s for s in samples if first_nack < s.begin and s.end < retry_start]
    assert between, (f"No sample between the first NACK ({first_nack} ns) and the retry "
                     f"START ({retry_start} ns): {samples[:4]}")
    rises = pin.rises()
    assert rises, f"intr_hci never asserted, edges {pin.edges}"
    assert rises[0] >= second_nack, (
        f"intr_hci rose at {rises[0]} ns, before the second NACK at {second_nack} ns")
    assert len(rises) == 1, f"intr_hci asserted more than once, edges {pin.edges}"

    # Final refusal: status, interrupt and halt held, no further work.
    status = await tl.read(r.PIO_INTR_STATUS)
    state = await tl.read(r.INTR_STATE)
    control = await tl.read(r.HC_CONTROL)
    levels = await hci.levels()
    assert status & TRANSFER_ERR, f"PIO_INTR_STATUS {status:#x}: TRANSFER_ERR_STAT clear"
    assert state & INTR_HCI, f"INTR_STATE {state:#x}: hci clear"
    assert int(dut.intr_hci.value) == 1, f"intr_hci dropped before W1C, edges {pin.edges}"
    assert control & RESUME, f"HC_CONTROL {control:#x}: RESUME clear (no halt)"
    assert levels == idle, f"HCI levels after refusal {levels} != idle {idle}"
    peer_received(env, b"")

    await tl.write(r.PIO_INTR_STATUS, TRANSFER_ERR)
    status = await tl.read(r.PIO_INTR_STATUS)
    assert not status & TRANSFER_ERR, f"PIO_INTR_STATUS {status:#x}: W1C did not clear"
    await env.wait_hci_irq(0)
    cleared = get_sim_time("ns")
    control = await tl.read(r.HC_CONTROL)
    assert control & RESUME, f"HC_CONTROL {control:#x}: halt left by W1C"

    assert await hci.recover_after_error(), "Halt not reported at RESUME"
    nominal, ledger = bytes.fromhex("5ac3e1"), Ledger()
    await hci.submit(immediate_write(2, PEER, nominal, wroc=True))
    ledger.expect(2, length=0)
    await service(env, ledger, 1)
    await no_late_response(env)
    check_private(await env.monitor.collect(), [Expect(PEER_ADDR, False, data=nominal)])
    peer_received(env, nominal)
    status = await tl.read(r.PIO_INTR_STATUS)
    assert not status & TRANSFER_ERR, f"PIO_INTR_STATUS {status:#x} after nominal write"
    assert not pin.rises(after=cleared), f"intr_hci reasserted after W1C, edges {pin.edges}"
    await env.check_controller_idle(idle)
