# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Controller halt on a transfer error (testplan ctrl_errors, ctrl_error_exits, interrupts).

On an error the Controller reports PIO_INTR_STATUS.TRANSFER_ERR_STAT and halts command
processing until software resumes it (HCI 6.8.4, 6.13). The write NACK
length is checked in ctrl_wroc_error.
"""
import cocotb
from cocotb.triggers import Timer
from cocotb.utils import get_sim_time

from environment import ABSENT_ADDR, DEVICES, PEER_ADDR, setup_controller
from faults import active as fault
from hci import (BUS_ENABLE, ERR_NACK, IBA_INCLUDE, INTR_HCI, RESUME, TRANSFER_ERR,
                 TX_FIFO_RST, TX_WORDS, Ledger, immediate_write, regular_command)
from halt import PinLog, halt_problems
from monitor import Expect
from scenario import (ABSENT, PEER, RESET_VALUES, check_private, check_rx, idle_levels,
                      no_late_response, peer_bytes, peer_received, queue_read, queue_write,
                      service)

REJECTED = bytes.fromhex("e7d6c5b4a3")  # Not a DWORD multiple.


async def enable_error_irq(env, signal=True):
    tl, r = env.tl, env.reg
    await tl.write(r.INTR_ENABLE, INTR_HCI)
    await tl.write(r.PIO_INTR_STATUS_ENABLE, TRANSFER_ERR)
    await tl.write(r.PIO_INTR_SIGNAL_ENABLE, TRANSFER_ERR if signal else 0)


async def fail_write(env, queued, ack=False):
    """WROC-clear write NACKed at ABSENT, with (tx_data, command) pairs queued behind it.

    Waits for the error response (left in the queue), then 20 us, enough for the queued
    work to finish if the Controller does not halt. Returns all bus frames so far.
    """
    hci = env.hci
    await hci.write_data(REJECTED)
    for data, _ in queued:
        await hci.write_data(data)
    await hci.submit(regular_command(1, ABSENT, read=False, length=len(REJECTED), wroc=False))
    for _, command in queued:
        await hci.submit(command)
    assert (await hci.levels())[1] == 0, "Failed write completed before the queue was filled"
    await hci.wait_responses(1)
    await Timer(20, units="us")
    frames = await env.monitor.collect()
    check_private(frames[:2], [Expect(ABSENT_ADDR, False, ack=ack)])
    return frames


async def assert_halted(env, when):
    control = await env.tl.read(env.reg.HC_CONTROL)
    assert control & RESUME and control & BUS_ENABLE, f"HC_CONTROL {control:#x} {when}: not halted"
    frames = await env.monitor.collect()
    assert not frames, f"Bus traffic {when}, before RESUME: {[f.summary() for f in frames]}"
    responses = (await env.hci.levels())[1]
    assert not responses, f"{responses} responses {when}, before RESUME"
    assert not env.peer._mem.len, f"Peer received {peer_bytes(env.peer).hex()} {when}"


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_halt_write(dut):
    """WROC-clear write NACK with an immediate write queued: masked then signalled
    TRANSFER_ERR, halt through W1C, RESUME=0 and TX_FIFO_RST, then the write runs once."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    tl, r, hci = env.tl, env.reg, env.hci
    await enable_error_irq(env, signal=False)
    status = await tl.read(r.PIO_INTR_STATUS)
    assert status == 0 and not int(dut.intr_hci.value), f"Error status before work {status:#x}"
    pin = PinLog(dut.intr_hci)

    follow = bytes.fromhex("5a3cc3a5")
    frames = await fail_write(env, [(b"", immediate_write(2, PEER, follow, wroc=True))],
                              ack=fault("x_halt_nack"))
    first = await hci.pop_response()
    assert (first.tid, first.status) == (1, ERR_NACK), f"Error response {first}: want TID 1, 0x5"
    assert first.length == len(REJECTED), f"Expected all write bytes remaining: {first}"
    problems = await halt_problems(env, 0, frames)
    if pin.rises() or int(dut.intr_hci.value):
        problems.append(f"intr_hci asserted with the signal enable clear, edges {pin.edges}")
    assert not problems, "Halt after write NACK: " + "; ".join(problems)

    # Signal enable, then INTR_ENABLE, gate the pin; the status stays set throughout.
    await tl.write(r.PIO_INTR_SIGNAL_ENABLE, TRANSFER_ERR)
    await env.wait_hci_irq(1)
    assert await tl.read(r.INTR_STATE) & INTR_HCI, "INTR_STATE.hci clear while intr_hci high"
    await tl.write(r.INTR_ENABLE, 0)
    await env.wait_hci_irq(0)
    assert await tl.read(r.PIO_INTR_STATUS) & TRANSFER_ERR, "TRANSFER_ERR_STAT lost when masked"
    await tl.write(r.INTR_ENABLE, INTR_HCI)
    await env.wait_hci_irq(1)

    await tl.write(r.PIO_INTR_STATUS, 0xFFFFFFFF ^ TRANSFER_ERR)
    status = await tl.read(r.PIO_INTR_STATUS)
    assert status & TRANSFER_ERR and int(dut.intr_hci.value), (
        f"PIO_INTR_STATUS {status:#x}: TRANSFER_ERR_STAT cleared by writing other bits")
    await tl.write(r.PIO_INTR_STATUS, TRANSFER_ERR)
    await env.wait_hci_irq(0)
    cleared = get_sim_time("ns")
    status = await tl.read(r.PIO_INTR_STATUS)
    assert not status & TRANSFER_ERR, f"PIO_INTR_STATUS {status:#x}: W1C did not clear"

    # Only an explicit RESUME ends the halt.
    await Timer(5, units="us")
    await assert_halted(env, "after TRANSFER_ERR_STAT W1C")
    await tl.write(r.HC_CONTROL, BUS_ENABLE | IBA_INCLUDE)
    await Timer(5, units="us")
    await assert_halted(env, "after writing HC_CONTROL with RESUME=0")
    await tl.write(r.RESET_CONTROL, TX_FIFO_RST)  # Discard the rejected payload.
    await hci.poll(r.DATA_BUFFER_STATUS_LEVEL, 0xFF, TX_WORDS)
    await Timer(5, units="us")
    await assert_halted(env, "after TX_FIFO_RST")

    assert await hci.recover_after_error(), "Halt not reported at RESUME"
    ledger = Ledger()
    ledger.expect(2)
    await service(env, ledger, 1)
    await no_late_response(env)
    check_private(await env.monitor.collect(), [Expect(PEER_ADDR, False, data=follow)])
    peer_received(env, follow)
    status = await tl.read(r.PIO_INTR_STATUS)
    assert not status & TRANSFER_ERR, f"PIO_INTR_STATUS {status:#x} after the clean transfer"
    assert not pin.rises(after=cleared), f"intr_hci reasserted after W1C, edges {pin.edges}"
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_halt_reset(dut):
    """Block reset while halted with an error response, TRANSFER_ERR, the pin and two
    commands with TX data pending: no phantom work or IRQ after reconfiguration.

    Halt discrepancies before the reset are reported last, so the reset checks also run
    on RTL that does not halt.
    """
    env = await setup_controller(dut)
    await idle_levels(env)
    tl, r = env.tl, env.reg
    await enable_error_irq(env)
    stale = bytes.fromhex("b1b2b3b4b5b6")
    frames = await fail_write(env, [
        (stale, regular_command(2, PEER, read=False, length=len(stale))),
        (b"", immediate_write(3, PEER, b"\xc1\xc2", wroc=True)),
    ])
    pre = await halt_problems(env, 1, frames)
    if not int(dut.intr_hci.value):
        pre.append("intr_hci low with TRANSFER_ERR pending")
    if env.peer._mem.len:  # Already reported; keep the post-reset checks independent.
        env.peer._mem.read(env.peer._mem.len)

    await env.reset()  # rst_ni and rst_aon_ni, bus idle
    pin = PinLog(dut.intr_hci)
    env.check_idle()
    assert not int(dut.intr_hci.value) and not int(dut.intr_targ.value), "IRQ across reset"
    expected = dict(RESET_VALUES)
    if fault("x_halt_reset_resume"):
        expected["HC_CONTROL"] |= RESUME
    for name, value in expected.items():
        actual = await tl.read(getattr(r, name))
        assert actual == value, f"{name} after reset {actual:#x} != {value:#x}"

    env.info = await env.hci.discover()
    await env.hci.configure(DEVICES)
    await enable_error_irq(env)
    status = await tl.read(r.PIO_INTR_STATUS)
    assert status == 0, f"PIO_INTR_STATUS {status:#x} once re-enabled after reset"
    await env.hci.enable()
    idle = await idle_levels(env)
    await Timer(10, units="us")  # Nothing queued before the reset may run now.
    frames = await env.monitor.collect()
    assert not frames, f"Phantom bus traffic after reset: {[f.summary() for f in frames]}"
    levels = await env.hci.levels()
    assert levels == idle, f"HCI levels {levels} != idle {idle} after reset"
    assert not env.peer._mem.len, f"Peer received {peer_bytes(env.peer).hex()} after reset"
    control = await tl.read(r.HC_CONTROL)
    assert not control & RESUME, f"HC_CONTROL {control:#x}: halted after reset"
    assert not pin.rises(), f"Phantom intr_hci after reset, edges {pin.edges}"

    payload, ledger = bytes.fromhex("7a6b5c4d3e"), Ledger()
    await queue_write(env, ledger, 4, payload)
    await queue_read(env, ledger, 5, len(payload))
    await service(env, ledger, 2)
    await check_rx(env, payload)
    await no_late_response(env)
    check_private(await env.monitor.collect(), [
        Expect(PEER_ADDR, False, data=payload), Expect(PEER_ADDR, True, data=payload)])
    status = await tl.read(r.PIO_INTR_STATUS)
    assert not status & TRANSFER_ERR, f"PIO_INTR_STATUS {status:#x} after valid traffic"
    assert not pin.rises(), f"intr_hci asserted after reset, edges {pin.edges}"
    await env.check_controller_idle(idle)
    assert not pre, "Pending halt not established before reset: " + "; ".join(pre)


@cocotb.test(timeout_time=500, timeout_unit="us")
async def ctrl_halt_invalid(dut):
    """WROC-clear write NACK with an invalid immediate command (RNW set) queued: halt holds
    the rejection through W1C and TX_FIFO_RST, then RESUME rejects TID 2 once, NOT_SUPPORTED."""
    env = await setup_controller(dut)
    idle = await idle_levels(env)
    tl, r, hci = env.tl, env.reg, env.hci
    await enable_error_irq(env, signal=False)

    # TCRI 7.1.2.1 Table 7 requires RNW (bit 29) clear for immediate commands.
    dw0, dw1 = immediate_write(2, PEER, bytes.fromhex("6e5d"), wroc=True)
    invalid = (dw0 | (1 << 29), dw1)
    dut._log.info("Queued invalid immediate command behind TID 1, DWORD0=%#010x", invalid[0])
    frames = await fail_write(env, [(b"", invalid)])
    first = await hci.pop_response()
    assert (first.tid, first.status) == (1, ERR_NACK), f"Error response {first}: want TID 1, 0x5"
    assert first.length == len(REJECTED), f"Expected all write bytes remaining: {first}"
    if (await hci.levels())[1]:
        early = await hci.pop_response()
        raise AssertionError(f"Response before RESUME: {early}")
    problems = await halt_problems(env, 0, frames)
    assert not problems, "Halt after write NACK: " + "; ".join(problems)

    await tl.write(r.PIO_INTR_STATUS, TRANSFER_ERR)
    status = await tl.read(r.PIO_INTR_STATUS)
    assert not status & TRANSFER_ERR, f"PIO_INTR_STATUS {status:#x}: W1C did not clear"
    await Timer(5, units="us")
    await assert_halted(env, "after TRANSFER_ERR_STAT W1C")

    await tl.write(r.RESET_CONTROL, TX_FIFO_RST)  # Discard the rejected payload.
    await hci.poll(r.DATA_BUFFER_STATUS_LEVEL, 0xFF, TX_WORDS)
    await Timer(5, units="us")
    await assert_halted(env, "after TX_FIFO_RST")

    assert await hci.recover_after_error(), "Halt not reported at RESUME"
    await hci.wait_responses(1)
    reject = await hci.pop_response()
    dut._log.info("Response after RESUME: %s", reject)
    # An illegal field combination must return NOT_SUPPORTED (TCRI 6.4.1.10).
    assert (reject.tid, reject.status) == (2, 0xA), (
        f"Response after RESUME {reject}: want TID 2, NOT_SUPPORTED 0xA")
    await no_late_response(env)
    frames = await env.monitor.collect()
    assert not frames, f"Bus traffic for the invalid command: {[f.summary() for f in frames]}"
    assert not env.peer._mem.len, f"Peer received {peer_bytes(env.peer).hex()} after RESUME"
    await env.check_controller_idle(idle)


@cocotb.test(timeout_time=200, timeout_unit="us")
async def ctrl_halt_masked(dut):
    """Disabling error status leaves the halt active, even for a queued decode error."""
    env = await setup_controller(dut)
    hci, r, tl = env.hci, env.reg, env.tl
    await tl.write(r.INTR_ENABLE, INTR_HCI)
    await tl.write(r.PIO_INTR_SIGNAL_ENABLE, TRANSFER_ERR)
    assert not await tl.read(r.PIO_INTR_STATUS_ENABLE) & TRANSFER_ERR
    pin = PinLog(dut.intr_hci)
    await hci.submit(regular_command(2, ABSENT, read=True, length=1))
    await hci.wait_responses(1)
    response = await hci.pop_response()
    assert (response.status, response.tid, response.length) == (ERR_NACK, 2, 0), response
    # TCRI 1.0 Table 9 recommends a nonzero length. Even this edge case
    # must stay queued during suspension. No post-resume verdict here.
    await hci.submit(regular_command(3, PEER, read=False, length=0))
    await tl.write(r.HC_CONTROL, BUS_ENABLE | IBA_INCLUDE)
    await Timer(10, units="us")
    check_private(await env.monitor.collect(), [Expect(ABSENT_ADDR, True, ack=False)])
    assert not await tl.read(r.PIO_INTR_STATUS) & TRANSFER_ERR
    assert not await tl.read(r.INTR_STATE) & INTR_HCI
    assert not pin.rises(), f"IRQ with status disabled, edges {pin.edges}"
    await assert_halted(env, "with a zero-length command queued")
    assert (await hci.levels())[2] == 0, "Unexpected RX data"
    # Discard the zero-length descriptor without testing its post-resume behavior.
    await env.reset()
    assert await tl.read(r.HC_CONTROL) == RESET_VALUES["HC_CONTROL"]
    for name in ("QUEUE_STATUS_LEVEL", "DATA_BUFFER_STATUS_LEVEL"):
        assert await env.tl.read(getattr(env.reg, name)) == RESET_VALUES[name], name
    assert not await env.monitor.collect(), "Unexpected bus traffic on reset"
    env.check_idle()
