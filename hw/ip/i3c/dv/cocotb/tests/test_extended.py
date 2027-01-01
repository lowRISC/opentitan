# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Private transfer sequencing, virtual target routing and interrupt service."""
import cocotb
from cocotb.triggers import RisingEdge

from checks import check_read, check_write
from environment import setup
from tti import VT_ADDR
from watch import Steady


@cocotb.test(timeout_time=500, timeout_unit="us")
async def empty_then_ready(dut):
    """NACK a read while the TX queue is empty, then return data once it is queued."""
    env = await setup(dut)
    result = await env.bus.i3c_read(VT_ADDR[0], 3)
    assert result.nack and not result.data, result
    await env.target.queue_transmit(b"abc")
    await check_read(env.bus, b"abc")
    env.check_idle()


@cocotb.test(timeout_time=500, timeout_unit="us")
async def wrong_read_preserves_data(dut):
    """Leave VT0's queued reply intact when a read targets a disabled address."""
    env = await setup(dut)
    await env.target.queue_transmit(b"keep")
    # VT1 is disabled. Its address must not consume VT0's reply.
    result = await env.bus.i3c_read(VT_ADDR[1], 4)
    assert result.nack and not result.data, result
    await check_read(env.bus, b"keep")
    env.check_idle()


@cocotb.test(timeout_time=500, timeout_unit="us")
async def repeated_start(dut):
    """Transfer both payloads of a write followed by a repeated START and a read."""
    env = await setup(dut)
    await env.target.queue_transmit(b"reply")
    result = await env.bus.i3c_write(VT_ADDR[0], b"addr", stop=False)
    assert not result.nack and env.bus.bus_active
    # Start the read directly with Sr and the target address.
    await check_read(env.bus, b"reply", send_rsvd=False)
    check_write(await env.target.receive(), b"addr")
    assert await env.target.levels() == (0, 0)
    env.check_idle()


@cocotb.test(timeout_time=500, timeout_unit="us")
async def tx_queue_order(dut):
    """Return two queued replies in order, without padding bytes from the first."""
    env = await setup(dut)
    payloads = (b"abc", b"defgh")
    for payload in payloads:
        await env.target.queue_transmit(payload)
    for payload in payloads:
        await check_read(env.bus, payload)
    env.check_idle()


@cocotb.test(timeout_time=500, timeout_unit="us")
async def virtual_target_writes(dut):
    """Identify the addressed virtual target and its payload in the shared RX queue."""
    env = await setup(dut, targets=2)
    writes = ((1, b"vt1"), (0, b"vt0"))
    for vt, payload in writes:
        assert not (await env.bus.i3c_write(VT_ADDR[vt], payload)).nack
    # Both targets share one RX queue. Check routing before accepting the data.
    for vt, payload in writes:
        check_write(await env.target.receive(), payload, vt)
    assert await env.target.levels() == (0, 0)
    env.check_idle()


@cocotb.test(timeout_time=500, timeout_unit="us")
async def virtual_target_reads(dut):
    """Serve each virtual target from its own TX queue, read in reverse order of queueing."""
    env = await setup(dut, targets=2)
    await env.target.queue_transmit(b"vt0", vt=0)
    await env.target.queue_transmit(b"vt1", vt=1)
    # Read in reverse order to distinguish independent queues from a single FIFO.
    await check_read(env.bus, b"vt1", vt=1)
    await check_read(env.bus, b"vt0", vt=0)
    env.check_idle()


@cocotb.test(timeout_time=500, timeout_unit="us")
async def rx_interrupt(dut):
    """Keep a masked RX interrupt off the pin, raise it when unmasked and clear it on service."""
    env = await setup(dut)
    await env.target.enable_rx_interrupt(masked=True)
    masked = Steady(dut.intr_targ, 0, "Masked RX interrupt reached the pin").start()
    assert not (await env.bus.i3c_write(VT_ADDR[0], b"data")).nack
    await env.target.wait_rx_ready(True)
    masked.stop()

    await env.target.mask_rx_interrupt(False)
    await env.wait_target_irq(True)
    check_write(await env.target.receive(), b"data")
    await env.target.wait_rx_ready(False)
    await env.wait_target_irq(False)
    env.check_idle()


@cocotb.test(timeout_time=500, timeout_unit="us")
async def concurrent_rx(dut):
    """Drain the first write and clear its interrupt while the second write is in progress."""
    env = await setup(dut)
    await env.target.enable_rx_interrupt()
    assert not int(dut.intr_targ.value)
    assert not (await env.bus.i3c_write(VT_ADDR[0], b"first")).nack
    await env.wait_target_irq(True)

    # Start the next transfer before servicing the first interrupt over TL-UL.
    second = cocotb.start_soon(env.bus.i3c_write(VT_ADDR[0], b"second"))
    await RisingEdge(dut.bus_scl)
    check_write(await env.target.receive(), b"first")
    await env.wait_target_irq(False)
    assert env.bus.bus_active and not second.done(), "RX service missed the second write"

    assert not (await second).nack
    await env.wait_target_irq(True)
    check_write(await env.target.receive(), b"second")
    assert await env.target.levels() == (0, 0)
    await env.wait_target_irq(False)
    env.check_idle()
