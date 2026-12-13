# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Directed I3C target smoke checks."""
import cocotb
from cocotb.triggers import Timer

from environment import Environment


async def setup(dut, enable=True):
    """Start the bench and optionally enable the target."""
    env = Environment(dut)
    await env.start()
    if enable:
        await env.target.enable()
    return env


@cocotb.test(timeout_time=500, timeout_unit="us")
async def smoke_registers(dut):
    """Check the HCI version, TARG_CONTROL reset value, address readback and reset."""
    env = await setup(dut, enable=False)
    assert await env.tl.read(env.reg.HCI_VERSION) == 0x120
    control = await env.tl.read(env.reg.TARG_CONTROL)
    # EN_HDR_DDR and STBY_CR_SUPPORT reset high; target enable resets low.
    assert control == 0x102, f"TARG_CONTROL reset value {control:#x}"
    for value in (0x801B002A, 0x802B003A):
        await env.tl.write(env.reg.TARG_ADDR_0, value)
        assert await env.tl.read(env.reg.TARG_ADDR_0) == value
    await env.reset()
    assert await env.tl.read(env.reg.TARG_ADDR_0) == 0
    env.check_idle()


def check_write(env, transfer, expected):
    """Check the received descriptors and payload."""
    for desc in transfer.descriptors:
        assert desc.targets == 1 and desc.address == env.target.ADDRESS and not desc.is_group, desc
    assert transfer.descriptors[-1].status == 0, transfer.descriptors[-1]
    assert transfer.data == expected, f"RX payload: {transfer.data.hex()} != {expected.hex()}"


@cocotb.test(timeout_time=500, timeout_unit="us")
async def smoke_sdr_write(dut):
    """Receive two private writes before software services either, in order and intact."""
    env = await setup(dut)
    payloads = (b"\x96", bytes.fromhex("0123456789abcdef55aafe"))
    for payload in payloads:
        assert not (await env.bus.i3c_write(env.target.ADDRESS, payload)).nack
    # Delay firmware service until both writes have arrived.
    words = sum((len(payload) + 3) // 4 for payload in payloads)
    levels = await env.target.wait_pending(len(payloads), words)
    dut._log.info("Delayed service: RX descriptors=%d, data words=%d", *levels)
    for payload in payloads:
        check_write(env, await env.target.receive(), payload)
    assert await env.target.levels() == (0, 0)
    env.check_idle()


@cocotb.test(timeout_time=500, timeout_unit="us")
async def smoke_sdr_read(dut):
    """Return TL-UL-queued bytes on private reads, ended by the target on the final T-bit."""
    env = await setup(dut)
    for payload in (b"\x69", bytes.fromhex("fedcba9876543210aa5501")):
        await env.target.queue_transmit(payload)
        # Leave room for one extra byte so only the target can end the read
        # at the expected length by driving the final T-bit low.
        result = await env.bus.i3c_read(env.target.ADDRESS, len(payload) + 1)
        assert not result.nack
        actual = bytes(result.data)
        assert len(actual) == len(payload), (
            f"Expected target to end read at byte {len(payload)}, received {len(actual)}"
        )
        assert actual == payload, f"TX payload: {actual.hex()} != {payload.hex()}"
    env.check_idle()


@cocotb.test(timeout_time=500, timeout_unit="us")
async def smoke_wrong_address(dut):
    """NACK an unconfigured address, queue nothing, then accept a valid write."""
    env = await setup(dut)
    result = await env.bus.i3c_write(0x2B, b"\xde\xad")
    assert result.nack, "Unconfigured address must NACK"
    await Timer(1, units="us")
    assert await env.target.levels() == (0, 0)
    payload = b"\x12\x34\x56"
    assert not (await env.bus.i3c_write(env.target.ADDRESS, payload)).nack
    check_write(env, await env.target.receive(), payload)
    assert await env.target.levels() == (0, 0)
    env.check_idle()


@cocotb.test(timeout_time=500, timeout_unit="us")
async def smoke_reset_recovery(dut):
    """Empty the receive queues on reset with data pending, then reconfigure and receive."""
    env = await setup(dut)
    assert not (await env.bus.i3c_write(env.target.ADDRESS, b"before!")).nack
    pending = await env.target.wait_pending(1, 2)
    dut._log.info("Before reset: RX descriptors=%d, data words=%d", *pending)
    env.check_idle()
    await env.reset()
    assert await env.tl.read(env.reg.TARG_ENABLE) == 0
    assert await env.tl.read(env.reg.TARG_ADDR_0) == 0
    levels = await env.target.levels()
    dut._log.info("After reset: RX descriptors=%d, data words=%d", *levels)
    assert levels == (0, 0), f"RX levels after reset: {levels}"
    await env.target.enable()
    payload = b"after!"
    assert not (await env.bus.i3c_write(env.target.ADDRESS, payload)).nack
    check_write(env, await env.target.receive(), payload)
    assert await env.target.levels() == (0, 0)
    env.check_idle()
