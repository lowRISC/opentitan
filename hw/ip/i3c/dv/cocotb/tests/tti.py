# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Software view of the OpenTitan target for short private transfers."""
from dataclasses import dataclass

from cocotb.triggers import ClockCycles

# Port indices in hw/ip/i3c/rtl/i3c_pkg.sv (tti_port_e).
RX_DESC = 0
RX_DATA = 1
TX0_DESC = 5
TX0_DATA = 9

# The primary partition in this bench implements two virtual targets.
VT_ADDR = (0x1B, 0x2B)
RX_DESC_READY = 1 << 0
INTR_TARG = 1 << 1


@dataclass(frozen=True)
class RxDescriptor:
    """One RX descriptor word from the shared TTI RX descriptor queue."""

    start: bool
    complete: bool
    status: int
    targets: int
    address: int
    is_group: bool
    length: int

    @classmethod
    def decode(cls, word):
        """Decode a descriptor word laid out as i3c_tti_rx_desc_t (i3c_tti_pkg.sv)."""
        return cls(
            start=bool(word & (1 << 31)),
            complete=bool(word & (1 << 30)),
            status=(word >> 27) & 7,
            targets=(word >> 23) & 0xF,
            address=(word >> 16) & 0x7F,
            is_group=bool(word & (1 << 15)),
            length=word & 0x3FFF,
        )


@dataclass(frozen=True)
class RxTransfer:
    """One received transfer: its descriptors, in order, and its payload."""

    descriptors: tuple[RxDescriptor, ...]
    data: bytes


class Target:
    """Service the shared RX queue and per-virtual-target TX queues."""

    def __init__(self, tl, reg, clk):
        self.tl = tl
        self.reg = reg
        self.clk = clk

    async def levels(self):
        """Return the number of queued RX descriptors and of queued RX data words."""
        descriptors = await self.tl.read(self.reg.TARG_QUEUE_STATUS_LEVEL)
        words = await self.tl.read(self.reg.TARG_BUF_STATUS_LEVEL)
        return descriptors & 0xFF, words & 0xFFF

    async def wait_pending(self, descriptors, words, attempts=200):
        """Poll until at least the given numbers of descriptors and data words are queued."""
        for _ in range(attempts):
            count, used = await self.levels()
            if count >= descriptors and used >= words:
                return count, used
        raise AssertionError(
            f"RX timeout waiting for {descriptors} descriptors and {words} words, "
            f"found {count} descriptors and {used} words"
        )

    async def receive(self):
        """Consume one transfer, leaving later descriptors and data queued."""
        descriptors = []
        while True:
            await self.wait_pending(1, 0)
            desc = RxDescriptor.decode(await self.tl.read(self.reg.TTI_PORTS + RX_DESC * 4))
            assert desc.start == (not descriptors), f"Unexpected RX Start flag: {desc}"
            descriptors.append(desc)
            if desc.complete:
                break

        # Length counts bytes per segment. The final word is padded at transfer end.
        length = sum(d.length for d in descriptors)
        words = (length + 3) // 4
        await self.wait_pending(0, words)
        data = bytearray()
        for _ in range(words):
            word = await self.tl.read(self.reg.TTI_PORTS + RX_DATA * 4)
            data.extend(word.to_bytes(4, "little"))
        return RxTransfer(tuple(descriptors), bytes(data[:length]))

    async def poll(self, address, mask, expected, attempts=2000):
        """Read address until the bits in mask equal expected, and return the value read."""
        for _ in range(attempts):
            value = await self.tl.read(address)
            if value & mask == expected:
                return value
        raise AssertionError(
            f"Poll timeout at {address:#x}: {value:#x}, expected {expected:#x}/{mask:#x}"
        )

    async def enable(self, targets=1):
        """Configure VT0 alone or both targets before connecting to the bus."""
        if targets not in (1, 2):
            raise ValueError(f"Unsupported target count {targets}")
        r = self.reg
        await self.tl.write(r.TARG_ADDR_0, 0x80000000 | VT_ADDR[0] << 16)
        await self.tl.write(r.TARG_CHAR_0, 0x3E5A1234)
        if targets == 2:
            await self.tl.write(r.TARG_ADDR_1, 0x80000000 | VT_ADDR[1] << 16)
            await self.tl.write(r.TARG_CHAR_1, 0x3E5A1255)
        await self.tl.write(r.TARG_CONTROL, 1)
        await self.tl.write(r.TARG_ENABLE, (1 << targets) - 1)
        # CONNECTED follows synchronization of configuration into the SCL domain.
        await self.poll(r.TARG_STATUS, 1 << 29, 1 << 29)

    async def enable_rx_interrupt(self, *, masked=False):
        """Enable RX descriptor status and route the target interrupt to the pin."""
        await self.tl.write(self.reg.INTR_ENABLE, INTR_TARG)
        await self.tl.write(self.reg.TARG_INTR_STATUS_ENABLE, RX_DESC_READY)
        await self.mask_rx_interrupt(masked)

    async def mask_rx_interrupt(self, masked):
        """Mask or unmask RX descriptor status on the target interrupt."""
        await self.tl.write(self.reg.TARG_INTR_SIGNAL_ENABLE, 0 if masked else RX_DESC_READY)

    async def wait_rx_ready(self, ready):
        """Poll until the RX descriptor ready status equals ready."""
        await self.poll(self.reg.TARG_INTR_STATUS, RX_DESC_READY, RX_DESC_READY if ready else 0)

    async def queue_transmit(self, payload, vt=0):
        """Queue payload as the reply to the next private read of virtual target vt."""
        if vt not in range(len(VT_ADDR)):
            raise ValueError(f"Invalid virtual target {vt}")
        # TX data and descriptor ports are each contiguous in virtual target order.
        base = self.reg.TTI_PORTS
        for pos in range(0, len(payload), 4):
            word = int.from_bytes(payload[pos:pos + 4].ljust(4, b"\0"), "little")
            await self.tl.write(base + (TX0_DATA + vt) * 4, word)
        await self.tl.write(base + (TX0_DESC + vt) * 4, len(payload))
        await ClockCycles(self.clk, 20)
