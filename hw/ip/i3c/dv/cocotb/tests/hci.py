# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Software view of the OpenTitan Controller through the HCI PIO interface.

TCRI 1.0 Tables 7, 9 and 11 define the command and response fields.
HCI 1.2 Tables 18, 21, 41, 45–47 and 49 define control and PIO registers,
Tables 94–95 the debug queue levels, and Table 130 the device address table.
OpenTitan-specific buffer allocation and interrupt routing use the I3C
programmer's guide and register definitions.
"""
from dataclasses import dataclass

# TCRI Table 11 / HCI Response Descriptor error status codes. The values agree
# with the testplan (ctrl_responses: 0x5 NACK, 0xB reserved).
ERR_SUCCESS = 0x0
ERR_NACK = 0x5

# HCI CMD_ATTR (TCRI 7.1.2): 0x0 Regular Transfer Command.
CMD_ATTR_REGULAR = 0x0
CMD_ATTR_IMMEDIATE = 0x1
TX_FIFO_RST = 1 << 3  # RESET_CONTROL
MODE_SDR0 = 0x0

# HC_CONTROL
IBA_INCLUDE = 1
I2C_DEV_PRESENT = 1 << 7
# Writable configuration only. Exclude ABORT and read-only fields.
HC_CONFIG = (1 << 12) | (1 << 8) | I2C_DEV_PRESENT | (1 << 3) | IBA_INCLUDE
BUS_ENABLE = 1 << 31
RESUME = 1 << 30
MODE_SELECTOR = 1 << 6
# PIO_CONTROL
PIO_ENABLE = 1 << 0
PIO_RS = 1 << 1
# PIO_INTR_* bit positions
RESP_READY = 1 << 4
TRANSFER_ERR = 1 << 9
# INTR_ENABLE / INTR_STATE
INTR_HCI = 1 << 0

# Software buffer allocation (programmers_guide.md, Buffer allocation). Only the
# Controller TX buffer differs from the reset default: it is halved to 64 DWORDs
# so that the configuration is observable through QUEUE_SIZE and the free level.
TX_WORDS = 64
BUFFER_CONFIG = {
    "CTRL_TXBUF_CONFIG": (5 << 28) | ((TX_WORDS - 1) << 16) | 0x000,
    "CTRL_RXBUF_CONFIG": (6 << 28) | (0x0FF << 16) | 0x080,
    "COMMAND_QUEUE_CONFIG": (0x10 << 24) | (0x11F << 12) | 0x100,
    "RESPONSE_QUEUE_CONFIG": (0x10 << 24) | (0x12F << 12) | 0x120,
}
CR_QUEUE_SIZE = 0x10


def parity_addr(address):
    """DAT DYNAMIC_ADDRESS: bit 7 is the odd parity of the 7-bit address (HCI DAT)."""
    if address >> 7:
        raise ValueError(f"Address {address:#x} wider than 7 bits")
    return address | (0 if bin(address).count("1") % 2 else 0x80)


def dat_entry(dynamic_address, nack_retry=0):
    """Two DWORDs of an I3C DAT entry (DEVICE=0) with no auto-command."""
    if nack_retry not in range(4):
        raise ValueError(nack_retry)
    return (nack_retry << 29) | (parity_addr(dynamic_address) << 16), 0


def regular_command(tid, dev_index, *, read, length, toc=True, wroc=True, mode=MODE_SDR0):
    """Regular Transfer Command, TCRI 7.1.2.2 (DWORD0, DWORD1)."""
    if (tid not in range(16) or dev_index not in range(32) or length not in range(1 << 16)
            or mode not in range(8)):
        raise ValueError((tid, dev_index, length))
    dw0 = (int(toc) << 31 | int(wroc) << 30 | int(read) << 29 | mode << 26
           | dev_index << 16 | tid << 3 | CMD_ATTR_REGULAR)
    return dw0, length << 16


def immediate_write(tid, dev, payload, *, wroc):
    """TCRI 7.1.2.1. Encode the byte count in DTT and the data in DWORD1."""
    if tid not in range(16) or dev not in range(32) or not 1 <= len(payload) <= 4:
        raise ValueError((tid, dev, len(payload)))
    dw0 = (1 << 31 | int(wroc) << 30 | MODE_SDR0 << 26 | len(payload) << 23
           | dev << 16 | tid << 3 | CMD_ATTR_IMMEDIATE)
    return dw0, int.from_bytes(payload, "little")


@dataclass(frozen=True)
class Response:
    status: int
    tid: int
    length: int

    @classmethod
    def decode(cls, word):
        # TCRI 7.1.3: ERR_STATUS[31:28], TID[27:24], DATA_LENGTH[15:0].
        if word & 0x00FF0000:
            raise AssertionError(f"Response {word:#010x} sets reserved bits 23:16")
        return cls(status=word >> 28, tid=(word >> 24) & 0xF, length=word & 0xFFFF)


@dataclass(frozen=True)
class Expected:
    tid: int
    status: int
    length: int


class Ledger:
    """Each expected response arrives once, in submission order, with exact fields."""

    def __init__(self):
        self.pending = []
        self.completed = []

    def expect(self, tid, status=ERR_SUCCESS, length=0):
        self.pending.append(Expected(tid, status, length))

    def check(self, response):
        if not self.pending:
            raise AssertionError(f"Unexpected or duplicate response {response}")
        exp = self.pending.pop(0)
        assert response.tid == exp.tid, f"Response TID {response.tid} != expected {exp.tid}"
        assert response.status == exp.status, (
            f"Response status {response.status:#x} != expected {exp.status:#x} (TID {exp.tid})")
        assert response.length == exp.length, (
            f"Response DATA_LENGTH {response.length} != expected {exp.length} (TID {exp.tid})")
        self.completed.append(response)

    def done(self):
        assert not self.pending, f"Missing responses: {self.pending}"


def check_pio_ibi_status(word, address, length):
    """One accepted, complete regular IBI without timestamp (HCI 1.2 Table 147)."""
    # LAST_STATUS[24], IBI_ID[15:8] = address/R, DATA_LENGTH[7:0].
    # CHUNKS[23:16] describes DMA ring storage and is unused in PIO mode.
    expected = 1 << 24 | (address << 1 | 1) << 8 | length
    assert word & 0xFF00FFFF == expected, (
        f"PIO IBI status {word:#010x} != {expected:#010x} ignoring CHUNKS")


def pack(payload):
    return [int.from_bytes(payload[i:i + 4].ljust(4, b"\0"), "little")
            for i in range(0, len(payload), 4)]


def unpack(words, length):
    data = b"".join(w.to_bytes(4, "little") for w in words)
    return data[:length]


class Hci:
    """PIO-mode driver. Port addresses come from capability discovery."""

    def __init__(self, tl, reg):
        self.tl = tl
        self.reg = reg
        self.base = reg.HCI_VERSION  # HCI section offsets are relative to this
        self.cmd_port = self.resp_port = self.data_port = self.dat = None

    async def discover(self):
        r, tl = self.reg, self.tl
        info = {
            "version": await tl.read(r.HCI_VERSION),
            "control": await tl.read(r.HC_CONTROL),
            "caps": await tl.read(r.HC_CAPABILITIES),
            "dat": await tl.read(r.DAT_SECTION_OFFSET),
            "pio": await tl.read(r.PIO_SECTION_OFFSET),
            "ctrl_status": await tl.read(r.CTRL_STATUS),
            "queue_size": await tl.read(r.QUEUE_SIZE),
        }
        pio = self.base + (info["pio"] & 0xFFFF)
        self.cmd_port, self.resp_port, self.data_port = pio, pio + 4, pio + 8
        self.dat = self.base + (info["dat"] & 0xFFF)
        info["dat_entries"] = (info["dat"] >> 12) & 0x7F
        info["dat_entry_size"] = info["dat"] >> 28
        return info

    async def configure(self, devices):
        """Buffers, thresholds and DAT entries. Must precede BUS_ENABLE."""
        assert self.dat is not None, "discover() first"
        for name, value in BUFFER_CONFIG.items():
            await self.tl.write(getattr(self.reg, name), value)
        # Response ready at >= 1 response; start transfers with the smallest
        # buffer thresholds (DATA_BUFFER_THLD_CTRL fields 0).
        await self.tl.write(self.reg.QUEUE_THLD_CTRL, 0x01010101)
        await self.tl.write(self.reg.DATA_BUFFER_THLD_CTRL, 0)
        for index, address in enumerate(devices):
            await self.write_dat(index, address)

    async def write_dat(self, index, address, nack_retry=0):
        lo, hi = dat_entry(address, nack_retry)
        await self.tl.write(self.dat + 8 * index, lo)
        await self.tl.write(self.dat + 8 * index + 4, hi)

    async def read_dat(self, index):
        return (await self.tl.read(self.dat + 8 * index),
                await self.tl.read(self.dat + 8 * index + 4))

    async def enable(self):
        await self.tl.write(self.reg.PIO_CONTROL, PIO_ENABLE | PIO_RS)
        await self.tl.write(self.reg.HC_CONTROL, BUS_ENABLE | IBA_INCLUDE)

    async def submit(self, command):
        dw0, dw1 = command
        await self.tl.write(self.cmd_port, dw0)
        await self.tl.write(self.cmd_port, dw1)

    async def write_data(self, payload):
        for word in pack(payload):
            await self.tl.write(self.data_port, word)

    async def read_data(self, length):
        words = [await self.tl.read(self.data_port) for _ in range((length + 3) // 4)]
        return unpack(words, length)

    async def levels(self):
        """(commands free, responses, RX DWORDs, TX DWORDs free)."""
        q = await self.tl.read(self.reg.QUEUE_STATUS_LEVEL)
        d = await self.tl.read(self.reg.DATA_BUFFER_STATUS_LEVEL)
        return q & 0xFF, (q >> 8) & 0xFF, (d >> 8) & 0xFF, d & 0xFF

    async def wait_responses(self, count, attempts=500):
        # About 30 us of polling: well above one short SDR transfer and well
        # below the 500 us test timeout, so a missing response is reported here.
        for _ in range(attempts):
            level = (await self.tl.read(self.reg.QUEUE_STATUS_LEVEL) >> 8) & 0xFF
            if level >= count:
                return level
        raise AssertionError(f"Response timeout: {level} of {count} responses after "
                             f"{attempts} polls")

    async def pop_response(self):
        return Response.decode(await self.tl.read(self.resp_port))

    async def poll(self, address, mask, expected, attempts=2000):
        for _ in range(attempts):
            value = await self.tl.read(address)
            if value & mask == expected:
                return value
        raise AssertionError(
            f"Poll timeout at {address:#x}: {value:#x}, expected {expected:#x}/{mask:#x}")

    async def recover_after_error(self):
        """Driver recovery after an error response (HCI 6.13, 7.4.2).

        HC_CONTROL.RESUME reads back the halted state. Software resumes.
        """
        control = await self.tl.read(self.reg.HC_CONTROL)
        halted = bool(control & RESUME)
        if halted:
            # Preserve the driver's bus configuration, including legacy I2C mode.
            value = BUS_ENABLE | RESUME | (control & HC_CONFIG)
            await self.tl.write(self.reg.HC_CONTROL, value)
            await self.poll(self.reg.HC_CONTROL, RESUME, 0)
        return halted
