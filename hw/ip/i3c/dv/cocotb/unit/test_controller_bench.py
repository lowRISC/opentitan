# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Unit tests for the bus checker, HCI encoding and response ledger."""
from types import SimpleNamespace
import unittest

import hci
from hci import Ledger, Response, regular_command
from monitor import Bit, Cond, Expect, check_frames, decode, odd_parity_tbit

ADDR = 0x1B


def ctrl_od(value):
    """Controller open-drain bit: drives 0, releases 1."""
    return Bit(value, dut_en=int(not value), dut_o=0, peer=1)


def ctrl_pp(value):
    return Bit(value, dut_en=1, dut_o=value, peer=1)


def peer(value):
    return Bit(value, dut_en=0, dut_o=0, peer=value)


def byte_bits(byte, make):
    return [make((byte >> (7 - i)) & 1) for i in range(8)]


def frame(address, rnw, data=b"", *, ack=True, tbits=None, start="S", end="P",
          parity=odd_parity_tbit):
    events = [Cond(start)] + byte_bits(address << 1 | rnw, ctrl_od)
    events.append(peer(0 if ack else 1))
    if ack:
        if tbits is None:
            tbits = ([1] * (len(data) - 1) + [0]) if rnw else [parity(b) for b in data]
        for b, t in zip(data, tbits):
            make = peer if rnw else ctrl_pp
            events += byte_bits(b, make) + [make(t)]
    if end:
        events.append(Cond(end))
    return events


WRITE = bytes.fromhex("0123456789abcdef55aafe")
READ = bytes.fromhex("fedcba98")


class MonitorGoodTest(unittest.TestCase):
    def check(self, events, expected):
        frames, open_ = decode(events)
        self.assertFalse(open_)
        check_frames(frames, expected)
        return frames

    def test_write_read_nack(self):
        events = (frame(ADDR, 0, WRITE) + frame(ADDR, 1, READ)
                  + frame(0x2B, 1, ack=False))
        frames = self.check(events, [Expect(ADDR, False, data=WRITE),
                                     Expect(ADDR, True, data=READ),
                                     Expect(0x2B, True, ack=False)])
        self.assertEqual(frames[1].tbits, [1, 1, 1, 0])

    def test_repeated_start(self):
        events = frame(ADDR, 0, b"\x01", end=None) + frame(ADDR, 1, b"\x02", start="Sr")
        self.check(events, [Expect(ADDR, False, data=b"\x01", end="Sr"),
                            Expect(ADDR, True, data=b"\x02", start="Sr")])

    def test_sr_then_stop_after_nack(self):
        events = frame(0x2B, 0, ack=False, end="Sr") + [Cond("P")]
        self.check(events, [Expect(0x2B, False, ack=False)])

    def test_read_abort(self):
        # Controller pulls SDA during the T-bit: the sample is discarded.
        events = frame(ADDR, 1, b"\xaa", tbits=[1], end=None)
        events += byte_bits(0x55, peer) + [Cond("Sr"), Cond("P")]
        frames, open_ = decode(events)
        self.assertFalse(open_)
        self.assertEqual(frames[0].errors, [])
        self.assertTrue(frames[0].aborted)
        with self.assertRaisesRegex(AssertionError, "T-bits|abort"):
            check_frames(frames, [Expect(ADDR, True, data=b"\xaa\x55")])


class MonitorFaultTest(unittest.TestCase):
    """Each corrupt trace must fail for its own reason."""

    def fails(self, events, expected, reason):
        frames, open_ = decode(events)
        with self.assertRaisesRegex(AssertionError, reason):
            assert not open_, f"framing: open {[f.summary() for f in frames]}"
            check_frames(frames, expected)

    def test_parity(self):
        bad = [1 - odd_parity_tbit(WRITE[0])] + [odd_parity_tbit(b) for b in WRITE[1:]]
        self.fails(frame(ADDR, 0, WRITE, tbits=bad), [Expect(ADDR, False, data=WRITE)],
                   r"parity: byte 0")

    def test_parity_every_value(self):
        for byte in range(256):
            self.assertEqual((bin(byte).count("1") + odd_parity_tbit(byte)) % 2, 1)

    def test_read_tbit_never_ends(self):
        self.fails(frame(ADDR, 1, READ, tbits=[1, 1, 1, 1]), [Expect(ADDR, True, data=READ)],
                   r"T=1 without")

    def test_read_data_after_tbit_zero(self):
        self.fails(frame(ADDR, 1, READ, tbits=[1, 0, 1, 0]), [Expect(ADDR, True, data=READ)],
                   r"after T=0")

    def test_dropped_and_extra_bytes(self):
        self.fails(frame(ADDR, 0, WRITE[:-1]), [Expect(ADDR, False, data=WRITE)], "payload")
        self.fails(frame(ADDR, 0, WRITE + b"\x00"), [Expect(ADDR, False, data=WRITE)],
                   "payload")
        self.fails(frame(ADDR, 1, READ[:-1]), [Expect(ADDR, True, data=READ)], "payload")

    def test_missing_and_extra_frames(self):
        good = frame(ADDR, 0, b"\x01")
        self.fails(good, [Expect(ADDR, False, data=b"\x01")] * 2, "frame count")
        self.fails(good + good, [Expect(ADDR, False, data=b"\x01")], "frame count")

    def test_ack_nack_address_direction(self):
        self.fails(frame(ADDR, 0, ack=False), [Expect(ADDR, False)], "expected ACK")
        self.fails(frame(ADDR, 0), [Expect(ADDR, False, ack=False)], "expected NACK")
        self.fails(frame(0x2B, 0), [Expect(ADDR, False)], "address")
        self.fails(frame(ADDR, 1, READ), [Expect(ADDR, False, data=READ)], "address")

    def test_missing_stop(self):
        self.fails(frame(ADDR, 0, b"\x01", end=None), [Expect(ADDR, False, data=b"\x01")],
                   "framing")
        _, open_ = decode(frame(ADDR, 0, b"\x01", end=None))
        self.assertTrue(open_)

    def test_trailing_bits(self):
        events = frame(ADDR, 0, b"\x01", end=None) + byte_bits(0x02, ctrl_pp)[:5] + [Cond("P")]
        self.fails(events, [Expect(ADDR, False, data=b"\x01")], "trailing bits")

    def test_bits_after_nack(self):
        events = frame(ADDR, 0, ack=False, end=None) + byte_bits(0x02, ctrl_pp) + [Cond("P")]
        self.fails(events, [Expect(ADDR, False, ack=False)], "after NACK")

    def test_condition_errors(self):
        self.fails([Cond("P")], [], "STOP without START")
        self.fails(frame(ADDR, 0)[:-1] + frame(ADDR, 0), [Expect(ADDR, False)] * 2,
                   "START while bus active")
        self.fails([ctrl_pp(1)], [], "outside START")
        self.fails(frame(ADDR, 0)[:5] + [Cond("X", 7.0, "SDA changed as SCL rose")]
                   + frame(ADDR, 0)[5:], [Expect(ADDR, False)], "sampling")
        self.fails([Cond("S"), Cond("P")], [], "header")

    def test_read_handoff(self):
        events = frame(ADDR, 1, READ)
        events[-2] = Bit(0, dut_en=1, dut_o=0, peer=0)
        check_frames(decode(events)[0], [Expect(ADDR, True, data=READ)])
        events[-2] = Bit(0, dut_en=1, dut_o=0, peer=1)
        self.fails(events, [Expect(ADDR, True, data=READ)], "DUT drives SDA")

    def test_direction(self):
        events = frame(ADDR, 0, b"\x01")
        events[3] = Bit(0, dut_en=1, dut_o=0, peer=0)     # peer drives an address bit
        self.fails(events, [Expect(ADDR, False, data=b"\x01")], "peer pulls SDA")
        events = frame(ADDR, 0, b"\x01")
        events[9] = Bit(0, dut_en=1, dut_o=1, peer=0)     # DUT drives during ACK
        self.fails(events, [Expect(ADDR, False, data=b"\x01")], "DUT drives SDA")
        events = frame(ADDR, 1, b"\x00")
        events[10] = Bit(0, dut_en=1, dut_o=0, peer=1)    # DUT drives read data
        self.fails(events, [Expect(ADDR, True, data=b"\x00")], "DUT drives SDA")
        events = frame(ADDR, 0, b"\x00")
        events[10] = Bit(0, dut_en=0, dut_o=0, peer=1)    # low with no driver
        self.fails(events, [Expect(ADDR, False, data=b"\x00")], "does not drive")


class HciEncodingTest(unittest.TestCase):
    def test_reference_vectors(self):
        # TCRI 1.0 Tables 9 and 11. TOC + WROC, optional RNW, TID 5 in [6:3],
        # DAT index in [20:16], byte count 16 in the high half of DWORD1.
        self.assertEqual(regular_command(5, 0, read=False, length=0x10), (0xC0000028, 0x00100000))
        self.assertEqual(regular_command(5, 0, read=True, length=0x10), (0xE0000028, 0x00100000))
        self.assertEqual(regular_command(5, 3, read=True, length=0x10)[0], 0xE0030028)
        self.assertEqual(Response.decode(0x05000010), Response(0, 5, 0x10))
        self.assertEqual(hci.dat_entry(0x1B), (0x009B0000, 0))
        self.assertEqual(hci.dat_entry(0x3B), (0x003B0000, 0))

    def test_dat_retry_count(self):
        # HCI 1.2 Table 130. Odd address parity is independent of bits 30:29.
        for count, expected in enumerate((0x009B0000, 0x209B0000, 0x409B0000, 0x609B0000)):
            self.assertEqual(hci.dat_entry(0x1B, count), (expected, 0))
        for count in (-1, 4):
            with self.assertRaises(ValueError):
                hci.dat_entry(0x1B, count)

    def test_ibi_status_pio(self):
        for length in (0, 1):
            word = 0x01003700 | length
            for bit in range(32):
                changed = word ^ (1 << bit)
                if 16 <= bit < 24:
                    hci.check_pio_ibi_status(changed, 0x1b, length)
                else:
                    with self.assertRaisesRegex(AssertionError, "PIO IBI status"):
                        hci.check_pio_ibi_status(changed, 0x1b, length)

    def test_immediate(self):
        self.assertEqual(hci.immediate_write(1, 0, b"abcd", wroc=True),
                         (0xC2000009, 0x64636261))
        for bad in (b"", b"12345"):
            with self.assertRaises(ValueError):
                hci.immediate_write(1, 0, bad, wroc=True)

    def test_fields(self):
        dw0, dw1 = regular_command(0xF, 0x1F, read=False, length=0xFFFF, toc=False, wroc=False)
        self.assertEqual(dw0, 0x1F << 16 | 0xF << 3)
        self.assertEqual(dw1, 0xFFFF0000)
        self.assertEqual(Response.decode(0x5A00_0003), Response(5, 0xA, 3))
        with self.assertRaisesRegex(AssertionError, "reserved"):
            Response.decode(0x00010000)
        for bad in ((16, 0, 1), (0, 32, 1), (0, 0, 1 << 16)):
            with self.assertRaises(ValueError):
                regular_command(bad[0], bad[1], read=False, length=bad[2])
        with self.assertRaises(ValueError):
            hci.parity_addr(0x80)

    def test_parity_addr_odd(self):
        for a in range(128):
            self.assertEqual(bin(hci.parity_addr(a)).count("1") % 2, 1)
            self.assertEqual(hci.parity_addr(a) & 0x7F, a)

    def test_pack_little_endian(self):
        self.assertEqual(hci.pack(b"\x01\x02\x03\x04\x05"), [0x04030201, 0x05])
        for n in range(0, 9):
            data = bytes(range(1, n + 1))
            self.assertEqual(hci.unpack(hci.pack(data), n), data)

    def test_buffer_config_matches_guide(self):
        # Reset defaults from registers.md except the halved TX buffer.
        cfg = hci.BUFFER_CONFIG
        self.assertEqual(cfg["CTRL_RXBUF_CONFIG"], 0x60FF0080)
        self.assertEqual(cfg["COMMAND_QUEUE_CONFIG"], 0x1011F100)
        self.assertEqual(cfg["RESPONSE_QUEUE_CONFIG"], 0x1012F120)
        self.assertEqual(cfg["CTRL_TXBUF_CONFIG"], 0x503F0000)
        self.assertEqual(2 ** ((cfg["CTRL_TXBUF_CONFIG"] >> 28) + 1), hci.TX_WORDS)


class LedgerTest(unittest.TestCase):
    def ledger(self):
        led = Ledger()
        led.expect(1)
        led.expect(2, hci.ERR_NACK, 0)
        return led

    def test_exact(self):
        led = self.ledger()
        led.check(Response(0, 1, 0))
        led.check(Response(5, 2, 0))
        led.done()

    def test_faults(self):
        cases = [
            ([Response(0, 2, 0)], "TID"),                      # out of order
            ([Response(5, 1, 0)], "status"),                   # wrong status
            ([Response(0, 1, 3)], "DATA_LENGTH"),              # wrong length
            ([Response(0, 1, 0), Response(5, 2, 0), Response(5, 2, 0)], "duplicate"),
        ]
        for responses, reason in cases:
            with self.subTest(reason=reason):
                led = self.ledger()
                with self.assertRaisesRegex(AssertionError, reason):
                    for r in responses:
                        led.check(r)
        led = self.ledger()
        led.check(Response(0, 1, 0))
        with self.assertRaisesRegex(AssertionError, "Missing"):
            led.done()


class RecoveryTest(unittest.IsolatedAsyncioTestCase):
    async def recover(self, control):
        writes = []
        state = {"control": control}

        async def read(address):
            return state["control"]

        async def write(address, value):
            writes.append((address, value))
            state["control"] = hci.BUS_ENABLE  # resumed

        reg = SimpleNamespace(HCI_VERSION=0x180, HC_CONTROL=0x184)
        driver = hci.Hci(SimpleNamespace(read=read, write=write), reg)
        return await driver.recover_after_error(), writes

    async def test_recover(self):
        for config in (0, hci.IBA_INCLUDE, hci.I2C_DEV_PRESENT, 0x1189):
            with self.subTest(config=config):
                value = hci.BUS_ENABLE | hci.RESUME | config
                halted, writes = await self.recover(value | hci.MODE_SELECTOR)
                self.assertTrue(halted)
                self.assertEqual(writes, [(0x184, value)])
        halted, writes = await self.recover(hci.BUS_ENABLE)
        self.assertFalse(halted)
        self.assertEqual(writes, [], "RESUME written while not halted")
