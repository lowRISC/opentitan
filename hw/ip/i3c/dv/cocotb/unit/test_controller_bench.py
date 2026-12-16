# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Controller bench unit tests: bus checker, HCI encoding, response ledger and
fault verdicts. Run with make check. No simulator required."""
import os
from types import SimpleNamespace
import unittest
from unittest import mock

import faults
import hci
from hci import Ledger, Response, regular_command
from monitor import Bit, Cond, Expect, check_frames, decode, odd_parity_tbit
from run import FAULTS, fault_selection, fault_verdict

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


# Assertion messages of the deliberate faults in a campaign against the RTL.
SIGNATURES = {
    "rec_nack_len": "Response DATA_LENGTH 0 != expected 1 (TID 2)",
    "rec_nack_rx": "RX DWORDs after read NACK 0 != expected 1",
    "x_halt_nack": "frame 1 [Sr 0x2b/W NACK  T=[] P]: expected ACK",
    "x_halt_reset_resume": "HC_CONTROL after reset 0x40 != 0x40000040",
    "x_wroc": "Response TID 2 != expected 1",
    "x_short_full": "Response DATA_LENGTH 8 != expected 5 (TID 9)",
    "x_pad": "frame 1 [Sr 0x1b/W ACK e1e2e3 T=[1, 1, 0] P]: payload != e1e2e300",
    "x_rs_stop": "frame 1 [Sr 0x1b/W ACK deadbeef T=[1, 0, 1, 0] Sr]: framing Sr..P",
    "x_peer_ack": "Response status 0x0 != expected 0x5 (TID 1)",
    "rec_wroc_follow": "Response TID 4 != expected 3",
    "x_resp_order": "frame 33 [Sr 0x1b/W ACK 50 T=[1] P]: payload != 51b4",
    "x_reset_queue": "QUEUE_STATUS_LEVEL after reset 0x10 != 0x110",
    "x_hciq_set": "BUFFER_STATUS 0x80000000 after empty response read != 0x0",
    "chk_frame_count": (
        "Bus frame count 8 != expected 6 [S 0x7e/W ACK  T=[] Sr; Sr 0x2b/W NACK  T=[] P; "
        "S 0x7e/W ACK  T=[] Sr; Sr 0x1b/W NACK  T=[] P; S 0x7e/W ACK  T=[] Sr; "
        "Sr 0x1b/R ACK 6b656570 T=[1, 1, 1, 0] P; S 0x7e/W ACK  T=[] Sr; "
        "Sr 0x1b/W ACK a5a55a5a01020304 T=[1, 1, 1, 1, 0, 0, 1, 0] P]"),
    "chk_parity": (
        "Bus checker errors: ['frame 1: parity: byte 0 0x01 T=0', "
        "'frame 1: parity: byte 1 0x23 T=0', 'frame 1: parity: byte 2 0x45 T=0', "
        "'frame 1: parity: byte 3 0x67 T=0', 'frame 1: parity: byte 4 0x89 T=0', "
        "'frame 1: parity: byte 5 0xab T=0', 'frame 1: parity: byte 6 0xcd T=0', "
        "'frame 1: parity: byte 7 0xef T=0', 'frame 1: parity: byte 8 0x55 T=1', "
        "'frame 1: parity: byte 9 0xaa T=1', 'frame 1: parity: byte 10 0xfe T=0', "
        "'frame 3: parity: byte 0 0x96 T=1'] [S 0x7e/W ACK  T=[] Sr; "
        "Sr 0x1b/W ACK 0123456789abcdef55aafe T=[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0] P; "
        "S 0x7e/W ACK  T=[] Sr; Sr 0x1b/W ACK 96 T=[1] P]"),
    "chk_payload": (
        "frame 1 [Sr 0x1b/W ACK 0123456789abcdef55aafe T=[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0] P]: "
        "payload != fe23456789abcdef55aafe"),
    "chk_tbit": (
        "frame 1 [Sr 0x1b/R ACK fedcba9876543210aa5501 T=[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] P]: "
        "read T-bits [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] != [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]"),
    "chk_tid": "Response TID 3 != expected 4",
    "peer_corrupt": "Read data 01dcba9876543210aa5501 != expected fedcba9876543210aa5501",
    "peer_nack": "Response status 0x5 != expected 0x0 (TID 1)",
    "peer_short": "Response DATA_LENGTH 10 != expected 11 (TID 3)",
}
SHORT_INJECTED = "Fault peer_short: peer holds 10 of 11 bytes for TID 3"


def campaign_log(message, injected=SHORT_INJECTED):
    """Simulation log excerpt: an injection report, then the failing assertion."""
    return (f"  2000.00ns INFO     cocotb.i3c_smoke                   {injected}\n"
            f"  9000.00ns INFO     cocotb.regression                  ctrl_sdr_read failed\n"
            f"                                                        AssertionError: {message}\n")


class FaultVerdictTest(unittest.TestCase):
    def result(self, status="fail", failures=1, skipped=0, missing=(), unexpected=()):
        return {"status": status, "failures": failures, "skipped": skipped,
                "missing": list(missing), "unexpected": list(unexpected)}

    def detected(self, fault, message, **kw):
        return fault_verdict(fault, self.result(), campaign_log(message, **kw))

    def test_registry(self):
        for name, (kind, test, _) in FAULTS.items():
            self.assertIn(kind, ("checker", "protocol", "runner"))
            suite, selected = fault_selection(name)
            self.assertTrue(suite == "ctrl_basic" or selected == test)
        with mock.patch.dict(os.environ, {"I3C_FAULT": "bogus"}):
            with self.assertRaises(ValueError):
                faults.active("skip")

    def test_checker_reason(self):
        log = campaign_log(SIGNATURES["chk_tid"])
        self.assertTrue(fault_verdict("chk_tid", self.result(), log))
        self.assertFalse(fault_verdict("chk_tid", self.result(status="pass", failures=0), log))
        self.assertFalse(fault_verdict("chk_tid", self.result(failures=2), log))
        self.assertFalse(fault_verdict("chk_tid", self.result(skipped=1), log))
        self.assertFalse(fault_verdict("chk_tid", self.result(missing=["x"]), log))

    def test_campaign_signatures(self):
        """Each fault is detected by its own message only, and never with a timeout."""
        timeout = "Response timeout: 0 of 1 responses after 500 polls"
        self.assertEqual(sorted(SIGNATURES), sorted(n for n, f in FAULTS.items()
                                                    if f[0] != "runner"))
        for name, message in SIGNATURES.items():
            with self.subTest(name=name):
                self.assertTrue(self.detected(name, message))
                log = campaign_log(message)
                self.assertFalse(fault_verdict(name, self.result(), log + "AssertionError: x\n"))
                self.assertFalse(fault_verdict(name, self.result(), log + "SimTimeoutError\n"))
                self.assertFalse(fault_verdict(name, self.result(),
                                               log.replace("AssertionError: ", "")))
                self.assertFalse(self.detected(name, message + " extra"))
                self.assertFalse(self.detected(name, timeout))
                self.assertFalse(self.detected(name, ""))
                for other, unrelated in SIGNATURES.items():
                    if other != name:
                        self.assertFalse(self.detected(name, unrelated), other)

    def test_reversed_and_other_transfers(self):
        ends, starts = "[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]", "[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]"
        wrong = {
            "chk_tid": ["Response TID 4 != expected 3", "Response TID 4 != expected 5"],
            "peer_nack": ["Response status 0x0 != expected 0x5 (TID 1)",
                          "Response status 0x5 != expected 0x0 (TID 2)",
                          "frame 1 [Sr 0x1b/W NACK  T=[] P]: expected ACK"],
            "peer_short": ["Response DATA_LENGTH 11 != expected 10 (TID 3)",
                           "Response DATA_LENGTH 0 != expected 1 (TID 4)"],
            "peer_corrupt": ["Read data fedcba9876543210aa5501 != expected "
                             "01dcba9876543210aa5501"],
            "chk_frame_count": [SIGNATURES["chk_frame_count"].replace("8 != expected 6",
                                                                      "6 != expected 8")],
            "chk_payload": ["frame 1 [Sr 0x1b/W ACK fe23456789abcdef55aafe T=[0, 0, 0, 0, 0, 0, "
                            "0, 0, 1, 1, 0] P]: payload != 0123456789abcdef55aafe",
                            "frame 3 [Sr 0x1b/W ACK 96 T=[1] P]: payload != 69"],
            "chk_tbit": [SIGNATURES["chk_tbit"].replace(f"T-bits {ends} != {starts}",
                                                        f"T-bits {starts} != {ends}")],
            "chk_parity": ["Bus checker errors: ['frame 1: parity: byte 0 0x01 T=0', 'frame 1: "
                           "byte 1 bit 0: peer pulls SDA low during a Controller-driven bit'] [..]",
                           "Bus checker errors: ['frame 3: parity: byte 0 0x96 T=1'] [..]"],
        }
        for name, messages in wrong.items():
            for message in messages:
                with self.subTest(name=name, message=message[:40]):
                    self.assertFalse(self.detected(name, message))

    def test_extra_wrong_transfers(self):
        """Reversed operands, another transaction, frame, status or TID are not detection."""
        order = SIGNATURES["x_resp_order"]
        halt = SIGNATURES["x_halt_nack"]
        wrong = {
            "x_halt_nack": [halt.replace(" 0x2b/W ", " 0x1b/W "),
                            halt.replace("frame 1 ", "frame 3 ")],
            "x_halt_reset_resume": ["HC_CONTROL after reset 0x40000040 != 0x40"],
            "rec_nack_len": ["Response DATA_LENGTH 0 != expected 1 (TID 1)",
                             "Response DATA_LENGTH 0 != expected 1 (TID 3)",
                             "Response DATA_LENGTH 1 != expected 0 (TID 2)"],
            "rec_nack_rx": ["RX DWORDs after read NACK 1 != expected 0"],
            "x_short_full": ["Response DATA_LENGTH 5 != expected 8 (TID 9)",
                             "Response DATA_LENGTH 8 != expected 5 (TID 8)",
                             "Response DATA_LENGTH 8 != expected 5 (TID 10)"],
            "x_resp_order": [order.replace("frame 33 ", "frame 32 "),
                             order.replace("frame 33 ", "frame 34 "),
                             order.replace("ACK 50 ", "ACK 51 ")],
            "x_peer_ack": ["Response status 0x0 != expected 0x4 (TID 1)",
                           "Response status 0x1 != expected 0x5 (TID 1)",
                           "Response status 0x0 != expected 0x5 (TID 2)"],
        }
        for name, messages in wrong.items():
            for message in messages:
                with self.subTest(name=name, message=message):
                    self.assertNotEqual(message, SIGNATURES[name])
                    self.assertFalse(self.detected(name, message))

    def test_peer_short_injection(self):
        message = SIGNATURES["peer_short"]
        self.assertTrue(self.detected("peer_short", message))
        late = campaign_log(message, injected="") + SHORT_INJECTED + "\n"
        self.assertFalse(fault_verdict("peer_short", self.result(), late))
        for injected in ("", "Fault peer_short: peer holds 11 of 11 bytes for TID 3",
                         "Fault peer_short: peer holds 9 of 11 bytes for TID 3",
                         "Fault peer_short: peer holds 0 of 1 bytes for TID 4"):
            with self.subTest(injected=injected):
                self.assertFalse(self.detected("peer_short", message, injected=injected))

    def test_runner_faults(self):
        skipped = self.result(failures=0, skipped=1)
        skipped["skipped_tests"] = ["test_controller.ctrl_sdr_read"]
        self.assertFalse(fault_verdict("skip", skipped, ""))
        skipped["skipped_tests"] = ["test_controller.ctrl_sdr_write"]
        self.assertTrue(fault_verdict("skip", skipped, ""))
        self.assertFalse(fault_verdict("skip", self.result(status="pass", failures=0), ""))
        missing = self.result(failures=0, missing=["test_controller.ctrl_resp_interrupt"])
        self.assertTrue(fault_verdict("missing", missing, ""))
        self.assertFalse(fault_verdict("missing", self.result(failures=0), ""))
        self.assertFalse(fault_verdict(
            "missing", self.result(failures=0, missing=["test_controller.ctrl_sdr_read"]), ""))
