# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""BusMonitor edge sampling on synthetic pin vectors. No simulator required."""
from dataclasses import replace
from types import SimpleNamespace
import unittest

from monitor import BusMonitor, Cond, Expect, Lines, Sampler, check_frames, decode, odd_parity_tbit

ADDR = 0x1B
OWNER = frozenset({0})


class Bus:
    """Settled pins per timestep, DUT as Controller. Each bit ends with SCL low."""

    def __init__(self, peers=1):
        self.peers = peers
        self.steps = [self.pins(1, 1)]

    def pins(self, scl, sda, dut=None, pull=(), **kw):
        """dut: DUT SDA level, None when released. pull: peers pulling SDA low."""
        kw.setdefault("dut_scl_o", scl)
        drives = tuple(int(i not in pull) for i in range(self.peers))
        return Lines(scl, sda, drives, int(dut is not None), dut or 0, **kw)

    def add(self, *steps):
        self.steps += steps
        return self

    def start(self):
        return self.add(self.pins(1, 0, dut=0), self.pins(0, 0, dut=0))

    def restart(self):
        return self.add(self.pins(0, 1, dut=1), self.pins(1, 1, dut=1),
                        self.pins(1, 0, dut=0), self.pins(0, 0, dut=0))

    def stop(self):
        return self.add(self.pins(0, 0, dut=0), self.pins(1, 0, dut=0), self.pins(1, 1))

    def ctrl(self, *values):
        for v in values:
            self.add(*(self.pins(scl, v, dut=v) for scl in (0, 1, 0)))
        return self

    def peer(self, *values, by=(0,)):
        for v in values:
            self.add(*(self.pins(scl, v, pull=() if v else by) for scl in (0, 1, 0)))
        return self

    def byte(self, value, by=None):
        bits = [value >> (7 - i) & 1 for i in range(8)]
        return self.ctrl(*bits) if by is None else self.peer(*bits, by=by)

    def header(self, rnw, ack=True, by=(0,), restart=False):
        (self.restart() if restart else self.start()).byte(ADDR << 1 | rnw)
        return self.peer(0 if ack else 1, by=by)

    def write(self, data, **kw):
        self.header(0, **kw)
        for b in data:
            self.byte(b).ctrl(odd_parity_tbit(b))
        return self

    def read(self, data, final=None, **kw):
        """Final T=0 ends with SCL high. Default: the DUT takes SDA over late."""
        self.header(1, **kw)
        for b in data[:-1]:
            self.byte(b, by=(0,)).peer(1)
        self.byte(data[-1], by=(0,))
        return self.add(*(final or self.handoff()))

    def handoff(self):
        return [self.pins(0, 0, pull=(0,)), self.pins(1, 0, pull=(0,)),
                self.pins(1, 0, dut=0, pull=(0,)), self.pins(1, 0, dut=0)]

    def run(self):
        sampler = Sampler()
        for t, lines in enumerate(self.steps):
            sampler.sample(float(t), lines)
        return sampler


def notes(sampler):
    return [e.note for e in sampler.events if isinstance(e, Cond) and e.kind == "X"]


def kinds(sampler):
    return [e.kind for e in sampler.events if isinstance(e, Cond)]


WRITE = bytes.fromhex("01a5fe")
READ = bytes.fromhex("5a0f")


class SamplerGoodTest(unittest.TestCase):
    def frames(self, bus, expected):
        sampler = bus.run()
        self.assertFalse(sampler.active)
        frames, open_ = decode(sampler.events)
        self.assertFalse(open_)
        check_frames(frames, expected)
        return frames

    def test_write_restart_read(self):
        bus = Bus().write(WRITE).read(READ, restart=True).stop()
        self.frames(bus, [Expect(ADDR, False, data=WRITE, end="Sr", owners=OWNER),
                          Expect(ADDR, True, data=READ, start="Sr", owners=OWNER)])

    def test_condition_drops_its_pulse(self):
        # The STOP pulse is sampled at its rise and must not become a bit.
        sampler = Bus().write(b"\x01").stop().run()
        self.assertEqual(sum(not isinstance(e, Cond) for e in sampler.events), 18)
        self.assertEqual(kinds(sampler), ["S", "P"])

    def test_final_tbit_handoffs(self):
        bus = Bus()
        low = bus.pins(0, 0, pull=(0,))
        rise = bus.pins(1, 0, pull=(0,))
        both = bus.pins(1, 0, dut=0, pull=(0,))
        cases = {
            "target holds to SCL fall": [low, rise],
            "DUT already holds": [bus.pins(0, 0, dut=0, pull=(0,)), both],
            "DUT takes over late": bus.handoff(),
            "released DUT with o=1 takes over": [low, replace(rise, dut_sda_o=1), both],
        }
        for name, final in cases.items():
            with self.subTest(name):
                self.frames(Bus().read(READ, final=final).stop(),
                            [Expect(ADDR, True, data=READ, owners=OWNER)])

    def test_read_abort(self):
        bus = Bus().header(1).byte(0xa5, by=(0,)).peer(1).byte(0x5a, by=(0,))
        bus.add(bus.pins(0, 1), bus.pins(1, 1), bus.pins(1, 0, dut=0), bus.pins(1, 1))
        frames, open_ = decode(bus.run().events)
        self.assertFalse(open_)
        self.assertEqual([(f.errors, f.aborted, bytes(f.data)) for f in frames],
                         [([], True, b"\xa5\x5a")])

    def test_monitor_reads_pins(self):
        pins = "bus_scl bus_sda ctrl_sda peer2_sda dut_sda_en_o dut_sda_o dut_scl_en_o " \
               "dut_scl_o ctrl_scl".split()
        dut = SimpleNamespace(**{p: SimpleNamespace(value=i) for i, p in enumerate(pins, 2)})
        self.assertEqual(BusMonitor(dut).drives, (dut.ctrl_sda,))
        monitor = BusMonitor(dut, drives=(dut.ctrl_sda, dut.peer2_sda))
        self.assertEqual((monitor.events, monitor.active), ([], False))
        self.assertEqual(monitor._lines(), Lines(2, 3, (4, 5), 6, 7, 8, 9, 10))


class SamplerFaultTest(unittest.TestCase):
    """Each corrupt vector must fail for its own reason."""

    def fails(self, bus, expected, reason):
        frames, _ = decode(bus.run().events)
        with self.assertRaisesRegex(AssertionError, reason):
            check_frames(frames, expected)

    def test_busy_start(self):
        for lines in (Lines(0, 1), Lines(1, 0)):
            sampler = Sampler()
            sampler.sample(0.0, lines)
            self.assertEqual(notes(sampler), ["monitor started on a busy bus"])
        self.assertEqual(Bus().run().events, [])

    def test_missed_start(self):
        bus = Bus()
        bus.add(bus.pins(0, 0, dut=0))  # SDA falls with SCL: no START
        bus.byte(ADDR << 1).peer(0).stop()
        sampler = bus.run()
        # The first falling edge and all nine clocks occur outside a frame.
        self.assertEqual(kinds(sampler), ["X"] * 10 + ["P"])
        self.assertEqual(notes(sampler), ["SCL fell while bus idle"] * 10)
        self.fails(bus, [Expect(ADDR, False)], "SCL fell while bus idle.*outside START")

    def test_stray_clock_before_start(self):
        bus = Bus()
        bus.add(bus.pins(0, 1), bus.pins(1, 1))  # the START drops this pulse's sample
        self.fails(bus.write(b"\x01").stop(), [Expect(ADDR, False, data=b"\x01")],
                   "SCL fell while bus idle")

    def test_missed_restart(self):
        bus = Bus().write(b"\x01")
        bus.add(bus.pins(0, 1, dut=1), bus.pins(1, 0, dut=0))  # SDA falls as SCL rises
        sampler = bus.run()
        self.assertEqual(kinds(sampler), ["S", "X"])
        self.assertEqual(notes(sampler), ["SDA changed as SCL rose"])

    def test_missed_stop(self):
        for name, tail in (("with SCL fall", [(0, 0, 0), (1, 0, 0), (0, 1, None), (1, 1, None)]),
                           ("with SCL rise", [(0, 0, 0), (1, 1, None)])):
            with self.subTest(name):
                bus = Bus().write(b"\x01")
                bus.add(*(bus.pins(*step) for step in tail))
                sampler = bus.run()
                self.assertTrue(sampler.active)
                self.assertNotIn("P", kinds(sampler))
                frames, open_ = decode(sampler.events)
                self.assertTrue(open_)
                self.fails(bus, [Expect(ADDR, False, data=b"\x01")], "no STOP")

    def test_scl_fall_owner(self):
        bus = Bus()
        self.assertEqual(notes(bus.start().run()), [])
        for kw in ({"dut_scl_en": 0}, {"dut_scl_o": 1}, {"ctrl_scl": 0}):
            with self.subTest(**kw):
                bus = Bus()
                bus.add(bus.pins(1, 0, dut=0), bus.pins(0, 0, dut=0, **kw))
                self.assertIn("SCL falling edge not driven by controller", notes(bus.run()))

    def test_external_scl(self):
        bus = Bus().start()
        held = bus.pins(0, 0, dut=0, ctrl_scl=0)
        bus.add(held, held, bus.pins(0, 0, dut=0))
        self.assertEqual(notes(bus.run()), ["External target driving SCL"])

    def test_wrong_scl_owner_before_stop(self):
        # A read abort ends with Sr then P. Another SCL owner pulsing SCL in between adds
        # no bits, so the empty Sr is merged into the read and must pass on its errors.
        wrong = ["External target driving SCL", "SCL falling edge not driven by controller"]
        for pulse in (False, True):
            with self.subTest(pulse=pulse):
                bus = Bus().header(1).byte(0xa5, by=(0,)).peer(1).byte(0x5a, by=(0,))
                bus.add(bus.pins(0, 1), bus.pins(1, 1), bus.pins(1, 0, dut=0))
                if pulse:
                    bus.add(bus.pins(0, 0, dut=0, ctrl_scl=0, dut_scl_o=1), bus.pins(1, 0, dut=0))
                sampler = bus.add(bus.pins(1, 1)).run()
                self.assertEqual(notes(sampler), wrong if pulse else [])
                self.assertEqual([k for k in kinds(sampler) if k != "X"], ["S", "Sr", "P"])
                frames, open_ = decode(sampler.events)
                self.assertFalse(open_)
                self.assertEqual([(f.start, f.end, f.aborted, bytes(f.data)) for f in frames],
                                 [("S", "P", True, b"\xa5\x5a")])
                self.assertEqual([e.split(" at ")[0] for e in frames[0].errors],
                                 [f"sampling: {note}" for note in wrong] if pulse else [])
        with self.assertRaisesRegex(AssertionError, "Bus checker errors: .*External target"):
            check_frames(frames, [Expect(ADDR, True, data=b"\xa5\x5a")])

    def test_unmonitored_driver(self):
        bus = Bus().start().byte(ADDR << 1)
        bus.add(*(bus.pins(scl, 0) for scl in (0, 1, 0))).stop()  # ACK from nowhere
        self.fails(bus, [Expect(ADDR, False)],
                   "SDA 0 at SCL rise but monitored drives resolve to 1")
        bus = Bus().start()
        bus.add(*(bus.pins(scl, 1, pull=(0,)) for scl in (0, 1, 0)))
        self.assertEqual(notes(bus.run()), ["SDA 1 at SCL rise but monitored drives resolve to 0"])

    def test_ack_owner(self):
        for by, reason in (((1,), r"ACK pulled low by peers \[1\]"),
                           ((0, 1), r"ACK pulled low by peers \[0, 1\]")):
            with self.subTest(by=by):
                bus = Bus(peers=2).write(b"\x01", by=by).stop()
                self.fails(bus, [Expect(ADDR, False, data=b"\x01", owners=OWNER)], reason)
        bus = Bus(peers=2).header(1)
        bus.byte(0x0f, by=(1,)).add(*bus.handoff()).stop()
        self.fails(bus, [Expect(ADDR, True, data=b"\x0f", owners=OWNER)],
                   r"SDA pulled low by peers \[0, 1\]")

    def test_peer_joins_high_phase(self):
        bus = Bus().start()
        bus.add(bus.pins(0, 0, dut=0), bus.pins(1, 0, dut=0), bus.pins(1, 0, dut=0, pull=(0,)))
        self.assertEqual(notes(bus.run()), ["peer 0 pulled SDA low during SCL high"])
        bus = Bus(peers=2).start().byte(ADDR << 1)
        bus.add(bus.pins(0, 0, pull=(0,)), bus.pins(1, 0, pull=(0,)), bus.pins(1, 0, pull=(0, 1)))
        self.assertEqual(notes(bus.run()), ["peer 1 pulled SDA low during SCL high"])

    def test_dut_joins_target_bit(self):
        bus = Bus().start().byte(ADDR << 1)
        bus.add(bus.pins(0, 0, pull=(0,)), bus.pins(1, 0, pull=(0,)),
                bus.pins(1, 0, dut=0, pull=(0,)), bus.pins(0, 0, dut=0, pull=(0,)))
        self.fails(bus.ctrl(0, 0, 0, 0, 0, 0, 0, 1, 0).stop(), [Expect(ADDR, False, data=b"\x01")],
                   "ACK bit: DUT pulls SDA low in the high phase")
        bus = Bus().header(1)
        bus.add(bus.pins(0, 0, pull=(0,)), bus.pins(1, 0, pull=(0,)),
                bus.pins(1, 0, dut=0, pull=(0,)), bus.pins(0, 0, pull=(0,)))
        bus.peer(1, 1, 1, 1, 1, 1, 1).add(*bus.handoff()).stop()
        self.fails(bus, [Expect(ADDR, True, data=b"\x7f")],
                   "byte 0 bit 0: DUT pulls SDA low in the high phase")

    def test_dut_fights_low_bus(self):
        bus = Bus().start().byte(ADDR << 1)
        fight = bus.pins(1, 0, dut=1, pull=(0,))
        bus.add(bus.pins(0, 0, pull=(0,)), bus.pins(1, 0, pull=(0,)), fight, fight)
        self.assertEqual(notes(bus.run()), ["DUT drives SDA high against a low bus"])

    def test_final_tbit_not_target(self):
        bus = Bus()
        cases = {
            "DUT forces T=0": ([bus.pins(0, 0, dut=0), bus.pins(1, 0, dut=0)], r"\(0\)"),
            "DUT drives high": ([bus.pins(0, 0, dut=1, pull=(0,)),
                                 bus.pins(1, 0, dut=1, pull=(0,))], r"\(1\)"),
        }
        for name, (final, level) in cases.items():
            with self.subTest(name):
                self.fails(Bus().read(READ, final=final).stop(), [Expect(ADDR, True, data=READ)],
                           f"byte 1 bit 8: DUT drives SDA {level} during a Target-driven bit")

    def test_read_without_data(self):
        self.fails(Bus().header(1).stop(), [Expect(ADDR, True, data=b"")],
                   "read ended after ACK without data")


if __name__ == "__main__":
    unittest.main()
