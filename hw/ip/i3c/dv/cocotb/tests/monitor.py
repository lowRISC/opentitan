# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Passive SDR bus checker, independent of the DUT and of the Antmicro models.

The sampler records only line levels and, for each bit, which side pulled SDA.
The decoder turns that record into frames and checks I3C Basic SDR framing:
START/Sr/STOP, 7-bit address + RnW, ninth (ACK) bit, write data with odd
parity T-bit and read data with end-of-data T-bit. The pinned target model
does not verify parity, so this module is the only parity check.

Sampler holds the edge logic and takes one snapshot of the settled pins per
simulator timestep, so plain unit tests can feed it vectors. Digital limits:
- Changes within one timestep are seen in the order SCL fall, SDA, SCL rise.
  Zero-width glitches and delta-cycle order are invisible.
- SDA changing as SCL falls counts as a data change (zero hold is not
  flagged). A drive change in that step belongs to the next bit and is not
  attributed.
- Bus levels are assumed to be the wired-AND of the DUT drive and the
  monitored peer drives. An unmonitored driver pulling SDA low shows up as
  a mismatch at the SCL rise.
- During SCL high, a driver that pulls an already low SDA, or a DUT that
  drives high against it, is caught. A driver that releases, or that drives
  high on an already high SDA, is invisible.
- There is no pad timing, setup/hold, rise time, open-drain/push-pull
  distinction or HDR decoding.
"""
from dataclasses import dataclass, field, replace
from typing import Optional


def odd_parity_tbit(byte):
    """Write T-bit: makes the 9-bit total odd (I3C Basic, SDR write data)."""
    return 0 if byte.bit_count() % 2 else 1


@dataclass(frozen=True)
class Bit:
    value: int    # resolved SDA at the SCL rising edge
    dut_en: int   # DUT drives SDA
    dut_o: int    # DUT SDA drive level
    peer: int     # external peer SDA drive, 1 = released (AND of all peers)
    time: float = 0.0
    peers: tuple = ()  # individual peer SDA drives, for ownership attribution
    late: int = 0      # DUT began pulling SDA low after the sample, SCL still high


def _pulled(bit):
    """Indices of the external peers pulling SDA low in this bit."""
    return frozenset(i for i, level in enumerate(bit.peers) if not level)


@dataclass(frozen=True)
class Cond:
    kind: str     # "S", "Sr", "P" or "X" (sampling error)
    time: float = 0.0
    note: str = ""


@dataclass
class Frame:
    start: str
    address: Optional[int] = None
    rnw: Optional[bool] = None
    ack: Optional[bool] = None
    data: bytearray = field(default_factory=bytearray)
    tbits: list = field(default_factory=list)
    end: Optional[str] = None
    aborted: bool = False
    errors: list = field(default_factory=list)
    ack_by: frozenset = frozenset()   # peers that pulled the ACK bit low
    drivers: frozenset = frozenset()  # peers that pulled any bit after the header low

    def summary(self):
        if self.address is None:
            return f"{self.start} <no header> {self.end} {self.errors}"
        return (f"{self.start} {self.address:#04x}/{'R' if self.rnw else 'W'} "
                f"{'ACK' if self.ack else 'NACK'} {bytes(self.data).hex()} "
                f"T={self.tbits} {self.end}{' aborted' if self.aborted else ''}")


def _driver_errors(bit, owner, what):
    """Direction rules at the sample point. owner: 'ctrl' or 'peer'."""
    if owner == "ctrl":
        if not bit.peer:
            return [f"{what}: peer pulls SDA low during a Controller-driven bit"]
        if bit.value == 0 and not (bit.dut_en and not bit.dut_o):
            return [f"{what}: SDA low but the DUT does not drive it"]
    else:
        if bit.dut_en:
            return [f"{what}: DUT drives SDA ({bit.dut_o}) during a Target-driven bit"]
        if bit.late:
            return [f"{what}: DUT pulls SDA low in the high phase of a Target-driven bit"]
    return []


def _byte(bits):
    value = 0
    for b in bits:
        value = value << 1 | b.value
    return value


def _finish(frame, bits, end, parity):
    frame.end = end
    if len(bits) < 9:
        frame.errors.append(f"framing: {len(bits)} bits after {frame.start}, "
                            "need 8 header bits and an ACK")
        return
    header = _byte(bits[:8])
    frame.address, frame.rnw = header >> 1, bool(header & 1)
    for i, b in enumerate(bits[:8]):
        frame.errors += _driver_errors(b, "ctrl", f"header bit {i}")
    ack = bits[8]
    frame.ack = ack.value == 0
    frame.errors += _driver_errors(ack, "peer", "ACK bit")
    # The resolved AND cannot show which peer pulled SDA; record it per peer.
    frame.ack_by = _pulled(ack)
    frame.drivers = frozenset().union(*(_pulled(b) for b in bits[8:]))
    rest = bits[9:]
    if not frame.ack:
        if rest:
            frame.errors.append(f"framing: {len(rest)} bits after NACK")
        return
    if frame.rnw and not rest:
        # The Controller can end a read only in a T-bit, so data must follow the ACK.
        frame.errors.append("framing: read ended after ACK without data")
    groups = [rest[i:i + 9] for i in range(0, len(rest), 9)]
    owner = "peer" if frame.rnw else "ctrl"
    for n, group in enumerate(groups):
        if frame.tbits and frame.rnw and frame.tbits[-1] == 0:
            frame.errors.append(f"framing: read data byte {n} after T=0")
        for i, b in enumerate(group):
            # I3C Basic 1.2 Fig. 84. The Target pulls the final T-bit low.
            # The Controller can also be holding it low for the STOP handoff, or
            # take it over later in the high phase (late). A T=0 before the last
            # byte is reported above, so this only exempts the final T-bit.
            if frame.rnw and i == 8 and not b.peer and not b.value and not (b.dut_en and b.dut_o):
                continue
            frame.errors += _driver_errors(b, owner, f"byte {n} bit {i}")
        if len(group) == 9:
            byte, tbit = _byte(group[:8]), group[8].value
            frame.data.append(byte)
            frame.tbits.append(tbit)
            if not frame.rnw and tbit != parity(byte):
                frame.errors.append(f"parity: byte {n} {byte:#04x} T={tbit}")
        elif frame.rnw and len(group) == 8 and n == len(groups) - 1:
            # Controller abort: Sr/P during the T-bit high phase discards the T sample.
            frame.data.append(_byte(group))
            frame.aborted = True
        else:
            frame.errors.append(f"framing: {len(group)} trailing bits in byte {n}")
    if frame.rnw and frame.tbits and frame.tbits[-1] == 1 and not frame.aborted:
        frame.errors.append("framing: read ended after T=1 without Controller abort")


def decode(events, parity=odd_parity_tbit):
    """Return (frames, open). open is True when the bus has not returned to STOP."""
    frames, bits, cur, active = [], [], None, False
    for ev in events:
        if isinstance(ev, Bit):
            if cur is None:
                frames.append(Frame("?", errors=["framing: bit outside START/STOP"]))
            else:
                bits.append(ev)
            continue
        if ev.kind == "X":
            target = cur or Frame("?")
            target.errors.append(f"sampling: {ev.note} at {ev.time} ns")
            if cur is None:
                frames.append(target)
            continue
        if ev.kind in ("S", "Sr"):
            if ev.kind == "S" and active:
                (cur or Frame("?")).errors.append("framing: START while bus active")
            if ev.kind == "Sr" and not active:
                frames.append(Frame("Sr", errors=["framing: Sr while bus idle"]))
            if cur is not None:
                _finish(cur, bits, "Sr", parity)
                frames.append(cur)
            cur, bits, active = Frame(ev.kind), [], True
        elif ev.kind == "P":
            if cur is None:
                frames.append(Frame("P", errors=["framing: STOP without START"]))
            elif cur.start == "Sr" and not bits and frames and frames[-1].end == "Sr":
                # Sr directly followed by P (e.g. after a read abort) ends the
                # previous frame; it is not a frame of its own. Sampling errors
                # between the two move with it.
                frames[-1].end = "P"
                frames[-1].errors += cur.errors
            else:
                _finish(cur, bits, "P", parity)
                frames.append(cur)
            cur, bits, active = None, [], False
    if cur is not None:
        cur.errors.append(f"framing: no STOP ({len(bits)} bits pending)")
        frames.append(cur)
    return frames, cur is not None


@dataclass(frozen=True)
class Expect:
    address: int
    rnw: bool
    ack: bool = True
    data: bytes = b""
    start: str = "S"
    end: str = "P"
    # Peer indices that must pull SDA low after the header: exactly the ACK
    # and, for reads, the data. Empty for a NACK. None skips the check.
    owners: Optional[frozenset] = None


def target_ends_read(length):
    """Read T-bits when the Target ends the read on the final byte (I3C Basic SDR)."""
    return [1] * (length - 1) + [0]


def check_frames(frames, expected, read_tbits=target_ends_read):
    """Exact comparison against expected frames. Raises AssertionError."""
    listing = "; ".join(f.summary() for f in frames)
    errors = [f"frame {i}: {e}" for i, f in enumerate(frames) for e in f.errors]
    assert not errors, f"Bus checker errors: {errors} [{listing}]"
    assert len(frames) == len(expected), (
        f"Bus frame count {len(frames)} != expected {len(expected)} [{listing}]")
    for i, (f, e) in enumerate(zip(frames, expected)):
        where = f"frame {i} [{f.summary()}]"
        assert (f.start, f.end) == (e.start, e.end), f"{where}: framing {e.start}..{e.end}"
        assert (f.address, f.rnw) == (e.address, e.rnw), (
            f"{where}: address {e.address:#04x}/{'R' if e.rnw else 'W'}")
        assert f.ack == e.ack, f"{where}: expected {'ACK' if e.ack else 'NACK'}"
        if e.owners is not None:
            owners = sorted(e.owners)
            assert sorted(f.ack_by) == owners, (
                f"{where}: ACK pulled low by peers {sorted(f.ack_by)} != owners {owners}")
            assert sorted(f.drivers) == owners, (
                f"{where}: SDA pulled low by peers {sorted(f.drivers)} != owners {owners}")
        assert bytes(f.data) == e.data, f"{where}: payload != {e.data.hex()}"
        if e.rnw and e.ack and e.data:
            want = read_tbits(len(e.data))
            assert f.tbits == want, f"{where}: read T-bits {f.tbits} != {want}"
            assert not f.aborted, f"{where}: unexpected Controller abort"


@dataclass(frozen=True)
class Lines:
    """Settled wrapper pins in one timestep."""
    scl: int
    sda: int
    drives: tuple = (1,)  # external peer SDA drives in peer index order, 1 = released
    dut_sda_en: int = 0
    dut_sda_o: int = 0
    dut_scl_en: int = 1
    dut_scl_o: int = 1
    ctrl_scl: int = 1

    def dut_pulls(self):
        return bool(self.dut_sda_en and not self.dut_sda_o)

    def dut_fights(self):
        return bool(self.dut_sda_en and self.dut_sda_o and not self.sda)

    def resolved_sda(self):
        return int(all(self.drives) and not self.dut_pulls())


class Sampler:
    """Edge logic: one Lines snapshot per timestep in, Bit and Cond events out.

    A bit is sampled at the SCL rise and emitted at the next SCL fall, so a
    START or STOP in its high phase discards it.
    """

    def __init__(self):
        self.events = []
        self.active = False
        self._last = None
        self._pending = None

    def _error(self, now, note):
        self.events.append(Cond("X", now, note))

    def sample(self, now, n):
        p, self._last = self._last, n
        if p is None:
            if not (n.scl and n.sda):
                self._error(now, "monitor started on a busy bus")
            return
        if p.ctrl_scl and not n.ctrl_scl:
            self._error(now, "External target driving SCL")
        if p.scl and not n.scl:
            if not n.dut_scl_en or n.dut_scl_o or not n.ctrl_scl:
                self._error(now, "SCL falling edge not driven by controller")
            if not self.active:
                self._error(now, "SCL fell while bus idle")
            if self._pending is not None:
                self.events.append(self._pending)
                self._pending = None
        if n.sda != p.sda:
            if p.scl and n.scl:
                self._pending = None
                if n.sda:
                    self.events.append(Cond("P", now))
                    self.active = False
                else:
                    self.events.append(Cond("Sr" if self.active else "S", now))
                    self.active = True
            elif n.scl:
                self._error(now, "SDA changed as SCL rose")
        elif p.scl and n.scl and self._pending is not None:
            self._held(now, p, n)
        if n.scl and not p.scl:
            self._pending = Bit(n.sda, n.dut_sda_en, n.dut_sda_o, int(all(n.drives)), now,
                                n.drives)
            if n.sda != n.resolved_sda():
                self._error(now, f"SDA {n.sda} at SCL rise but monitored drives "
                                 f"resolve to {n.resolved_sda()}")

    def _held(self, now, p, n):
        """SCL high and SDA steady after the sample: drivers may only let go."""
        for i, (was, level) in enumerate(zip(p.drives, n.drives)):
            if was and not level:
                self._error(now, f"peer {i} pulled SDA low during SCL high")
        if n.dut_fights() and not p.dut_fights():
            self._error(now, "DUT drives SDA high against a low bus")
        if n.dut_pulls() and not p.dut_pulls():
            # A handoff only at the final read T-bit; decode() judges it.
            self._pending = replace(self._pending, late=1)


class BusMonitor(Sampler):
    """cocotb sampler. Starts after reset with both lines high."""

    def __init__(self, dut, parity=odd_parity_tbit, drives=None):
        super().__init__()
        self.dut = dut
        self.parity = parity
        # External peer SDA drive signals, in peer index order.
        self.drives = tuple(drives) if drives else (dut.ctrl_sda,)
        self._task = None

    def start(self):
        import cocotb
        self._task = cocotb.start_soon(self._run())

    async def collect(self, timeout_ns=10_000):
        """Wait (bounded) for STOP, then decode and consume all frames so far.

        A response can become visible to software before the Controller has
        finished the STOP, so the wait is part of the check, not a delay.
        """
        from cocotb.triggers import Timer
        for _ in range(timeout_ns // 100):
            if not self.active:
                break
            await Timer(100, units="ns")
        frames, open_ = decode(self.events, self.parity)
        assert not open_, (f"Bus still active after {timeout_ns} ns: "
                           f"{[f.summary() for f in frames]}")
        self.events = []
        return frames

    def _lines(self):
        d = self.dut
        return Lines(int(d.bus_scl.value), int(d.bus_sda.value),
                     tuple(int(s.value) for s in self.drives),
                     int(d.dut_sda_en_o.value), int(d.dut_sda_o.value),
                     int(d.dut_scl_en_o.value), int(d.dut_scl_o.value), int(d.ctrl_scl.value))

    async def _run(self):
        from cocotb.triggers import Edge, First, ReadOnly
        from cocotb.utils import get_sim_time
        d = self.dut
        await ReadOnly()
        while True:
            self.sample(get_sim_time("ns"), self._lines())
            # Drive edges too: a driver can join while the resolved SDA stays low.
            pins = (d.bus_scl, d.bus_sda, d.ctrl_scl, d.dut_sda_en_o, d.dut_sda_o, *self.drives)
            await First(*(Edge(s) for s in pins))
            await ReadOnly()
