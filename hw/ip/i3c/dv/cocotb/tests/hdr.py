# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""HDR-DDR word checks (I3C Basic v1.2 with Errata 01).

- Parity: PA1 = ^D[15,13..1], PA0 = ^D[14,12..0] ^ 1.
- CRC5: x^5+x^2+1, seed 0x1F, over payload bits in bus order, MSB first.
"""

from dataclasses import dataclass

ENTHDR0, T_DIG_H = 0x20, 32


def parity2(word):
    odd = even = 0
    for i in range(0, 16, 2):
        even ^= (word >> i) & 1
        odd ^= (word >> (i + 1)) & 1
    return odd << 1 | (even ^ 1)


def crc5(bits):
    crc = 0x1F
    for b in bits:
        crc = ((crc << 1) & 0x1F) ^ (0x05 if (crc >> 4) ^ b else 0)
    return crc


@dataclass(frozen=True)
class Rec:
    t: float
    scl: int
    sda: int
    en: int    # DUT drives SDA
    drive: int  # DUT output before resolution
    peer: int  # model SDA drive, 1 = released


def val(recs):
    return int("".join(str(r.sda) for r in recs), 2)


def check_hdr_write(recs, address, code, payload):
    """Decode START, ENTHDR0, one HDR-DDR write, HDR Exit and STOP. Returns errors."""
    errs = []
    pairs = list(zip(recs, recs[1:]))
    scl = [k for k, (p, c) in enumerate(pairs) if p.scl != c.scl]
    start = next((k for k, (p, c) in enumerate(pairs)
                  if p.scl and c.scl and p.sda and not c.sda), None)
    if not (recs[0].scl and recs[0].sda) or start is None or len(scl) < 38 or start > scl[0]:
        return [f"no START from idle, or only {len(scl)} SCL edges"]
    edge = [pairs[k][0] for k in scl]  # line state just before each SCL edge

    def released(rs, what):  # Controller-driven bits: the model must not pull SDA
        errs.extend(f"{what}: model pulls SDA low" for r in rs if not r.peer)

    sdr = edge[1:36:2]  # 18 SCL rises: header, ACK, CCC, T-bit
    released(sdr[:8] + sdr[9:], "ENTHDR0")
    if val(sdr[:8]) != 0x7E << 1 or val(sdr[9:17]) != ENTHDR0:
        errs.append(f"ENTHDR0 bytes {val(sdr[:8]):#04x} {val(sdr[9:17]):#04x} != 0xfc 0x20")
    if sdr[8].sda or sdr[8].en:
        errs.append("ENTHDR0 header not ACKed by the target alone")
    if sdr[17].sda != 1 - bin(ENTHDR0).count("1") % 2:
        errs.append("ENTHDR0 T-bit is not odd parity")
    if any(p.scl and c.scl and p.sda != c.sda for p, c in pairs[start + 1:scl[36]]):
        errs.append("Sr or P before HDR-DDR")

    bits = edge[37:]

    def field(pos, n):
        return val(bits[pos:pos + n]) if pos + n <= len(bits) else -1

    base = code << 8 | address << 1
    want_cmd = base | bin(base & 0x5555).count("1") % 2  # Parity Adjust makes PA0 = 1
    cmd, cpar = field(2, 16), field(18, 2)
    if field(0, 2) != 0b01 or cmd != want_cmd:
        errs.append(f"Command Word {field(0, 2):02b} {cmd:#06x} != 01 {want_cmd:#06x}")
    if cpar != parity2(cmd):
        errs.append(f"Command Word parity {cpar:02b} != {parity2(cmd):02b}")
    released(bits[:20], "Command Word")
    crc_bits, pos, words = [r.sda for r in bits[2:18]], 20, []
    while field(pos, 2) in (0b10, 0b11):
        n = len(words)
        if field(pos, 2) != (0b10 if n == 0 else 0b11):
            errs.append(f"Data Word {n} preamble {field(pos, 2):02b}")
        for r in bits[pos:pos + 2]:
            if not r.peer or not r.en or r.drive != r.sda:
                errs.append(f"Data Word {n} preamble ownership: {r}")
        word, par = field(pos + 2, 16), field(pos + 18, 2)
        if par != parity2(word):
            errs.append(f"Data Word {n} {word:#06x} parity {par:02b} != {parity2(word):02b}")
        released(bits[pos + 2:pos + 20], f"Data Word {n}")
        words.append(word)
        crc_bits += [r.sda for r in bits[pos + 2:pos + 18]]
        pos += 20
    want = [int.from_bytes(payload[i:i + 2], "big") for i in range(0, len(payload), 2)]
    if words != want:
        errs.append(f"Data Words {[hex(w) for w in words]} != {[hex(w) for w in want]}")
    if field(pos, 2) != 0b01 or field(pos + 2, 4) != 0b1100:
        return errs + [f"CRC Word preamble and token {field(pos, 6):06b} != 011100"]
    crc, want_crc = field(pos + 6, 5), crc5(crc_bits)
    if crc != want_crc:
        errs.append(f"CRC 0x{crc:02x} != expected 0x{want_crc:02x}")
    released(bits[pos:pos + 12], "CRC Word")
    if field(pos + 11, 1) != 1:
        errs.append("CRC setup bit must be high")
    end = 37 + pos + 11  # index in scl of the CRC Word's last edge
    if len(scl) != end + 2:
        return errs + [f"{len(scl) - end - 1} SCL edges after the CRC Word, expected 1"]

    k0, k1 = scl[end], scl[end + 1]
    parked = pairs[k0][1]
    if not parked.sda or parked.en or not parked.peer:
        errs.append(f"SDA not parked by the pull-up after CRC: {parked}")
    times, falls = [parked.t], 0
    for p, c in pairs[k0:k1]:
        if p.sda != c.sda:
            times.append(c.t)
            falls += not c.sda
    rise = pairs[k1]
    times.append(rise[1].t)
    if falls != 4 or rise[0].sda or rise[1].sda:
        errs.append(f"HDR Exit: {falls} SDA falls with SCL low, SDA {rise[1].sda} at SCL rise")
    after = [c for p, c in pairs[k1 + 1:] if (p.scl, p.sda) != (c.scl, c.sda)]
    if len(after) != 1 or not (after[0].scl and after[0].sda):
        errs.append("HDR Exit not followed by STOP alone")
    else:
        times.append(after[0].t)
    gap = min(b - a for a, b in zip(times, times[1:]))
    if gap < T_DIG_H:
        errs.append(f"HDR Exit edge {gap} ns after the previous one < tDIG_H")
    return errs
