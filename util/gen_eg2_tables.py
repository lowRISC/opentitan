#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Generate the device and status tables of the Earl Grey 2 test library (eg2_tables.h).

From the top description and each IP's register description, read with reggen:

  - the devices: every register window (bus interface that is not a memory), its base and size;
  - per device, its interrupt state and test registers and its error interrupts: event-type
    interrupts whose name says error, overflow, timeout and the like. Status-type interrupts (a
    FIFO's watermark, a transmitter's "empty") follow the hardware's state, and "done", wake-up
    and link events happen in a healthy chip, so neither is checked;
  - per device, the error flags it keeps in registers. A register named as an error register
    (ERR_CODE, *_FAULT_STATUS, ERROR_STATUS, FATAL_ALERT_CAUSE, ...) counts with every field
    hardware sets; any other register named STATUS only with the fields whose name says error.
    Configuration and test registers are never read, nor registers whose read has a side effect
    (hardware read-enable, read-to-clear);
  - the alerts in alert-handler order, each with the device and ALERT_TEST bit that raises it;
  - every bus window (register windows and memories);
  - per device with interrupts at the PLIC, its first PLIC source, the number of sources, its
    INTR_STATE and INTR_ENABLE offsets and which interrupts are status-type (the IP's
    `interrupt_list` `type`), with every source's name in PLIC order.

Usage, from the repository root:
  util/gen_eg2_tables.py > sw/device/lib/testing/eg2/eg2_tables.h
"""

import argparse
import re
import sys
from pathlib import Path

import hjson

# Interfaces that are memories or memory-like windows, not register files.
MEMORY_IFS = {"ram", "rom", "mem", "host", "revbm", "prim"}


def ip_hjson(top: Path, mod: dict) -> Path:
    """The register description of a module instance, as topgen finds it."""
    t = mod["type"]
    attr = mod.get("attr", "")
    if attr == "ipgen":
        return top / "hw/top_earlgrey/ip_autogen" / t / "data" / f"{t}.hjson"
    if attr == "reggen_top":
        return top / "hw/top_earlgrey/ip" / t / "data" / f"{t}.hjson"
    return top / "hw/ip" / t / "data" / f"{t}.hjson"


def macro(inst: str, iface: str | None, what: str) -> str:
    name = inst.upper() if iface in (None, "null") else f"{inst}_{iface}".upper()
    return f"TOP_{name}_{what}"


# Registers that hold nothing but error flags: every field hardware sets is checked.
ERR_REG = re.compile(r"^((RECOV_|FATAL_)?ERR_CODE(_\d+)?|ERR_STATUS|ERROR_STATUS|"
                     r"(STD_)?FAULT_STATUS|FATAL_ALERT_CAUSE|PARTITION_STATUS_\d+|"
                     r"(RECOV|FATAL)_ALERT)$")
# Registers that mix state and error flags: only the error-named fields are checked.
STATUS_REG = re.compile(r"STATUS$")
NOT_ERR_REG = re.compile(r"_(ENABLE|EN|TEST|ADDR)$|COUNTER|^INTR_")
ERR_FIELD = re.compile(r"err|fatal|fault|violation|corrupt|mismatch|overflow|underflow|ovf|"
                       r"timeout|intg|invalid|illegal|alert", re.I)
# Field access that only hardware sets.
HW_SET = {"ro", "rw1c", "rw0c"}
# Event interrupts that report an error.
ERR_INTR = re.compile(r"err|fatal|fault|overflow|underflow|timeout|interference|unstable|unexp|"
                      r"lost|drop|failed|exc|bark", re.I)


def mask_of(bits) -> int:
    return ((1 << bits.width()) - 1) << bits.lsb


def c_macro(inst: str, iface: str | None, what: str) -> str:
    """The C name of a top constant (top_earlgrey.h); top_memory.h's are for assembler only."""
    return "TOP_EARLGREY_" + macro(inst, iface, what)[len("TOP_"):]


def ident(name: str) -> str:
    return "kEg2Dev" + "".join(p.capitalize() for p in re.split(r"[._]", name))


def table(w, name: str, rows: list[str]) -> None:
    """A X-macro table; comments go before the continuation backslash, never after it."""
    w(f"#define {name}(X) \\")
    for i, row in enumerate(rows):
        w(f"  {row}" + (" \\" if i < len(rows) - 1 else ""))


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--top", type=Path, default=Path(__file__).resolve().parents[1],
                    help="OpenTitan checkout (default: this one)")
    args = ap.parse_args()
    sys.path.insert(0, str(args.top / "util"))
    from reggen.ip_block import IpBlock  # noqa: E402  (from the checkout)

    gen = hjson.load(open(args.top / "hw/top_earlgrey/data/autogen/top_earlgrey.gen.hjson"))
    devs, intrs, errs, windows = [], [], [], []
    alert_test = {}  # module name -> (device identifier, ALERT_TEST offset, alert names in order)
    # module name -> (device identifier, INTR_STATE offset, INTR_ENABLE offset, status-type mask,
    # interrupt names and widths in INTR_STATE order)
    irq_dev = {}
    for mod in gen["module"]:
        ifaces = mod.get("base_addrs", {})
        block = None
        for iface in ifaces:
            name = mod["name"] if iface == "null" else f"{mod['name']}.{iface}"
            windows.append((name, c_macro(mod["name"], iface, "BASE_ADDR"),
                            c_macro(mod["name"], iface, "SIZE_BYTES")))
            if iface in MEMORY_IFS:
                continue
            if block is None:
                block = IpBlock.from_path(str(ip_hjson(args.top, mod)), [])
            rb = block.reg_blocks.get(None if iface == "null" else iface)
            if rb is None and len(ifaces) == 1:
                rb = block.reg_blocks.get(None)
            if rb is None:
                print(f"no register block for {mod['name']}.{iface}", file=sys.stderr)
                return 1
            name = mod["name"] if iface == "null" else f"{mod['name']}.{iface}"
            dev = ident(name)
            devs.append((dev, name, c_macro(mod["name"], iface, "BASE_ADDR"),
                         c_macro(mod["name"], iface, "SIZE_BYTES")))
            regs = {r.name: r for r in rb.flat_regs}

            if "ALERT_TEST" in regs:
                alert_test[mod["name"]] = (dev, regs["ALERT_TEST"].offset,
                                           [a.name for a in block.alerts])

            # rv_timer keeps one set per hart (INTR_STATE0, ...); Earl Grey has one hart.
            state = regs.get("INTR_STATE") or regs.get("INTR_STATE0")
            enable = regs.get("INTR_ENABLE") or regs.get("INTR_ENABLE0")
            if state and block.interrupts:
                status, bit = 0, 0
                for irq in block.interrupts:
                    if irq.bits.lsb != bit:
                        print(f"{name}: interrupt {irq.name} not at bit {bit}", file=sys.stderr)
                        return 1
                    bit += irq.bits.width()
                    if irq.intr_type.name == "Status":
                        status |= mask_of(irq.bits)
                # No INTR_ENABLE (aon_timer): its interrupts are always enabled.
                irq_dev[mod["name"]] = (dev, state.offset,
                                        enable.offset if enable else 0xffffffff, status,
                                        [(i.name, i.bits.width()) for i in block.interrupts])

            if "INTR_STATE" in regs and "INTR_TEST" in regs:
                m = 0
                names = []
                for irq in block.interrupts:
                    if irq.intr_type.name == "Event" and ERR_INTR.search(irq.name):
                        m |= mask_of(irq.bits)
                        names.append(irq.name)
                if m:
                    intrs.append((dev, regs["INTR_STATE"].offset, regs["INTR_TEST"].offset, m,
                                  f"{name}: {' '.join(names)}"))

            for r in rb.flat_regs:
                whole = bool(ERR_REG.match(r.name))
                if not whole and (not STATUS_REG.search(r.name) or NOT_ERR_REG.search(r.name)):
                    continue
                if r.hwre or any(f.swaccess.key == "rc" for f in r.fields):
                    continue
                m = 0
                for f in r.fields:
                    if f.swaccess.key in HW_SET and (whole or ERR_FIELD.search(f.name)):
                        m |= mask_of(f.bits)
                if m:
                    errs.append((dev, r.offset, m, r.name, name))

    alerts = []
    for a in gen["alert"]:
        mod = a["module_name"]
        if mod not in alert_test:
            print(f"no ALERT_TEST for {a['name']}", file=sys.stderr)
            return 1
        dev, off, names = alert_test[mod]
        short = a["name"][len(mod) + 1:]
        if short not in names:
            print(f"alert {a['name']} not in {mod}'s alert list", file=sys.stderr)
            return 1
        alerts.append((a["name"], dev, off, names.index(short)))

    # The PLIC's sources in ID order (ID 0 is "no interrupt"), each device's in a block that
    # starts at its first interrupt, in INTR_STATE bit order.
    irqs, irq_names, plic_id = [], [], 1
    for i in gen["interrupt"]:
        mod = i["module_name"]
        if mod not in irq_dev:
            print(f"interrupt {i['name']}: no INTR_STATE in {mod}", file=sys.stderr)
            return 1
        dev, state, enable, status, names = irq_dev[mod]
        if not irqs or irqs[-1][0] != dev:
            first = "kTopEarlgreyPlicIrqId" + "".join(
                p.capitalize() for p in i["name"].split("_")) + ("0" if i["width"] > 1 else "")
            irqs.append([dev, first, plic_id, 0, state, enable, status, mod])
        for k in range(i["width"]):
            irq_names.append(i["name"][len(mod) + 1:] + (str(k) if i["width"] > 1 else ""))
        irqs[-1][3] += i["width"]
        plic_id += i["width"]
    for dev, _, _, n, _, _, _, mod in irqs:
        if n != sum(w for _, w in irq_dev[mod][4]):
            print(f"{mod}: {n} PLIC sources, INTR_STATE has others", file=sys.stderr)
            return 1

    out = []
    w = out.append
    w("""// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Generated by util/gen_eg2_tables.py from the top description
// (hw/top_earlgrey/data/autogen/top_earlgrey.gen.hjson) and each peripheral's
// register description. Do not edit.
#ifndef OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_TABLES_H_
#define OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_TABLES_H_

#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"  // Generated.
""")
    w(f"#define EG2_DEV_COUNT {len(devs)}")
    w(f"#define EG2_INTR_COUNT {len(intrs)}")
    w(f"#define EG2_ERR_COUNT {len(errs)}")
    w(f"#define EG2_ALERT_COUNT {len(alerts)}")
    w(f"#define EG2_WINDOW_COUNT {len(windows)}")
    w(f"#define EG2_IRQ_DEV_COUNT {len(irqs)}")
    w(f"#define EG2_IRQ_PLIC_LAST {plic_id - 1}")
    w("")
    w("// clang-format off")
    w("// Every register window: X(device, \"name\", base, size).")
    table(w, "EG2_DEV_TABLE",
          [f"X({d}, \"{n}\", {b}, {s})" for d, n, b, s in devs])
    w("")
    w("// Every bus window, register windows and memories alike: X(\"name\", base, size).")
    table(w, "EG2_WINDOW_TABLE", [f"X(\"{n}\", {b}, {s})" for n, b, s in windows])
    w("")
    w("// Error interrupts: X(device, INTR_STATE offset, INTR_TEST offset, mask).")
    table(w, "EG2_INTR_TABLE",
          [f"/* {c} */ X({d}, 0x{s:x}, 0x{t:x}, 0x{m:x})" for d, s, t, m, c in intrs])
    w("")
    w("// Error flags in registers: X(device, offset, mask, \"register\").")
    table(w, "EG2_ERR_TABLE",
          [f"/* {n} */ X({d}, 0x{o:x}, 0x{m:x}, \"{r}\")" for d, o, m, r, n in errs])
    w("")
    w("// Alerts in alert-handler order: X(\"name\", device, ALERT_TEST offset, bit).")
    table(w, "EG2_ALERT_TABLE",
          [f"X(\"{n}\", {d}, 0x{o:x}, {b})" for n, d, o, b in alerts])
    w("")
    w("// Interrupts at the PLIC, per device: X(device, first PLIC ID, number of IDs,")
    w("// INTR_STATE offset, INTR_ENABLE offset, status-type mask). The device's interrupt k is")
    w("// INTR_STATE bit k and PLIC ID first + k.")
    table(w, "EG2_IRQ_TABLE",
          [f"X({d}, {f}, {n}, 0x{s:x}, 0x{e:x}, 0x{st:x})"
           for d, f, _, n, s, e, st, _ in irqs])
    w("")
    w("// The name of every PLIC source in ID order from ID 1 (the IP's interrupt_list), one")
    w("// space after each.")
    w("#define EG2_IRQ_NAMES \\")
    names = [n + " " for n in irq_names]
    lines, line = [], ""
    for n in names:
        if len(line) + len(n) > 90:
            lines.append(line)
            line = ""
        line += n
    lines.append(line)
    for k, line in enumerate(lines):
        w(f"  \"{line}\"" + (" \\" if k < len(lines) - 1 else ""))
    w("// clang-format on")
    w("")
    w("#endif  // OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_TABLES_H_")
    print("\n".join(out))
    return 0


if __name__ == "__main__":
    sys.exit(main())
