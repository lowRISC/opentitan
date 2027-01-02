#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""
Parses OpenTitan master's actual masked HKDF-SHA256 OTBN assembly files:
  - sw/otbn/crypto/sha2/run_hkdf_sha256.s
  - sw/otbn/crypto/sha2/hkdf_sha256_masked.s
  - sw/otbn/crypto/sha2/sha256_masked.s
and generates OtbnHkdf/Program.lean with exact instruction stream, labels,
symbol addresses, and .data constants.
"""
import argparse
import pathlib
import re
import sys

LEAN_DIR = pathlib.Path(__file__).resolve().parents[1]
OT_DIR = pathlib.Path(__file__).resolve().parents[3] / "sha2"
APPS = {
    "hkdf_sha256": {
        "files": ["run_hkdf_sha256.s", "hkdf_sha256_masked.s", "sha256_masked.s"],
        "out_file": LEAN_DIR / "OtbnHkdf" / "Program.lean",
        "namespace": "OtbnHkdf.Program",
        "prog_name": "hkdfProg",
        "fetch_attr": "hkdf_fetch",
    },
    "hkdf_sha384": {
        "files": ["run_hkdf_sha384.s", "hkdf_sha384_masked.s", "sha384_masked.s"],
        "out_file": LEAN_DIR / "OtbnHkdf384" / "Program.lean",
        "namespace": "OtbnHkdf384.Program",
        "prog_name": "hkdf384Prog",
        "fetch_attr": "hkdf_fetch",
    },
}


def strip_comments(text: str) -> str:
    return re.sub(r"/\*.*?\*/", "", text, flags=re.S)


def parse_int(s: str) -> int:
    return int(s.strip(), 0)


def parse_reg(s: str, prefix: str) -> int:
    s = s.strip()
    assert s.startswith(prefix), f"Expected {prefix}-reg, got {s!r}"
    n = int(s[1:])
    assert 0 <= n < 32
    return n


def reg_lean(n: int) -> str:
    return str(n)


def bv32_lit(v: int) -> str:
    u = v & 0xFFFFFFFF
    return f"0x{u:08x}#32"


def split_lui_addi(val: int):
    """Returns (hi20_unshifted, lo_signed_i32) such that (hi20 << 12) + lo == val (mod 2^32)."""
    u = val & 0xFFFFFFFF
    lo = u & 0xFFF
    if lo >= 0x800:
        lo_signed = lo - 0x1000
        hi20 = ((u >> 12) + 1) & 0xFFFFF
    else:
        lo_signed = lo
        hi20 = (u >> 12) & 0xFFFFF
    assert (((hi20 << 12) + lo_signed) & 0xFFFFFFFF) == u
    return hi20, lo_signed


def emit_btree(var: str, entries, default_expr: str, indent: str = "  ") -> str:
    if not entries:
        return indent + default_expr
    if len(entries) == 1:
        k, v = entries[0]
        return f"{indent}if {var} = {k} then {v} else {default_expr}"
    mid = len(entries) // 2
    pivot = entries[mid][0]
    left = emit_btree(var, entries[:mid], default_expr, indent + "  ")
    right = emit_btree(var, entries[mid:], default_expr, indent + "  ")
    return f"{indent}if {var} < {pivot} then\n{left}\n{indent}else\n{right}"


def sanitize_ident(name: str) -> str:
    return name.lstrip(".")


def main():
    parser = argparse.ArgumentParser(
        description=(
            "Generate or check OtbnHkdf/Program.lean from OTBN HKDF-SHA256 assembly."
        )
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify OtbnHkdf/Program.lean is up to date without modifying it.",
    )
    parser.add_argument(
        "--sha2-dir",
        type=pathlib.Path,
        default=OT_DIR,
        help="Directory containing the OTBN SHA-2 / HKDF assembly files.",
    )
    parser.add_argument(
        "--app",
        choices=sorted(APPS.keys()),
        default="hkdf_sha256",
        help="Which OTBN HKDF app to extract.",
    )
    parser.add_argument(
        "--program-lean",
        type=pathlib.Path,
        default=None,
        help="Path to Program.lean to write or check.",
    )
    cli_args = parser.parse_args()
    app = APPS[cli_args.app]
    files = app["files"]
    sha2_dir = cli_args.sha2_dir
    out_file = cli_args.program_lean if cli_args.program_lean is not None else app["out_file"]

    raw_insns = []
    data_items = []
    bss_items = []

    for fn in files:
        txt = strip_comments((sha2_dir / fn).read_text())
        sec = None
        for lineno, line in enumerate(txt.splitlines(), 1):
            s = line.strip()
            if not s:
                continue
            if s.startswith(".section .text") or s == ".text":
                sec = "text"
                continue
            if s == ".data":
                sec = "data"
                continue
            if s == ".bss":
                sec = "bss"
                continue
            if s.startswith(".globl"):
                continue

            if sec == "text":
                while ":" in s:
                    lbl, rest = s.split(":", 1)
                    raw_insns.append(("label", lbl.strip(), fn, lineno))
                    s = rest.strip()
                if s:
                    raw_insns.append(("insn", s, fn, lineno))
            elif sec in ("data", "bss"):
                target = data_items if sec == "data" else bss_items
                while ":" in s:
                    lbl, rest = s.split(":", 1)
                    target.append(("label", lbl.strip()))
                    s = rest.strip()
                if s:
                    target.append(("dir", s))

    dmem_offset = 0
    symbols = {}
    init_words = []

    for items in (data_items, bss_items):
        for kind, val in items:
            if kind == "label":
                assert val not in symbols, f"Duplicate symbol {val}"
                symbols[val] = dmem_offset
            else:
                if val.startswith(".balign"):
                    align = parse_int(val.split()[1])
                    if dmem_offset % align != 0:
                        dmem_offset += align - (dmem_offset % align)
                elif val.startswith(".word"):
                    for a in val[len(".word"):].split(","):
                        w = parse_int(a) & 0xFFFFFFFF
                        assert dmem_offset % 4 == 0
                        init_words.append((dmem_offset // 4, w))
                        dmem_offset += 4
                elif val.startswith(".dword"):
                    for a in val[len(".dword"):].split(","):
                        dw = parse_int(a) & 0xFFFFFFFFFFFFFFFF
                        assert dmem_offset % 4 == 0
                        init_words.append((dmem_offset // 4, dw & 0xFFFFFFFF))
                        init_words.append((dmem_offset // 4 + 1, (dw >> 32) & 0xFFFFFFFF))
                        dmem_offset += 8
                elif val.startswith(".zero"):
                    dmem_offset += parse_int(val.split()[1])
                else:
                    raise ValueError(f"Unknown directive: {val!r}")

    text_labels = {}
    expanded = []
    for item in raw_insns:
        if item[0] == "label":
            _, lbl, fn, lineno = item
            assert lbl not in text_labels, f"Duplicate label {lbl}"
            text_labels[lbl] = len(expanded)
        else:
            _, s, fn, lineno = item
            parts = s.split(None, 1)
            op = parts[0]
            argstr = parts[1] if len(parts) > 1 else ""
            if op == "nop":
                expanded.append(("addi x0, x0, 0", fn, lineno))
            elif op == "ret":
                expanded.append(("jalr x0, x1, 0", fn, lineno))
            elif op == "la":
                rd, sym = [a.strip() for a in argstr.split(",")]
                addr = symbols[sym]
                hi20, lo = split_lui_addi(addr)
                expanded.append((f"lui {rd}, {hi20}", fn, lineno))
                expanded.append((f"addi {rd}, {rd}, {lo}", fn, lineno))
            elif op == "li":
                rd, imm_s = [a.strip() for a in argstr.split(",")]
                imm = parse_int(imm_s)
                if imm >= (1 << 31):
                    imm -= (1 << 32)
                if -2048 <= imm < 2048:
                    expanded.append((f"addi {rd}, x0, {imm}", fn, lineno))
                else:
                    hi20, lo = split_lui_addi(imm)
                    if lo == 0:
                        expanded.append((f"lui {rd}, {hi20}", fn, lineno))
                    else:
                        expanded.append((f"lui {rd}, {hi20}", fn, lineno))
                        expanded.append((f"addi {rd}, {rd}, {lo}", fn, lineno))
            else:
                expanded.append((s, fn, lineno))

    def parse_shift_op(arg: str):
        if "<<" in arg:
            r, sh = arg.split("<<")
            return parse_reg(r, "w"), ".left", parse_int(sh)
        if ">>" in arg:
            r, sh = arg.split(">>")
            return parse_reg(r, "w"), ".right", parse_int(sh)
        return parse_reg(arg, "w"), ".left", 0

    def parse_fg(args):
        fg = ".fg0"
        if args[-1].strip() in ("FG0", "FG1"):
            fg = ".fg0" if args[-1].strip() == "FG0" else ".fg1"
            args = args[:-1]
        return args, fg

    def parse_inc_reg(s: str):
        s = s.strip()
        inc = s.endswith("++")
        if inc:
            s = s[:-2].strip()
        return parse_reg(s, "x"), inc

    def parse_mem_op(s: str):
        m = re.match(r"^(-?(?:0x)?[0-9a-fA-F]+)\((x\d+)(\+\+)?\)$", s.strip())
        assert m, f"Bad mem operand: {s!r}"
        return parse_int(m.group(1)), parse_reg(m.group(2), "x"), bool(m.group(3))

    def map_wsr(name: str) -> str:
        return {
            "URND": ".urnd",
            "MAI_IN0_S0": ".maiIn0S0",
            "MAI_IN1_S0": ".maiIn1S0",
            "MAI_IN0_S1": ".maiIn0S1",
            "MAI_IN1_S1": ".maiIn1S1",
            "MAI_RES_S0": ".maiResS0",
            "MAI_RES_S1": ".maiResS1",
        }[name.strip()]

    def map_csr(name: str) -> str:
        return {
            "FG0": ".fg0",
            "INSN_CNT": ".insnCnt",
            "MAI_CTRL": ".maiCtrl",
            "MAI_STATUS": ".maiStatus",
        }[name.strip()]

    lean_insns = []
    for pc, (s, fn, lineno) in enumerate(expanded):
        parts = s.split(None, 1)
        op = parts[0]
        args = [a.strip() for a in parts[1].split(",")] if len(parts) > 1 else []
        if op == "ecall":
            expr = ".ecall"
        elif op == "unimp":
            expr = ".unimp"
        elif op == "add":
            expr = (
                f".add {reg_lean(parse_reg(args[0], 'x'))} "
                f"{reg_lean(parse_reg(args[1], 'x'))} "
                f"{reg_lean(parse_reg(args[2], 'x'))}"
            )
        elif op == "addi":
            expr = (
                f".addi {reg_lean(parse_reg(args[0], 'x'))} "
                f"{reg_lean(parse_reg(args[1], 'x'))} "
                f"{bv32_lit(parse_int(args[2]))}"
            )
        elif op == "lui":
            val = parse_int(args[1])
            expr = f".lui {reg_lean(parse_reg(args[0], 'x'))} {bv32_lit(val << 12)}"
        elif op == "and":
            expr = (
                f".and_ {reg_lean(parse_reg(args[0], 'x'))} "
                f"{reg_lean(parse_reg(args[1], 'x'))} "
                f"{reg_lean(parse_reg(args[2], 'x'))}"
            )
        elif op == "andi":
            expr = (
                f".andi {reg_lean(parse_reg(args[0], 'x'))} "
                f"{reg_lean(parse_reg(args[1], 'x'))} "
                f"{bv32_lit(parse_int(args[2]))}"
            )
        elif op == "or":
            expr = (
                f".or_ {reg_lean(parse_reg(args[0], 'x'))} "
                f"{reg_lean(parse_reg(args[1], 'x'))} "
                f"{reg_lean(parse_reg(args[2], 'x'))}"
            )
        elif op == "xor":
            expr = (
                f".xor_ {reg_lean(parse_reg(args[0], 'x'))} "
                f"{reg_lean(parse_reg(args[1], 'x'))} "
                f"{reg_lean(parse_reg(args[2], 'x'))}"
            )
        elif op == "xori":
            expr = (
                f".xori {reg_lean(parse_reg(args[0], 'x'))} "
                f"{reg_lean(parse_reg(args[1], 'x'))} "
                f"{bv32_lit(parse_int(args[2]))}"
            )
        elif op == "slli":
            expr = (
                f".slli {reg_lean(parse_reg(args[0], 'x'))} "
                f"{reg_lean(parse_reg(args[1], 'x'))} {parse_int(args[2])}"
            )
        elif op == "srli":
            expr = (
                f".srli {reg_lean(parse_reg(args[0], 'x'))} "
                f"{reg_lean(parse_reg(args[1], 'x'))} {parse_int(args[2])}"
            )
        elif op == "lw":
            off, rs1, inc = parse_mem_op(args[1])
            assert not inc
            expr = f".lw {reg_lean(parse_reg(args[0], 'x'))} {reg_lean(rs1)} ({off})"
        elif op == "sw":
            off, rs1, inc = parse_mem_op(args[1])
            assert not inc
            expr = f".sw {reg_lean(parse_reg(args[0], 'x'))} {reg_lean(rs1)} ({off})"
        elif op == "beq":
            expr = (
                f".beq {reg_lean(parse_reg(args[0], 'x'))} "
                f"{reg_lean(parse_reg(args[1], 'x'))} {text_labels[args[2]]}"
            )
        elif op == "bne":
            expr = (
                f".bne {reg_lean(parse_reg(args[0], 'x'))} "
                f"{reg_lean(parse_reg(args[1], 'x'))} {text_labels[args[2]]}"
            )
        elif op == "jal":
            expr = f".jal {reg_lean(parse_reg(args[0], 'x'))} {text_labels[args[1]]}"
        elif op == "jalr":
            expr = (
                f".jalr {reg_lean(parse_reg(args[0], 'x'))} "
                f"{reg_lean(parse_reg(args[1], 'x'))} ({parse_int(args[2])})"
            )
        elif op == "csrrs":
            expr = (
                f".csrrs {reg_lean(parse_reg(args[0], 'x'))} {map_csr(args[1])} "
                f"{reg_lean(parse_reg(args[2], 'x'))}"
            )
        elif op == "csrrw":
            expr = (
                f".csrrw {reg_lean(parse_reg(args[0], 'x'))} {map_csr(args[1])} "
                f"{reg_lean(parse_reg(args[2], 'x'))}"
            )
        elif op == "loop":
            expr = f".loop {reg_lean(parse_reg(args[0], 'x'))} {parse_int(args[1])}"
        elif op == "loopi":
            expr = f".loopi {parse_int(args[0])} {parse_int(args[1])}"
        elif op in ("bn.and", "bn.or", "bn.xor"):
            args, fg = parse_fg(args)
            wd = parse_reg(args[0], "w")
            ws1 = parse_reg(args[1], "w")
            ws2, dir_, sh = parse_shift_op(args[2])
            ctor = {"bn.and": ".bnAnd", "bn.or": ".bnOr", "bn.xor": ".bnXor"}[op]
            expr = f"{ctor} {reg_lean(wd)} {reg_lean(ws1)} {reg_lean(ws2)} {dir_} {sh} {fg}"
        elif op == "bn.not":
            args, fg = parse_fg(args)
            wd = parse_reg(args[0], "w")
            ws, dir_, sh = parse_shift_op(args[1])
            expr = f".bnNot {reg_lean(wd)} {reg_lean(ws)} {dir_} {sh} {fg}"
        elif op == "bn.rshi":
            wd = parse_reg(args[0], "w")
            ws1 = parse_reg(args[1], "w")
            ws2, dir_, sh = parse_shift_op(args[2])
            assert dir_ == ".right" or sh == 0
            expr = f".bnRshi {reg_lean(wd)} {reg_lean(ws1)} {reg_lean(ws2)} {sh}"
        elif op == "bn.cmp":
            args, fg = parse_fg(args)
            ws1 = parse_reg(args[0], "w")
            ws2, dir_, sh = parse_shift_op(args[1])
            expr = f".bnCmp {reg_lean(ws1)} {reg_lean(ws2)} {dir_} {sh} {fg}"
        elif op == "bn.mov":
            expr = f".bnMov {reg_lean(parse_reg(args[0], 'w'))} {reg_lean(parse_reg(args[1], 'w'))}"
        elif op == "bn.movr":
            grd, incD = parse_inc_reg(args[0])
            grs, incS = parse_inc_reg(args[1])
            expr = (
                f".bnMovr {reg_lean(grd)} {reg_lean(grs)} {str(incD).lower()} "
                f"{str(incS).lower()}"
            )
        elif op == "bn.lid":
            grd, incD = parse_inc_reg(args[0])
            off, grs, incS = parse_mem_op(args[1])
            expr = (
                f".bnLid {reg_lean(grd)} {reg_lean(grs)} ({off}) "
                f"{str(incD).lower()} {str(incS).lower()}"
            )
        elif op == "bn.sid":
            grs2, incS2 = parse_inc_reg(args[0])
            off, grs1, incS1 = parse_mem_op(args[1])
            expr = (
                f".bnSid {reg_lean(grs2)} {reg_lean(grs1)} ({off}) "
                f"{str(incS2).lower()} {str(incS1).lower()}"
            )
        elif op == "bn.wsrr":
            expr = f".bnWsrr {reg_lean(parse_reg(args[0], 'w'))} {map_wsr(args[1])}"
        elif op == "bn.wsrw":
            expr = f".bnWsrw {map_wsr(args[0])} {reg_lean(parse_reg(args[1], 'w'))}"
        else:
            raise ValueError(f"Unsupported op {op!r} at {fn}:{lineno}: {s}")
        lean_insns.append((pc, expr, f"{fn}:{lineno}: {s}"))

    out = []
    out.append("-- Copyright lowRISC contributors (OpenTitan project).")
    out.append("-- Licensed under the Apache License, Version 2.0, see LICENSE for details.")
    out.append("-- SPDX-License-Identifier: Apache-2.0")
    out.append("")
    out.append("/-")
    out.append("  AUTO-GENERATED by scripts/gen_program.py from:")
    for fn in files:
        out.append(f"    - sw/otbn/crypto/sha2/{fn}")
    out.append("-/")
    out.append("import OtbnHkdf.OtbnISA")

    out.append("")
    out.append(f"namespace {app['namespace']}")
    out.append("open OtbnHkdf.ISA")
    out.append("")
    out.append("-- DMEM symbol byte addresses")
    for sym, addr in symbols.items():
        out.append(f"def addr_{sanitize_ident(sym)} : Nat := {addr}")
    out.append("")
    out.append("-- DMEM symbol 32-bit word indices (addr / 4)")
    for sym, addr in symbols.items():
        assert addr % 4 == 0
        out.append(f"def word_{sanitize_ident(sym)} : Nat := {addr // 4}")
    out.append("")
    out.append("-- Text label PCs (instruction indices)")
    for lbl, pc in text_labels.items():
        out.append(f"def pc_{sanitize_ident(lbl)} : Nat := {pc}")
    out.append("")
    out.append("-- Initial .data words (wordIdx, value)")
    out.append("def initDataWords : Array (Nat × Word32) := #[")
    for i, (widx, wval) in enumerate(init_words):
        comma = "," if i + 1 < len(init_words) else ""
        out.append(f"  ({widx}, {bv32_lit(wval)}){comma}")
    out.append("]")
    out.append("")
    out.append("@[inline] def roDataWord (i : Nat) : Option Word32 :=")
    ro_entries = [(widx, f"some {bv32_lit(wval)}") for widx, wval in sorted(init_words)]
    out.append(emit_btree("i", ro_entries, "none"))
    out.append("")
    out.append("def loadInitData (base : Dmem) : Dmem :=")
    out.append("  fun i => match roDataWord i with | some v => v | none => base i")
    out.append("")
    out.append(
        f"-- Exact assembled instruction fetch function "
        f"({len(lean_insns)} instructions, balanced binary tree)"
    )
    pname = app["prog_name"]
    fattr = app["fetch_attr"]
    out.append(f"@[inline] def {pname} (pc : Nat) : Option Insn :=")
    prog_entries = [(pc, f"some ({expr})") for pc, expr, _ in lean_insns]
    out.append(emit_btree("pc", prog_entries, "none"))
    out.append("")
    out.append(f"-- O(1) simp lookup lemmas (never unfold {pname} directly in simp!)")
    for pc, expr, comment in lean_insns:
        out.append(f"@[{fattr}] theorem {pname}_{pc} : {pname} {pc} = some ({expr}) := rfl")
    out.append("")
    out.append(f"end {app['namespace']}")
    content = "\n".join(out) + "\n"
    if cli_args.check:
        if not out_file.exists() or out_file.read_text() != content:
            print(
                f"ERROR: {out_file} is out of date. Re-run scripts/gen_program.py.",
                file=sys.stderr,
            )
            sys.exit(1)
        print(
            f"OK: {out_file} matches {sha2_dir} "
            f"({len(lean_insns)} instructions, {len(symbols)} symbols, "
            f"{len(init_words)} .data words)"
        )
        return
    out_file.write_text(content)
    print(
        f"Generated {out_file}: {len(lean_insns)} instructions, {len(symbols)} symbols, "
        f"{len(init_words)} .data words, total DMEM={dmem_offset}B"
    )


if __name__ == "__main__":
    main()
