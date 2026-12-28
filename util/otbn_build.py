#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Build software running on OTBN

Each assembly source file is first assembled with otbn_as.py. All resulting
objects are then linked with otbn_ld.py. The resulting ELF file is converted
into an embeddable RV32 object file using objcopy.  In this object, all symbols
are prefixed with `_otbn_app_<appname>_` (only global symbols are included).

environment variables:
  This script, and the tools called from it, rely on the following environment
  variables for configuration. All environment variables are optional, and
  sensible default values are provided (tools are generally expected to be in
  the $PATH).

  OTBN_TOOLS         path to the OTBN linker and assembler tools
  RV32_TOOL_LD       path to RV32 ld
  RV32_TOOL_AS       path to RV32 as
  RV32_TOOL_AR       path to RV32 ar
  RV32_TOOL_OBJCOPY  path to RV32 objcopy

  The RV32* environment variables are used by both this script and the OTBN
  wrappers (otbn_as.py and otbn_ld.py) to find tools in a RV32 toolchain.

outputs:
  The build process produces multiple files inside the output directory.

  <src_file>.o            the compiled source files
  <app_name>.elf          the compiled and linked application targeting OTBN
  <app_name>.rv32embed.o  the application as embeddable object for RV32

"""

import argparse
import binascii
import hashlib
import logging as log
import os
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import List, Optional, Tuple
import re
import lz4.block

import otbn_as
import otbn_ld
from elftools.elf.elffile import ELFFile, SymbolTableSection  # type: ignore


def cmd_to_str(cmd: List[str]) -> str:
    return ' '.join([shlex.quote(str(a)) for a in cmd])


def run_cmd(args, display_cmd=None):
    '''Run the command in args.

    If display_cmd is not None, it should be a string that is printed instead
    of the actual arguments that ran (for hiding the details of temporary
    files).

    '''
    str_args = [str(a) for a in args]
    info_msg = cmd_to_str(str_args) if display_cmd is None else display_cmd
    log.info(info_msg)

    subprocess.run(str_args, check=True)


def run_tool(tool, out_file: Path, args) -> None:
    '''Run tool to produce out_file (using an '-o' argument)

    This works by writing to a temporary file (in the same directory) and then
    atomically replacing any existing destination file when done. This is
    needed if we need to run multiple otbn_build processes that generate the
    same files in parallel (this was a requirement of our old Meson-based
    infrastructure; it may not be needed now that we use Bazel).

    '''
    out_dir, out_base = os.path.split(out_file)
    tmpfile = tempfile.NamedTemporaryFile(prefix=out_base,
                                          dir=out_dir,
                                          delete=False)
    try:
        if type(tool) is str:
            run_cmd([tool, '-o', tmpfile.name] + args,
                    cmd_to_str([tool, '-o', out_file] + args))
        else:
            tool(['', '-o', tmpfile.name] + list(map(str, args)))

        # If we get here, the tool ran successfully, producing the output file.
        # Use os.replace to rename appropriately.
        os.replace(tmpfile.name, out_file)
    finally:
        # When we're done, or if something went wrong, close and try to delete
        # the temporary file. The unlink should fail if the os.replace call
        # above succeeded. That's fine.
        tmpfile.close()
        try:
            os.unlink(tmpfile.name)
        except FileNotFoundError:
            pass


def call_otbn_as(src_file: Path, out_file: Path):
    run_tool(otbn_as.main, out_file, [src_file])


def call_otbn_ld(src_files: List[Path], out_file: Path,
                 linker_script: Optional[Path]):

    args = ['-gc-sections', '-gc-keep-exported']
    if linker_script:
        args += ['-T', linker_script]
    args += src_files
    run_tool(otbn_ld.main, out_file, args)


def call_rv32_objcopy(args: List[str]):
    rv32_tool_objcopy = os.environ.get('RV32_TOOL_OBJCOPY',
                                       'riscv32-unknown-elf-objcopy')
    run_cmd([rv32_tool_objcopy] + args)


def call_rv32_ar(args: List[str]):
    rv32_tool_ar = os.environ.get('RV32_TOOL_AR', 'riscv32-unknown-elf-ar')
    run_cmd([rv32_tool_ar] + args)


def get_app_checksum(elf_path: str) -> int:
    '''Get the CRC32 checksum of an OTBN app.

    The checksum is computed over first the `.text` (IMEM) section, then the
    `.data` section, in order. Each 32-bit word of IMEM or DMEM becomes a
    48-bit value: {imem, addr, value}, where `imem` is 1 or 0 depending on if
    the value is for IMEM or DMEM, `addr` is the word-offset within OTBN's
    memory zero-extended to 15 bits. The checksum is computed over this value
    in little-endian order.
    '''
    with open(elf_path, 'rb') as elf:
        elf_file = ELFFile(elf)
        imem = elf_file.get_section_by_name('.text').data()
        data = elf_file.get_section_by_name('.data').data()

        # Compute the checksum over the IMEM.
        checksum = 0
        for i in range(0, len(imem), 4):
            checksum = binascii.crc32(imem[i:i + 4], checksum)
            location = (1 << 15) | (i // 4)
            location_bytes = int.to_bytes(location, length=2, byteorder='little')
            checksum = binascii.crc32(location_bytes, checksum)

        # The starting offset for the data section might not be zero, so pull
        # it from the symbol table.
        symtab = elf_file.get_section_by_name('.symtab')
        data_start_symbols = symtab.get_symbol_by_name('_dmem_data_start')
        if len(data_start_symbols) != 1:
            raise ValueError(f'Expected one symbol for `_dmem_data_start`, '
                             f'got {len(data_start_symbols)}: '
                             f'{data_start_symbols}')
        data_start_offset = data_start_symbols[0]['st_value']
        if (data_start_offset % 4 != 0):
            # If `.data` is not word-aligned, it will cause problems for Ibex
            # loading the app.
            raise ValueError('Start of `.data` section is not word-aligned.')

        # Continue computing the checksum over `.data`.
        for i in range(0, len(data), 4):
            checksum = binascii.crc32(data[i:i + 4], checksum)
            location = ((data_start_offset + i) // 4)
            location_bytes = int.to_bytes(location, length=2, byteorder='little')
            checksum = binascii.crc32(location_bytes, checksum)

    return checksum


def get_otbn_syms(elf_path: str) -> List[Tuple[str, int]]:
    '''Get externally-visible symbols from an ELF

    Symbols are returned as a list of triples: (name, address). This
    discards locals and also anything in .scratchpad, since those addresses
    aren't bus-accessible.
    '''
    with tempfile.TemporaryDirectory() as tmpdir:
        # First, run objcopy to discard local symbols and the .scratchpad
        # section. We also use --extract-symbol since we don't care about
        # anything but the symbol data anyway.
        syms_path = os.path.join(tmpdir, 'syms.elf')
        call_rv32_objcopy([
            '-O', 'elf32-littleriscv', '--remove-section=.scratchpad',
            '--extract-symbol'
        ] + [elf_path, syms_path])

        # Load the file and use elftools to grab any symbol table
        with open(syms_path, 'rb') as syms_fd:
            syms_file = ELFFile(syms_fd)
            symtab = syms_file.get_section_by_name('.symtab')
            if symtab is None or not isinstance(symtab, SymbolTableSection):
                # No symbol table found or we did find a section called
                # .symtab, but it isn't actually a symbol table (huh?!). Give
                # up.
                return []

            ret = []
            for sym in symtab.iter_symbols():
                if sym['st_info']['bind'] != 'STB_GLOBAL':
                    continue
                addr = sym['st_value']
                assert isinstance(addr, int)
                ret.append((sym.name, addr))
            return ret


def compress_chunked(data: bytes, chunk_size: int = 1024) -> bytes:
    # If there is no data (e.g., empty DMEM section),
    # return a single 4-byte dummy header
    # to prevent objcopy from crashing on an empty file.
    if not data:
        return bytes([0, 0, 0, 0])

    result = bytearray()
    for i in range(0, len(data), chunk_size):
        chunk = data[i: i + chunk_size]
        comp = lz4.block.compress(chunk, mode='high_compression', store_size=False)
        # 4-byte header per chunk
        result += len(comp).to_bytes(2, byteorder='little')
        result += len(chunk).to_bytes(2, byteorder='little')
        result += comp
    return bytes(result)


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--out-dir',
                        '-o',
                        required=False,
                        default=".",
                        help="Output directory (default: %(default)s)")
    parser.add_argument('--archive',
                        '-a',
                        action='store_true',
                        help='Archive the rv32embed.o file into a library.')
    parser.add_argument('--verbose',
                        '-v',
                        action='store_true',
                        help='Print commands that are executed.')
    parser.add_argument('--script',
                        '-T',
                        dest="linker_script",
                        required=False,
                        help="Linker script")
    parser.add_argument(
        '--app-name',
        '-n',
        required=False,
        help="Name of the application, used as basename for the output. "
        "Default: basename of the first source file.")
    parser.add_argument(
        '--no-assembler',
        '-x',
        action='store_true',
        required=False,
        help="Use when input files have already been assembled into object "
        "files and only linking is required.")
    parser.add_argument('src_files', nargs='+', type=str, metavar='SRC_FILE')
    args = parser.parse_args()

    log_level = log.INFO if args.verbose else log.WARNING
    log.basicConfig(level=log_level, format="%(message)s")

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    src_files = [Path(f) for f in args.src_files]
    for src_file in src_files:
        if not src_file.exists():
            log.fatal("Source file %s not found." % src_file)
            return 1

    obj_files = []
    for f in src_files:
        if f.suffix == '.o':
            obj_files.append(f)
        else:
            obj_files.append(out_dir / f.with_suffix('.o').name)

    app_name = args.app_name or str(src_files[0].stem)
    archive = args.archive

    try:
        if not args.no_assembler:
            for src_file, obj_file in zip(src_files, obj_files):
                call_otbn_as(src_file, obj_file)

        out_elf = out_dir / (app_name + '.elf')
        call_otbn_ld(obj_files, out_elf, linker_script=args.linker_script)

        # out_elf is a fully-linked OTBN binary, but we want to be able to use
        # it from Ibex, the host processor. To make this work, we generate an
        # ELF file that can be linked into the Ibex image.
        #
        # This ELF contains all initialised data (the .text and .data
        # sections). We change the flags to treat them like rodata (since
        # they're not executable on Ibex, nor does it make sense for Ibex code
        # to manipulate OTBN data sections "in place") and add a .rodata.otbn
        # prefix to the section names.
        #
        # The symbols exposed by the binary will be relocated as part of the
        # link, so they'll point into the Ibex address space. To allow linking
        # against multiple OTBN applications, we give the symbols an
        # application-specific prefix. (Note: This prefix is used in driver
        # code: so needs to be kept in sync with that).
        #
        # As well as the initialised data and relocated symbols, we also want
        # to add (absolute) symbols that have the OTBN addresses of the symbols
        # in question. Unfortunately, objcopy doesn't seem to have a "make all
        # symbols absolute" command, so we have to do it by hand. This also
        # means constructing an enormous objcopy command line :-/ If we run out
        # of space, we might have to use elftools to inject the addresses after
        # the objcopy.
        host_side_pfx = '_otbn_local_app_{}_'.format(app_name)
        otbn_side_pfx = '_otbn_remote_app_{}_'.format(app_name)
        # Compute the CRC32 checksum and add it as a constant. Ibex can use
        # this with the LOAD_CHECKSUM register to ensure the app was loaded
        # correctly.
        checksum = get_app_checksum(out_elf)
        out_embedded_obj = out_dir / (app_name + '.rv32embed.o')

        # Generate the uncompressed object
        uncomp_obj = out_dir / f"{app_name}_uncomp.o"
        uncomp_args = [
            '-O', 'elf32-littleriscv',
            '--set-section-flags=*=alloc,load,readonly',
            '--remove-section=.scratchpad', '--remove-section=.bss',
            '--remove-section=.debug*',
            '--prefix-sections=.rodata.otbn', '--prefix-symbols', host_side_pfx
        ]
        for name, addr in get_otbn_syms(out_elf):
            uncomp_args += ['--add-symbol', f'{otbn_side_pfx}{name}=0x{addr:x}']
        uncomp_args += ['--add-symbol', f'{otbn_side_pfx}_checksum={checksum:#x}']

        call_rv32_objcopy(uncomp_args + [str(out_elf), str(uncomp_obj)])

        with open(uncomp_obj, 'r+b') as emb_file:
            emb_file.seek(0x10)
            emb_file.write(b'\1\0')

        # Generate the compressed object using LZ4
        imem_bin = out_dir / f"{app_name}_imem.bin"
        dmem_bin = out_dir / f"{app_name}_dmem.bin"
        call_rv32_objcopy(['-O', 'binary', '-j', '.text', str(out_elf), str(imem_bin)])
        call_rv32_objcopy(['-O', 'binary', '-j', '.data', str(out_elf), str(dmem_bin)])

        imem_compressed = out_dir / f"{app_name}_imem.lz4"
        dmem_compressed = out_dir / f"{app_name}_dmem.lz4"

        with open(imem_bin, 'rb') as f_in, open(imem_compressed, 'wb') as f_out:
            imem_data = f_in.read()
            imem_uncompressed_bytes = len(imem_data)
            f_out.write(compress_chunked(imem_data, chunk_size=1024))

        with open(dmem_bin, 'rb') as f_in, open(dmem_compressed, 'wb') as f_out:
            dmem_data = f_in.read()
            dmem_uncompressed_bytes = len(dmem_data)
            f_out.write(compress_chunked(dmem_data, chunk_size=1024))

        imem_obj = out_dir / f"{app_name}_imem.o"
        dmem_obj = out_dir / f"{app_name}_dmem.o"
        call_rv32_objcopy(['-I', 'binary', '-O', 'elf32-littleriscv', '-B',
                           'riscv', str(imem_compressed), str(imem_obj)])
        call_rv32_objcopy(['-I', 'binary', '-O', 'elf32-littleriscv', '-B',
                           'riscv', str(dmem_compressed), str(dmem_obj)])

        comp_obj_intermediate = out_dir / f"{app_name}_comp_intermediate.o"
        rv32_tool_ld = os.environ.get('RV32_TOOL_LD', 'riscv32-unknown-elf-ld')
        run_cmd([rv32_tool_ld, '-r', '-m', 'elf32lriscv',
                 '-o', str(comp_obj_intermediate), str(imem_obj), str(dmem_obj)])

        def path_to_sym(path):
            return '_binary_' + re.sub(r'[^a-zA-Z0-9]', '_', str(path))

        imem_sym_base = path_to_sym(imem_compressed)
        dmem_sym_base = path_to_sym(dmem_compressed)

        comp_obj = out_dir / f"{app_name}_comp.o"
        comp_args = [
            '--rename-section', '.data=.rodata.otbn.compressed,alloc,load,readonly,data,contents',
            '--redefine-sym', f"{imem_sym_base}_start={host_side_pfx}imem_compressed_start",
            '--redefine-sym', f"{imem_sym_base}_end={host_side_pfx}imem_compressed_end",
            '--redefine-sym', f"{dmem_sym_base}_start={host_side_pfx}dmem_compressed_start",
            '--redefine-sym', f"{dmem_sym_base}_end={host_side_pfx}dmem_compressed_end",
            '--add-symbol', f'{otbn_side_pfx}imem_uncompressed_bytes={imem_uncompressed_bytes}',
            '--add-symbol', f'{otbn_side_pfx}dmem_uncompressed_bytes={dmem_uncompressed_bytes}',
        ]
        call_rv32_objcopy(comp_args + [str(comp_obj_intermediate), str(comp_obj)])

        # Compute the SHA3-384 digest of IMEM for OTBN's EXP_IMEM_DIGEST CSRs
        # and embed it as a 4-byte-aligned rodata symbol so callers can program
        # the golden digest directly without duplicating hardcoded hashes.
        imem_digest_bin = out_dir / f"{app_name}_imem_sha3_384.bin"
        imem_digest_bin.write_bytes(hashlib.sha3_384(imem_data).digest())
        imem_digest_obj_raw = out_dir / f"{app_name}_imem_sha3_384_raw.o"
        imem_digest_obj = out_dir / f"{app_name}_imem_sha3_384.o"
        call_rv32_objcopy(['-I', 'binary', '-O', 'elf32-littleriscv', '-B',
                           'riscv', str(imem_digest_bin),
                           str(imem_digest_obj_raw)])
        imem_digest_sym_base = path_to_sym(imem_digest_bin)
        call_rv32_objcopy([
            '--rename-section',
            '.data=.rodata.otbn.imem_digest,alloc,load,readonly,data,contents',
            '--set-section-alignment', '.data=4',
            '--redefine-sym',
            f"{imem_digest_sym_base}_start={host_side_pfx}imem_sha3_384",
            '--redefine-sym',
            f"{imem_digest_sym_base}_end={host_side_pfx}imem_sha3_384_end",
            '--strip-symbol', f"{imem_digest_sym_base}_size",
            str(imem_digest_obj_raw), str(imem_digest_obj)
        ])

        # Merge the uncompressed, compressed, and IMEM digest objects into a
        # single binary. We rely on garbage collection to filter out unused
        # sections.
        run_cmd([rv32_tool_ld, '-r', '-m', 'elf32lriscv',
                 '-o', str(out_embedded_obj), str(uncomp_obj), str(comp_obj),
                 str(imem_digest_obj)])

        with open(out_embedded_obj, 'r+b') as emb_file:
            emb_file.seek(0x10)
            emb_file.write(b'\1\0')

        if archive:
            out_embedded_a = out_dir / ('lib' + app_name + '.rv32embed.a')
            call_rv32_ar(['rcs', out_embedded_a, out_embedded_obj])

    except subprocess.CalledProcessError as e:
        # Show a nicer error message if any of the called programs fail.
        log.fatal("Command {!r} returned non-zero exit code {}".format(
            cmd_to_str(e.cmd), e.returncode))
        return 1

    return 0


if __name__ == "__main__":
    sys.exit(main())
