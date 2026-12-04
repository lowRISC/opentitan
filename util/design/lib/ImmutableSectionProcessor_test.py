#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for ImmutableSectionProcessor."""

import hashlib
import importlib
import struct
import tempfile
import unittest

from util.design.lib.ImmutableSectionProcessor import ImmutableSectionProcessor

gen_otp_imm = importlib.import_module("gen-otp-immutable-rom-ext-json")


def _build_minimal_elf32(manifest_addr: int, imm_addr: int,
                         imm_data: bytes) -> bytes:
    """Build a minimal 32-bit little-endian ELF with .symtab and .rom_ext_immutable."""
    shstrtab = b"\x00.shstrtab\x00.strtab\x00.symtab\x00.rom_ext_immutable\x00"
    off_shstrtab_name = shstrtab.index(b".shstrtab")
    off_strtab_name = shstrtab.index(b".strtab")
    off_symtab_name = shstrtab.index(b".symtab")
    off_imm_name = shstrtab.index(b".rom_ext_immutable")

    strtab = b"\x00_rom_ext_start_address\x00"
    off_sym_name = strtab.index(b"_rom_ext_start_address")

    sym_null = struct.pack("<IIIBBH", 0, 0, 0, 0, 0, 0)
    sym_start = struct.pack("<IIIBBH", off_sym_name, manifest_addr, 0, 0x10, 0, 4)
    symtab = sym_null + sym_start

    ehdr_size = 52
    shdr_size = 40
    num_sections = 5

    shstrtab_off = ehdr_size
    strtab_off = shstrtab_off + len(shstrtab)
    symtab_off = strtab_off + len(strtab)
    symtab_pad = (-symtab_off) % 4
    symtab_off += symtab_pad
    imm_off = symtab_off + len(symtab)
    shoff = imm_off + len(imm_data)
    shoff_pad = (-shoff) % 4
    shoff += shoff_pad

    e_ident = b"\x7fELF\x01\x01\x01" + (b"\x00" * 9)
    ehdr = struct.pack(
        "<16sHHIIIIIHHHHHH",
        e_ident,
        2,              # ET_EXEC
        243,            # EM_RISCV
        1,              # EV_CURRENT
        manifest_addr,  # e_entry
        0,              # e_phoff
        shoff,          # e_shoff
        0,              # e_flags
        ehdr_size,      # e_ehsize
        0,              # e_phentsize
        0,              # e_phnum
        shdr_size,      # e_shentsize
        num_sections,   # e_shnum
        1,              # e_shstrndx
    )

    def shdr(name, sh_type, flags, addr, offset, size, link, info, align, entsize):
        return struct.pack(
            "<IIIIIIIIII",
            name, sh_type, flags, addr, offset, size, link, info, align, entsize
        )

    sh_null = shdr(0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    sh_shstrtab = shdr(off_shstrtab_name, 3, 0, 0, shstrtab_off, len(shstrtab), 0, 0, 1, 0)
    sh_strtab = shdr(off_strtab_name, 3, 0, 0, strtab_off, len(strtab), 0, 0, 1, 0)
    sh_symtab = shdr(off_symtab_name, 2, 0, 0, symtab_off, len(symtab), 2, 1, 4, 16)
    sh_imm = shdr(off_imm_name, 1, 6, imm_addr, imm_off, len(imm_data), 0, 0, 4, 0)

    return (
        ehdr
        + shstrtab
        + strtab
        + (b"\x00" * symtab_pad)
        + symtab
        + imm_data
        + (b"\x00" * shoff_pad)
        + sh_null
        + sh_shstrtab
        + sh_strtab
        + sh_symtab
        + sh_imm
    )


class ImmutableSectionProcessorTest(unittest.TestCase):

    def test_sha384_hash_and_otp_endianness(self):
        manifest_addr = 0x20000000
        start_offset = 0x400
        imm_data = b"Immutable ROM_EXT payload for SHA-384 verification!"
        elf_bytes = _build_minimal_elf32(
            manifest_addr, manifest_addr + start_offset, imm_data
        )

        with tempfile.NamedTemporaryFile(suffix=".elf") as f:
            f.write(elf_bytes)
            f.flush()
            proc = ImmutableSectionProcessor(f.name, {})

        self.assertEqual(proc.start_offset, start_offset)
        self.assertEqual(proc.size_in_bytes, len(imm_data))
        self.assertEqual(len(proc.hash), 48)

        expected_input = (
            start_offset.to_bytes(4, "little")
            + len(imm_data).to_bytes(4, "little")
            + imm_data
        )
        expected_digest = hashlib.sha384(expected_input).digest()
        self.assertEqual(bytes(proc.hash), expected_digest)

        # `otp_hash_hex()` reverses the digest bytes as a hex integer so that
        # little-endian OTP memory holds the digest in natural FIPS 180-4
        # big-endian byte order, matching `hmac_sha384_final()`
        # (`DIGEST_SWAP = 1`, `HMAC_DIGEST_0 .. HMAC_DIGEST_11` ascending).
        otp_hex_value = proc.otp_hash_hex()
        self.assertEqual(len(otp_hex_value), 2 + 96)
        otp_int = int(otp_hex_value, 16)
        otp_words = [(otp_int >> (32 * i)) & 0xFFFFFFFF for i in range(12)]
        expected_hmac_words = list(struct.unpack("<12I", expected_digest))
        self.assertEqual(otp_words, expected_hmac_words)

    def test_gen_otp_json_updates_sha384_hash(self):
        manifest_addr = 0x20000000
        start_offset = 0x400
        imm_data = b"Immutable ROM_EXT payload for gen-otp-json test!"
        elf_bytes = _build_minimal_elf32(
            manifest_addr, manifest_addr + start_offset, imm_data
        )
        json_data = {
            "partitions": [
                {
                    "name": "CREATOR_SW_CFG",
                    "items": [
                        {
                            "name": "CREATOR_SW_CFG_IMMUTABLE_ROM_EXT_EN",
                            "value": "0x739",
                        },
                    ],
                },
            ],
        }

        with tempfile.NamedTemporaryFile(suffix=".elf") as f:
            f.write(elf_bytes)
            f.flush()
            otp_fields = gen_otp_imm.RomExtImmutableSectionOtpFields(
                f.name, json_data
            )

        self.assertTrue(otp_fields.immutable_rom_ext_enable())
        otp_fields.update_json_with_immutable_rom_ext_section_data()

        self.assertEqual(
            otp_fields.get_key_value(
                "CREATOR_SW_CFG_IMMUTABLE_ROM_EXT_START_OFFSET"
            ),
            hex(start_offset),
        )
        self.assertEqual(
            otp_fields.get_key_value(
                "CREATOR_SW_CFG_IMMUTABLE_ROM_EXT_LENGTH"
            ),
            hex(len(imm_data)),
        )
        otp_hex_value = otp_fields.get_key_value(
            "CREATOR_SW_CFG_IMMUTABLE_ROM_EXT_SHA384_HASH"
        )
        self.assertIsNotNone(otp_hex_value)

        expected_input = (
            start_offset.to_bytes(4, "little")
            + len(imm_data).to_bytes(4, "little")
            + imm_data
        )
        expected_digest = hashlib.sha384(expected_input).digest()
        otp_int = int(otp_hex_value, 16)
        otp_words = [(otp_int >> (32 * i)) & 0xFFFFFFFF for i in range(12)]
        self.assertEqual(otp_words, list(struct.unpack("<12I", expected_digest)))
        self.assertNotEqual(otp_hex_value, f"0x{expected_digest.hex()}")

    def test_update_creator_manuf_state_data(self):
        manifest_addr = 0x20000000
        elf_bytes = _build_minimal_elf32(
            manifest_addr, manifest_addr + 0x400, b"\x01\x02\x03\x04"
        )
        with tempfile.NamedTemporaryFile(suffix=".elf") as f:
            f.write(elf_bytes)
            f.flush()
            proc = ImmutableSectionProcessor(f.name, {})

        hex_hash = f"0x{proc.hash.hex()}"
        self.assertEqual(
            proc.update_creator_manuf_state_data(hex_hash),
            f"0x{proc.hash.hex()[:8]}",
        )
        # Leading 0x00 byte stripped (e.g. from `hex(int)`) must pad to 48 B.
        self.assertEqual(
            proc.update_creator_manuf_state_data("0x" + "123456" + "ab" * 44),
            "0x00123456",
        )
        with self.assertRaises(ValueError):
            proc.update_creator_manuf_state_data("0x" + "00" * 48)
        with self.assertRaises(ValueError):
            proc.update_creator_manuf_state_data("0x" + "aa" * 49)


if __name__ == "__main__":
    unittest.main()
