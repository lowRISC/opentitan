#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
r"""Takes a compiled VMEM image and processes it for loading into the RRAM.

    Specifically, this takes a raw RRAM image, adds address infection and scrambles
    the data using the same XEX scrambling scheme used in the RRAM controller, then
    appends the open-source rram_macro's own physical ECC to every row (see _rram_ecc()).
    This enables backdoor loading the RRAM on simulation platforms (e.g., DV and Verilator)
    and on FPGA.

    --in-otp-vmem supplies OTP scrambling-key seeds for the firmware image above. If
    --out-otp-vmem is also given, a *separate* VMEM image of OTP's own content (data rows plus
    the Hamming(72,64) integrity page rram_ctrl_otp.sv expects, converted from gen-otp-img.py's
    native 16b-word format) is written there - not merged into --out-rram-vmem, since the two are
    loaded independently (see rram_ctrl_otp_bkdr_util.sv and hyperdebug.py) and may not even be
    the same OTP image.
"""

import argparse
import re
import sys
from pathlib import Path
from typing import List

import hjson
from pyfinite import ffield
from lib.LcStEnc import LcStEnc
from lib.common import (inverse_permute_bits, validate_data_perm_option,
                        vmem_permutation_string)
from lib.otp_scrambling_keys import (OTP_WORD_SIZE, OTP_WORD_SIZE_WECC,
                                     ScramblingConfigs,
                                     compute_scrambling_keys,
                                     get_otp_ctrl_netlist_consts,
                                     get_scrambling_configs_from_otp)

import prince
import secded_gen

OTP_NVM_DATA_DEFAULT_CFG_RE = re.compile(
    r"CREATOR_SW_CFG: CREATOR_SW_CFG_NVM_DATA_DEFAULT_CFG")

# RRAM data / scrambling parameters.
RRAM_ADDR_KEY_SIZE = 128  # bits
RRAM_DATA_KEY_SIZE = 128  # bits
RRAM_WORD_SIZE = 128  # bits
# rram_ctrl_pkg::AddrW = clog2(2MiB/(128/8))
RRAM_ADDR_SIZE = 17  # bits
RRAM_PRINCE_NUM_HALF_ROUNDS = 5

# rram_ctrl_pkg::WordsPerPage.
RRAM_WORDS_PER_PAGE = 32
# rram_ctrl_pkg::TotalDataPages = TotalBytes / (DataWidth / 8) / WordsPerPage = 4096.
RRAM_TOTAL_DATA_PAGES = 4096
# rram_ctrl_pkg::OtpPages = TotalOtpBytes / (DataWidth / 8) / WordsPerPage = 6.
RRAM_OTP_PAGES = 6

# There are always exactly two slots splitting the full data partition evenly in half (see
# NVM_BYTES_PER_SLOT in sw/device/silicon_creator/lib/nvm_ctrl.h).
# slot A starts at word address 0, slot B starts halfway through.
RRAM_SLOT_B_START_WORD_ADDR = (RRAM_TOTAL_DATA_PAGES // 2) * RRAM_WORDS_PER_PAGE

# First RRAM word address in the OTP partition, i.e. the exclusive upper bound of the (firmware)
# data partition. rram_ctrl_pkg::OtpStartPage * WordsPerPage
# = (TotalDataPages - OtpPages) * WordsPerPage.
# This is also where rram_ctrl_otp.sv's per-64b-chunk integrity page starts.
RRAM_OTP_START_WORD_ADDR = (RRAM_TOTAL_DATA_PAGES - RRAM_OTP_PAGES) * RRAM_WORDS_PER_PAGE
# First RRAM word address of OTP's actual data (one page after
# RRAM_OTP_START_WORD_ADDR - that first page is the integrity page).
# rram_ctrl_pkg::(OtpStartPage + 1) * WordsPerPage.
RRAM_OTP_DATA_START_WORD_ADDR = RRAM_OTP_START_WORD_ADDR + RRAM_WORDS_PER_PAGE

# How OTP's 16b-native words pack into RRAM's 128b words and integrity bytes.
# See rram_ctrl_otp.sv (OtpIntgDataWidth, OtpIntgWidth) and
# rram_ctrl_otp_bkdr_util.sv, which does this same transform for DV.
OTP_WORDS_PER_RRAM_WORD = RRAM_WORD_SIZE // OTP_WORD_SIZE  # 8
INTG_CHUNK_SIZE = 64  # bits covered by one integrity byte
INTG_BYTES_PER_RRAM_WORD = RRAM_WORD_SIZE // 8  # 16

# RRAM INFO array content for --out-info-vmem, see rram_ctrl_pkg.sv.
RRAM_WORD_BYTES = RRAM_WORD_SIZE // 8
# rram_ctrl_pkg::MarkerInfoPage, DisVolRawUnlockWords, CpDoneWords and MarkerMagic
# (prim_mubi_pkg::MuBi16True).
RRAM_MARKER_INFO_PAGE = 4
RRAM_DIS_VOL_RAW_UNLOCK_WORDS = (0,)
RRAM_CP_DONE_WORDS = (1,)
RRAM_MARKER_MAGIC = 0x9696
# The field label of the life cycle state in gen-otp-img.py's native image.
RRAM_LC_STATE_LABEL = "LIFE_CYCLE: LC_STATE"
# The life cycle partition, and the states that are after CP.
# With CP_DONE set, otp_ctrl sees a second copy of the life cycle partition right behind the first
# one (see rram_ctrl_otp.sv), as LC_STATE1 | TEST_LOCKED6 and LC_TRANSITION_CNT1 | count 16.
RRAM_LC_PARTITION = "LIFE_CYCLE"
RRAM_POST_CP_LC_STATES = ("TEST_LOCKED6", "TEST_UNLOCKED7", "DEV", "PROD", "PROD_END", "RMA",
                          "SCRAP")
# rram_ctrl_pkg::OtpRemapInfoPage holds the relocated OTP partition (rram_ctrl RemapStart and
# RemapSize, which top_earlgrey sets to SECRET0).
RRAM_OTP_REMAP_INFO_PAGE = 7
RRAM_REMAP_PARTITION = "SECRET0"
# The first 8/9 of the page hold the data, the last 1/9 the integrity bytes.
# See RemapIntgInfoStartAddr in rram_ctrl_otp.sv.
RRAM_REMAP_INTG_BYTE_OFFSET = ((RRAM_WORDS_PER_PAGE * RRAM_WORD_BYTES) //
                               (INTG_CHUNK_SIZE // 8 + 1)) * (INTG_CHUNK_SIZE // 8)

# ------------------------------------------------------------------------------
# DO NOT EDIT: edit fixed parameters above instead.
# ------------------------------------------------------------------------------
RRAM_GF_OPERAND_B_MASK = (2**RRAM_WORD_SIZE) - 1
RRAM_GF_OPERAND_A_MASK = (2**RRAM_ADDR_SIZE) - 1
# Create GF(2^128) with irreducible_polynomial = x^128 + x^7 + x^2 + x + 1
RRAM_GF_2_128 = ffield.FField(128,
                              gen=((0x1 << 128) | (0x1 << 7) | (0x1 << 2) |
                                   (0x1 << 1) | 0x1))

# rram_macro.sv's own physical ECC: 8 check bits per 64-bit half (Hamming(72,64) x2), appended
# above the 128 data bits. See _rram_ecc().
RRAM_PHYS_ECC_SIZE = 16  # bits
# ------------------------------------------------------------------------------


def _vmem_format_str(word_size_bits: int) -> str:
    return " {:0" + f"{word_size_bits // 4}" + "X}"


def _rram_ecc(data: int) -> int:
    """Computes rram_macro's own 16-bit physical ECC for a 128-bit RRAM word: two independent
    Hamming(72,64) codes, one per 64-bit half, matching rram_macro.sv's own encode path (two
    prim_secded_hamming_72_64_enc instances, one per half). See
    hw/ip/rram_ctrl/dv/uvm/bkdr/rram_bkdr_helpers.sv's emul_encode_word(), the DV backdoor
    equivalent of this function, for the same layout.

    Returns {ecc_hi[7:0], ecc_lo[7:0]}, to be placed above the 128 data bits.
    """
    data_lo = data & ((1 << 64) - 1)
    data_hi = (data >> 64) & ((1 << 64) - 1)
    # ecc_encode returns {ECC bits, data bits}. The syndrome is the top 8 bits.
    # Except for OTP (only 6 pages), the data partition uses address infection,
    # so we don't expect ECC encoding caching to help.
    codeword_lo, _ = secded_gen.ecc_encode("hamming", 64, data_lo, cache=False)
    codeword_hi, _ = secded_gen.ecc_encode("hamming", 64, data_hi, cache=False)
    ecc_lo = (codeword_lo >> 64) & 0xFF
    ecc_hi = (codeword_hi >> 64) & 0xFF
    return (ecc_hi << 8) | ecc_lo


def _interleave_split(data: int):
    """
    Splits a 128-bit integer into two 64-bit operands.
    operand_a: bits [127, 125, ..., 1]
    operand_b: bits [126, 124, ..., 0]
    """
    operand_a = 0
    operand_b = 0

    # We loop 64 times because we are pulling 64 pairs of bits
    for i in range(64):
        # Extract bit at position (2*i + 1) for operand_a
        bit_a = (data >> (2 * i + 1)) & 1
        operand_a |= (bit_a << i)

        # Extract bit at position (2*i) for operand_b
        bit_b = (data >> (2 * i)) & 1
        operand_b |= (bit_b << i)

    return operand_a, operand_b


def _interleave_combine(operand_a, operand_b):
    """
    Combines two 64-bit operands into a 128-bit integer.
    operand_a provides bits [1, 3, 5, ..., 127]
    operand_b provides bits [0, 2, 4, ..., 126]
    """
    result = 0

    for i in range(64):
        # Place bit i from operand_b at the even position (2*i)
        bit_b = (operand_b >> i) & 1
        result |= (bit_b << (2 * i))

        # Place bit i from operand_a at the odd position (2*i + 1)
        bit_a = (operand_a >> i) & 1
        result |= (bit_a << (2 * i + 1))

    return result


def _xex_scramble(data: int, word_addr: int, rram_addr_key: int,
                  rram_data_key: int) -> int:
    operand_a = word_addr & RRAM_GF_OPERAND_A_MASK
    operand_b = rram_addr_key & RRAM_GF_OPERAND_B_MASK
    mask = RRAM_GF_2_128.Multiply(operand_a, operand_b)
    masked_data = data ^ mask
    # interleave data in two chunks
    masked_data_0, masked_data_1 = _interleave_split(masked_data)
    data_0 = prince.prince(masked_data_0, rram_data_key,
                           RRAM_PRINCE_NUM_HALF_ROUNDS)
    data_1 = prince.prince(masked_data_1, rram_data_key,
                           RRAM_PRINCE_NUM_HALF_ROUNDS)
    # return combined data
    return _interleave_combine(data_0, data_1) ^ mask


def _group_otp_field_labels(labels: List[str]) -> str:
    """Formats a row's distinct "PARTITION: FIELD" labels (see _gen_otp_rram_vmem_lines) into one
    compact comment. otp_ctrl fields aren't sized to fall on 128b (8-native-word) boundaries, so
    one RRAM row commonly spans several fields; grouping by partition and dropping each field
    name's own partition-name prefix.
    """
    fields_by_partition = {}
    for label in labels:
        partition, _, field = label.partition(": ")
        if not field:
            partition, field = None, partition
        elif field.startswith(partition + "_"):
            field = field[len(partition) + 1:]
        fields_by_partition.setdefault(partition, []).append(field)

    return "; ".join(
        ", ".join(fields) if partition is None else f"{partition}: {', '.join(fields)}"
        for partition, fields in fields_by_partition.items())


def _read_otp_native_words(otp_vmem_file: str, otp_data_perm: list):
    """Reads an OTP VMEM image in gen-otp-img.py's native 16b-word format.

    Returns two dicts keyed by native word address: the 16 data bits of each word (without the
    old otp_macro-specific Hamming(22,16) ECC bits), and the "PARTITION: FIELD" label of each word.
    """
    # Open (native-format) OTP VMEM file and read into memory, skipping comment lines.
    try:
        otp_vmem = Path(otp_vmem_file).read_text()
    except IOError:
        raise Exception(f"Unable to open {otp_vmem_file}")

    data_words = {}
    data_word_labels = {}
    for line in re.findall(r"^@.*$", otp_vmem, flags=re.MULTILINE):
        addr_str, val_str = line.split()[:2]
        word_addr = int(addr_str.lstrip("@"), 16)
        word_w_ecc = int(val_str, 16)
        if otp_data_perm:
            # Undo --data-perm before slicing out the data bits below - otherwise they aren't
            # contiguous at word_w_ecc's low end any more.
            word_as_str = format(word_w_ecc, "0" + str(OTP_WORD_SIZE_WECC) + "b")
            word_w_ecc = int(inverse_permute_bits(word_as_str, otp_data_perm), 2)
        data_words[word_addr] = word_w_ecc & (2**OTP_WORD_SIZE - 1)
        label_match = re.search(r"//\s*(.*\S)\s*$", line)
        if label_match:
            data_word_labels[word_addr] = label_match.group(1)
    return data_words, data_word_labels


def _decode_lc_state(data_words: dict, data_word_labels: dict, lc_state_def: Path,
                     top_secret_cfg: dict) -> str:
    """Returns the name of the life cycle state of a native OTP image."""
    with open(lc_state_def, "r") as infile:
        lc_state_cfg = hjson.load(infile)
    lc_ctrl_seed = int(str(top_secret_cfg["seed"]["lc_ctrl_seed"]["value"]), 0)
    lc_st_enc = LcStEnc(lc_state_cfg, lc_ctrl_seed)
    addrs = sorted(addr for addr, label in data_word_labels.items()
                   if label == RRAM_LC_STATE_LABEL)
    value = sum(data_words[addr] << (OTP_WORD_SIZE * k) for k, addr in enumerate(addrs))
    for state in lc_st_enc.config["lc_state"]:
        if lc_st_enc.encode("lc_state", state) == value:
            return state
    raise ValueError("The life cycle state of the OTP image is not a valid encoding.")


def _add_lc_copy1(data_words: dict, data_word_labels: dict, cp_done: bool):
    """Adds the second copy of the life cycle partition right behind the first one.

    After CP, the copy holds the life cycle state of the image.
    Before CP, it is all zero, like on a freshly formed part.
    The image covers it in both cases, so that no RRAM row of the copy stays uninitialized.
    """
    lc_addrs = sorted(addr for addr, label in data_word_labels.items()
                      if label.startswith(RRAM_LC_PARTITION + ":"))
    for addr in lc_addrs:
        copy_addr = addr + len(lc_addrs)
        data_words[copy_addr] = data_words[addr] if cp_done else 0
        data_word_labels[copy_addr] = data_word_labels[addr] + " (copy 1)"


def _gen_info_rram_vmem_lines(data_words: dict, data_word_labels: dict,
                              cp_done: bool) -> List[str]:
    """Returns VMEM lines for the RRAM INFO array, addressed by INFO word address
    (page * RRAM_WORDS_PER_PAGE + word).

    The image is sparse and only holds the rows that a formed part needs:
    - The marker page: DIS_VOL_RAW_UNLOCK is set for every life cycle state except RAW.
      A RAW image stands for a part before CP, which still has the zero view and allows the
      volatile RAW unlock.
      CP_DONE is only set with cp_done, for images that are after CP (TEST_LOCKED6 and later).
    - The OTP relocation page: the SECRET0 partition of the OTP image.
      Its data fills the page from the start, and the Hamming(72,64) integrity byte of each 64b
      chunk follows at the integrity offset, like rram_ctrl_otp.sv and
      rram_ctrl_otp_bkdr_util.sv.

    Every row carries rram_macro.sv's own physical ECC (see _rram_ecc()).
    """
    rows = {}
    comments = {}

    # Marker page.
    # The RAW encoding of the life cycle state is all zero.
    lc_state_addrs = [addr for addr, label in data_word_labels.items()
                      if label == RRAM_LC_STATE_LABEL]
    if not lc_state_addrs:
        raise ValueError(f"The OTP image has no {RRAM_LC_STATE_LABEL} label.")
    is_raw = all(data_words[addr] == 0 for addr in lc_state_addrs)
    marker_base = RRAM_MARKER_INFO_PAGE * RRAM_WORDS_PER_PAGE

    # rram_ctrl writes the markers with the address infection, see marker_word_value() in
    # rram_ctrl_pkg.sv: each 32-bit bus word is XORed with its bus word address.
    def marker_word(word: int) -> int:
        val = RRAM_MARKER_MAGIC
        for i in range(RRAM_WORD_SIZE // 32):
            val ^= ((marker_base + word) * (RRAM_WORD_SIZE // 32) + i) << (32 * i)
        return val

    for word in RRAM_DIS_VOL_RAW_UNLOCK_WORDS:
        rows[marker_base + word] = 0 if is_raw else marker_word(word)
        comments[marker_base + word] = ("DIS_VOL_RAW_UNLOCK (not set, RAW)" if is_raw else
                                        "DIS_VOL_RAW_UNLOCK")
    for word in RRAM_CP_DONE_WORDS:
        rows[marker_base + word] = marker_word(word) if cp_done else 0
        comments[marker_base + word] = "CP_DONE" if cp_done else "CP_DONE (not set)"

    # SECRET0, found through the field labels of the native OTP image.
    secret0_addrs = sorted(addr for addr, label in data_word_labels.items()
                           if label.startswith(RRAM_REMAP_PARTITION + ":"))
    if not secret0_addrs:
        raise ValueError(f"The OTP image has no {RRAM_REMAP_PARTITION} partition labels.")
    word_bytes = OTP_WORD_SIZE // 8
    remap_start = secret0_addrs[0] * word_bytes
    remap_size = len(secret0_addrs) * word_bytes
    chunk_bytes = INTG_CHUNK_SIZE // 8
    if (secret0_addrs[-1] - secret0_addrs[0] + 1 != len(secret0_addrs) or
            remap_start % chunk_bytes or remap_size % chunk_bytes):
        raise ValueError(f"{RRAM_REMAP_PARTITION} must be contiguous and 64-bit aligned.")
    if remap_size > RRAM_REMAP_INTG_BYTE_OFFSET:
        raise ValueError(f"{RRAM_REMAP_PARTITION} does not fit into the relocation page.")

    page_byte_base = RRAM_OTP_REMAP_INFO_PAGE * RRAM_WORDS_PER_PAGE * RRAM_WORD_BYTES
    for rel in range(0, remap_size, chunk_bytes):
        chunk = 0
        for k in range(chunk_bytes // word_bytes):
            native_addr = (remap_start + rel) // word_bytes + k
            chunk |= data_words.get(native_addr, 0) << (k * OTP_WORD_SIZE)
        codeword, _ = secded_gen.ecc_encode("hamming", INTG_CHUNK_SIZE, chunk, cache=False)
        intg = (codeword >> INTG_CHUNK_SIZE) & 0xFF
        for byte_addr, val, size in ((page_byte_base + rel, chunk, chunk_bytes),
                                     (page_byte_base + RRAM_REMAP_INTG_BYTE_OFFSET +
                                      rel // chunk_bytes, intg, 1)):
            row = byte_addr // RRAM_WORD_BYTES
            shift = (byte_addr % RRAM_WORD_BYTES) * 8
            rows[row] = rows.get(row, 0) | (val << shift)
            comments[row] = (f"{RRAM_REMAP_PARTITION}" if size == chunk_bytes else
                             f"{RRAM_REMAP_PARTITION} integrity")

    fmt = _vmem_format_str(RRAM_WORD_SIZE + RRAM_PHYS_ECC_SIZE)
    lines = []
    for addr, val in sorted(rows.items()):
        val |= _rram_ecc(val) << RRAM_WORD_SIZE
        lines.append(f"@{addr:06x}" + str.format(fmt, val) + f"  // {comments[addr]}")
    return lines


def _gen_otp_rram_vmem_lines(data_words: dict, data_word_labels: dict) -> List[str]:
    """Reads an OTP VMEM image (gen-otp-img.py's native 16b-word format, with the old
    otp_macro-specific Hamming(22,16) ECC) and returns VMEM lines placing its content the way
    rram_ctrl_otp.sv expects: 128b data rows plus a separate Hamming(72,64) integrity byte per
    64b chunk in its own page.

    Every emitted row (data and integrity alike) additionally carries rram_macro.sv's own 16-bit
    physical ECC (see _rram_ecc()), making each row a full 144-bit physical codeword instead of a
    bare 128-bit logical word.
    This matches the open-source rram_macro's own physical storage format, so this output can be
    backdoor-loaded directly wherever that format is expected.
    """
    # One RRAM row holds OTP_WORDS_PER_RRAM_WORD native OTP words.
    num_rows = (max(data_words, default=-1) + OTP_WORDS_PER_RRAM_WORD) // OTP_WORDS_PER_RRAM_WORD

    # Round up to a full group of data rows sharing one integrity row (8 data rows per row here),
    # so the last group's data rows are all written.
    rows_per_intg = INTG_BYTES_PER_RRAM_WORD // (RRAM_WORD_SIZE // INTG_CHUNK_SIZE)
    num_rows = ((num_rows + rows_per_intg - 1) // rows_per_intg) * rows_per_intg

    # OTP data must fit into RRAM_OTP_PAGES-1 pages, its integrity bytes into the first page.
    max_data_rows = (RRAM_OTP_PAGES - 1) * RRAM_WORDS_PER_PAGE
    if num_rows > max_data_rows:
        raise ValueError(f"OTP image needs {num_rows} RRAM data rows, but the RRAM OTP region "
                         f"only holds {max_data_rows}; increase rram_ctrl_pkg::TotalOtpBytes.")
    num_intg_rows = (num_rows + rows_per_intg - 1) // rows_per_intg
    if num_intg_rows > RRAM_WORDS_PER_PAGE:
        raise ValueError(f"OTP image needs {num_intg_rows} RRAM integrity rows, but the RRAM "
                         f"integrity page only holds {RRAM_WORDS_PER_PAGE}.")

    rows = {}
    comments = {}
    intg_row_data_addrs = {}
    for row_idx in range(num_rows):
        # Pack OTP_WORDS_PER_RRAM_WORD consecutive native OTP words into one 128b data row.
        row = 0
        row_labels = []
        for k in range(OTP_WORDS_PER_RRAM_WORD):
            native_addr = row_idx * OTP_WORDS_PER_RRAM_WORD + k
            row |= data_words.get(native_addr, 0) << (k * OTP_WORD_SIZE)
            label = data_word_labels.get(native_addr)
            if label and label not in row_labels:
                row_labels.append(label)
        data_row_addr = RRAM_OTP_DATA_START_WORD_ADDR + row_idx
        rows[data_row_addr] = row
        # Name the row after the distinct field(s) its 8 packed OTP words came from - usually one,
        # but a row can straddle several fields when their sizes aren't a multiple of 8 words.
        comments[data_row_addr] = _group_otp_field_labels(row_labels) if row_labels else None

        # Each 128b data row covers two 64b integrity chunks (half 0 = low 64b, half 1 = high
        # 64b). Compute their Hamming(72,64) syndrome and place it in the integrity page.
        for half in range(RRAM_WORD_SIZE // INTG_CHUNK_SIZE):
            chunk = (row >> (half * INTG_CHUNK_SIZE)) & ((1 << INTG_CHUNK_SIZE) - 1)
            # ecc_encode returns {ECC bits, data bits}; the syndrome is the top 8 bits.
            # OTP is not address-infected, but we don't cache encodings as it's very small.
            codeword, _ = secded_gen.ecc_encode("hamming", INTG_CHUNK_SIZE, chunk, cache=False)
            intg = (codeword >> INTG_CHUNK_SIZE) & 0xFF
            # chunk_idx counts 64b chunks from the start of OTP data; it doubles as the byte
            # offset into the integrity page, since that page stores exactly one byte per chunk.
            chunk_idx = row_idx * (RRAM_WORD_SIZE // INTG_CHUNK_SIZE) + half
            intg_row = RRAM_OTP_START_WORD_ADDR + chunk_idx // INTG_BYTES_PER_RRAM_WORD
            byte_idx = chunk_idx % INTG_BYTES_PER_RRAM_WORD
            # Multiple chunks land in the same integrity row - OR the new byte in rather than
            # overwrite, so earlier bytes placed in this same row survive.
            rows[intg_row] = rows.get(intg_row, 0) | (intg << (byte_idx * 8))
            # Track the range of data rows this integrity row protects.
            lo, _ = intg_row_data_addrs.get(intg_row, (data_row_addr, data_row_addr))
            intg_row_data_addrs[intg_row] = (lo, data_row_addr)

    for intg_row, (lo_addr, hi_addr) in intg_row_data_addrs.items():
        comments[intg_row] = f"integrity for data rows 0x{lo_addr:06x}-0x{hi_addr:06x}"

    # Zero-fill the integrity page's unused tail so the file covers the OTP region contiguously.
    # rram_ctrl_otp_bkdr_util.sv skips verifying these rows, so asserting 0 here is safe.
    last_data_row_addr = RRAM_OTP_DATA_START_WORD_ADDR + num_rows - 1
    for addr in range(RRAM_OTP_START_WORD_ADDR, last_data_row_addr + 1):
        if addr not in rows:
            rows[addr] = 0
            comments[addr] = "unused"

    # Emit one VMEM line per RRAM word address touched above (data rows and integrity rows,
    # interleaved in address order since integrity rows sit before the data they cover).
    fmt = _vmem_format_str(RRAM_WORD_SIZE + RRAM_PHYS_ECC_SIZE)
    lines = []
    for addr, val in sorted(rows.items()):
        val |= _rram_ecc(val) << RRAM_WORD_SIZE
        line = f"@{addr:06x}" + str.format(fmt, val)
        if comments.get(addr):
            line += f"  // {comments[addr]}"
        lines.append(line)
    return lines


def _reformat_rram_vmem(
        rram_vmem_file: str,
        scrambling_configs: ScramblingConfigs,
        addr_offset: int = 0) -> List[str]:
    """See _gen_otp_rram_vmem_lines()'s physical-ECC paragraph.
    Same applies here, applied to the firmware data partition's rows instead of OTP's.
    """
    fmt = _vmem_format_str(RRAM_WORD_SIZE + RRAM_PHYS_ECC_SIZE)

    # Open (raw) RRAM VMEM file and read into memory, skipping comment lines.
    try:
        rram_vmem = Path(rram_vmem_file).read_text()
    except IOError:
        raise Exception(f"Unable to open {rram_vmem_file}")
    rram_vmem_lines = re.findall(r"^@.*$", rram_vmem, flags=re.MULTILINE)

    # Add addr-infection and potentially scramble, each RRAM word.
    #
    # `--in-rram-vmem` is produced from a raw (headerless) binary extracted from the firmware
    # ELF, so it is always addressed starting at 0 regardless of which slot the firmware was
    # actually linked for (slot B's linker script places it at the true absolute address, but
    # that address is lost when the ELF is flattened to a raw .bin). `addr_offset` restores the
    # true absolute address before address-infecting/scrambling, since both of those are a
    # function of the word's real physical address in the (unified, slot-agnostic) RRAM array.
    reformatted_vmem_lines = []
    for line in rram_vmem_lines:
        line_items = line.split()
        reformatted_line = ""
        address = None
        address_offset = 0
        addr_hex_digits = None
        data = None
        for item in line_items:
            # Process the address first.
            if re.match(r"^@", item):
                addr_hex_digits = len(item) - 1
                address = int(item.lstrip("@"), 16) + addr_offset
                reformatted_line += f"@{address:0{addr_hex_digits}x}"
                address_offset = 0
            # Process the data words.
            else:
                rram_word_addr = address + address_offset
                if rram_word_addr >= RRAM_OTP_START_WORD_ADDR:
                    raise ValueError(
                        f"RRAM word address 0x{rram_word_addr:x} falls in the "
                        "OTP partition (starting at word address "
                        f"0x{RRAM_OTP_START_WORD_ADDR:x}), which this script "
                        "does not address-infect or scramble. Check "
                        "--in-rram-vmem's word size and offsets.")
                data = int(item, 16)
                # addr infection with word address
                new_data = 0
                for word_idx in range(RRAM_WORD_SIZE // 32):
                    chunk = (data >> (32 * word_idx)) & 0xFFFFFFFF
                    word_addr = ((address + address_offset) * 4) + word_idx
                    new_data |= ((chunk ^ word_addr) << (32 * word_idx))
                data = new_data
                if scrambling_configs.scrambling_enabled:
                    data = _xex_scramble(data, address + address_offset,
                                         scrambling_configs.addr_key,
                                         scrambling_configs.data_key)
                data |= _rram_ecc(data) << RRAM_WORD_SIZE
                reformatted_line += str.format(fmt, data)
                address_offset += 1

        # Append reformatted line to what will be the new output VMEM file.
        reformatted_vmem_lines.append(reformatted_line)

    return reformatted_vmem_lines


def main(argv: List[str]):
    # Parse command line args.
    parser = argparse.ArgumentParser()
    parser.add_argument("--in-rram-vmem",
                        type=str,
                        help="""
                        Input VMEM file to reformat. Required together with --out-rram-vmem
                        unless this invocation is only generating --out-otp-vmem.
                        """)

    parser.add_argument("--in-otp-vmem",
                        type=str,
                        help="Input OTP (VMEM) file to retrieve data from.")
    parser.add_argument('--top-secret-cfg',
                        type=Path,
                        metavar='<path>',
                        required=True,
                        help='''
                        Path to the top secret configuration in Hjson format.
                        ''')
    parser.add_argument("--out-rram-vmem",
                        type=str,
                        help="Output VMEM file. Required together with --in-rram-vmem.")
    parser.add_argument("--out-otp-vmem",
                        type=str,
                        help="""
                        Optional output VMEM file for OTP's own content (data rows plus the
                        Hamming(72,64) integrity page rram_ctrl_otp.sv expects), separate from
                        --out-rram-vmem. Requires --in-otp-vmem. Deliberately not merged into
                        --out-rram-vmem: the firmware image and OTP's image are loaded through
                        different paths and at different times (see rram_ctrl_otp_bkdr_util.sv
                        and hyperdebug.py), and --in-otp-vmem here may not even be the same OTP
                        image a given test actually selects at runtime - it is only meant to
                        supply scrambling-key seeds for the firmware image.
                        """)
    parser.add_argument("--out-info-vmem",
                        type=str,
                        help="""
                        Optional output VMEM file for the RRAM INFO array of a formed part,
                        addressed by INFO word address. Requires --in-otp-vmem. It places the
                        relocated SECRET0 partition of the OTP image in its INFO page, where
                        rram_ctrl_otp.sv reads it. It also sets DIS_VOL_RAW_UNLOCK in the marker
                        page, unless the image is in RAW.
                        """)
    parser.add_argument("--lc-state-def",
                        type=Path,
                        help="""
                        Life cycle state definition (lc_ctrl_state.hjson). With it, an image in
                        TEST_LOCKED6 or a later state is treated as after CP: --out-info-vmem sets
                        CP_DONE, and --out-otp-vmem adds the second copy of the life cycle
                        partition, which otp_ctrl sees once CP_DONE is set. Its count reads as at
                        least 16 then. Without it, CP_DONE is never set.
                        """)
    parser.add_argument("--slot",
                        type=str,
                        choices=["a", "b"],
                        help="""
                        Which firmware slot --in-rram-vmem was linked for. Required together with
                        --in-rram-vmem/--out-rram-vmem: the input is a slot-relative (0-based) raw
                        binary dump, but address-infection and scrambling need the word's true
                        absolute address in the (unified, slot-agnostic) RRAM data partition.
                        Slot A starts at word address 0; slot B starts halfway through the data
                        partition.
                        """)
    parser.add_argument("--otp-data-perm",
                        type=vmem_permutation_string,
                        metavar="<map>",
                        default=[],
                        help="""
                        This is a post-processing option and allows permuting
                        the bit positions before writing the memfile. The bit
                        mapping needs to be supplied as a comma separated list
                        of bit slices, where the numbers refer to the bit
                        positions in the original data word before remapping,
                        for example:

                        "[7:0],[15:8]".

                        The mapping must be bijective - otherwise this will
                        generate an error.
                        """)
    args = parser.parse_args(argv)
    scrambling_configs = ScramblingConfigs()

    # Validate OTP bit permutation configuration.
    if args.otp_data_perm:
        validate_data_perm_option(OTP_WORD_SIZE_WECC, args.otp_data_perm)

    # Read RRAM scrambling configurations (including: enablement, otp_ctrl
    # netlist consts, address and data key seeds) directly from OTP VMEM file.
    if args.in_otp_vmem:
        with open(args.top_secret_cfg, 'r') as infile:
            top_secret_cfg = hjson.load(infile)

        get_otp_ctrl_netlist_consts(top_secret_cfg, scrambling_configs)
        get_scrambling_configs_from_otp(args.in_otp_vmem, args.otp_data_perm,
                                        OTP_NVM_DATA_DEFAULT_CFG_RE,
                                        scrambling_configs)

    # Compute RRAM scrambling keys from seeds.
    if scrambling_configs.scrambling_enabled:
        compute_scrambling_keys(scrambling_configs)

    # Reformat RRAM VMEM file to add address infection and scrambling, unless this invocation is
    # only generating --out-otp-vmem.
    if args.in_rram_vmem or args.out_rram_vmem:
        if not (args.in_rram_vmem and args.out_rram_vmem):
            raise ValueError("--in-rram-vmem and --out-rram-vmem must be given together.")
        if not args.slot:
            raise ValueError("--slot is required together with --in-rram-vmem/--out-rram-vmem.")
        addr_offset = RRAM_SLOT_B_START_WORD_ADDR if args.slot == "b" else 0

        reformatted_vmem_lines = _reformat_rram_vmem(args.in_rram_vmem,
                                                     scrambling_configs,
                                                     addr_offset)

        # Write re-formatted output file. Use binary mode and a large buffer size
        # to improve performance.
        with open(args.out_rram_vmem, "wb", buffering=2097152) as of:
            of.write(("\n".join(reformatted_vmem_lines) + "\n").encode('utf-8'))

    # Parse the native OTP image once, for --out-otp-vmem and --out-info-vmem.
    # An image after CP gets CP_DONE and the second copy of the life cycle partition.
    # Before CP, the second copy is all zero.
    cp_done = False
    if args.in_otp_vmem and (args.out_otp_vmem or args.out_info_vmem):
        data_words, data_word_labels = _read_otp_native_words(args.in_otp_vmem,
                                                              args.otp_data_perm)
        if args.lc_state_def:
            lc_state = _decode_lc_state(data_words, data_word_labels, args.lc_state_def,
                                        top_secret_cfg)
            cp_done = lc_state in RRAM_POST_CP_LC_STATES
        _add_lc_copy1(data_words, data_word_labels, cp_done)

    # Separately, generate OTP's own image (data + integrity page) if requested.
    if args.out_otp_vmem:
        if not args.in_otp_vmem:
            raise ValueError("--out-otp-vmem requires --in-otp-vmem.")
        otp_vmem_lines = _gen_otp_rram_vmem_lines(data_words, data_word_labels)
        with open(args.out_otp_vmem, "wb", buffering=2097152) as of:
            of.write(("\n".join(otp_vmem_lines) + "\n").encode('utf-8'))

    # Separately, generate the INFO array image (markers and relocated SECRET0) if requested.
    if args.out_info_vmem:
        if not args.in_otp_vmem:
            raise ValueError("--out-info-vmem requires --in-otp-vmem.")
        info_vmem_lines = _gen_info_rram_vmem_lines(data_words, data_word_labels, cp_done)
        with open(args.out_info_vmem, "w") as of:
            of.write("\n".join(info_vmem_lines) + "\n")


if __name__ == "__main__":
    main(sys.argv[1:])
