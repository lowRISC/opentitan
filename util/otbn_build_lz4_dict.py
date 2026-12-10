#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Greedy LZ4 shared-dictionary builder for OTBN applications.

Given a set of linked OTBN ELF binaries, constructs an uncompressed preset LZ4
dictionary D that minimizes total flash footprint:

    len(D) + sum(len(compress_chunked(app_section, dict=D)))

Candidate dictionary entries are maximal repeated 4-byte-aligned instruction
and data sequences across all input apps and chunks. Selection
uses lazy greedy maximization followed by backward segment pruning and edge
trimming against the exact LZ4 high-compression objective.
"""

import argparse
import heapq
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

import lz4.block
from elftools.elf.elffile import ELFFile  # type: ignore

# LZ4 back-reference offsets are 16-bit (max 65535 bytes).
_LZ4_MAX_OFFSET = 65535
# 4-byte per-chunk header used by util/otbn_build.py.
_CHUNK_HEADER_BYTES = 4


def _build_suffix_array_and_lcp(
        seq: Sequence[int]) -> Tuple[List[int], List[int]]:
    """Build suffix array and Kasai LCP array for an integer sequence."""
    n = len(seq)
    if n == 0:
        return [], []
    if n == 1:
        return [0], [0]

    # Coordinate-compress values to [0..n-1] for fast doubling.
    unique_vals = sorted(set(seq))
    val_to_rank = {v: i for i, v in enumerate(unique_vals)}
    rank = [val_to_rank[v] for v in seq]
    sa = list(range(n))
    k = 1
    while k < n:
        # Sort by (rank[i], rank[i + k]) using Python's Timsort.
        sa.sort(key=lambda i: (rank[i], rank[i + k] if i + k < n else -1))
        new_rank = [0] * n
        r = 0
        prev_key = (rank[sa[0]], rank[sa[0] + k] if sa[0] + k < n else -1)
        for idx in range(1, n):
            i = sa[idx]
            key = (rank[i], rank[i + k] if i + k < n else -1)
            if key != prev_key:
                r += 1
                prev_key = key
            new_rank[i] = r
        rank = new_rank
        if r == n - 1:
            break
        k <<= 1

    # Kasai's O(n) LCP construction.
    lcp = [0] * n
    h = 0
    for i in range(n):
        r = rank[i]
        if r > 0:
            j = sa[r - 1]
            while i + h < n and j + h < n and seq[i + h] == seq[j + h]:
                h += 1
            lcp[r] = h
            if h > 0:
                h -= 1

    return sa, lcp


def _extract_repeated_word_candidates(
    blobs: Sequence[bytes],
    max_cand_words: int = 256,
) -> List[Tuple[bytes, int]]:
    """Find all maximal repeated 4-byte-aligned substrings across blobs.

    Returns a list of (candidate_bytes, occurrence_count) pairs, excluding any
    candidate whose raw upper-bound savings cannot beat storing it once
    uncompressed.
    """
    seq: List[int] = []
    sentinel = -1
    for blob in blobs:
        word_count = len(blob) // 4
        if word_count == 0:
            continue
        seq.extend(struct.unpack_from(f"<{word_count}I", blob, 0))
        seq.append(sentinel)
        sentinel -= 1

    if not seq:
        return []

    sa, lcp = _build_suffix_array_and_lcp(seq)
    n = len(sa)

    # Monotone stack over LCP array finds all maximal LCP intervals (start, lcp_len).
    # Each popped interval represents a substring of length `height` words
    # occurring `count` times in the corpus.
    stack: List[Tuple[int, int]] = []
    cand_counts: Dict[bytes, int] = {}

    def record(pos: int, length_words: int, count: int) -> None:
        if length_words <= 0 or count < 2:
            return
        if length_words > max_cand_words:
            length_words = max_cand_words
        words = seq[pos:pos + length_words]
        # Reject spans containing sentinel values.
        if any(w < 0 for w in words):
            return
        length_bytes = length_words * 4
        # Upper bound on raw savings: each occurrence saves at most (L - 3)
        # bytes vs storing L bytes uncompressed in D.
        if count * (length_bytes - 3) <= length_bytes:
            return
        raw = struct.pack(f"<{length_words}I", *words)
        prev = cand_counts.get(raw, 0)
        if count > prev:
            cand_counts[raw] = count

    for i in range(1, n + 1):
        cur_lcp = lcp[i] if i < n else 0
        start = i - 1
        while stack and stack[-1][1] > cur_lcp:
            prev_start, height = stack.pop()
            count = i - prev_start
            record(sa[prev_start], height, count)
            start = prev_start
        if cur_lcp > 0 and (not stack or stack[-1][1] < cur_lcp):
            stack.append((start, cur_lcp))

    return list(cand_counts.items())


def _extract_elf_sections(elf_path: Path) -> Tuple[bytes, bytes]:
    """Read raw .text (IMEM) and .data (DMEM) bytes from an OTBN ELF."""
    with open(elf_path, "rb") as f:
        elf = ELFFile(f)
        text_sec = elf.get_section_by_name(".text")
        data_sec = elf.get_section_by_name(".data")
        imem = text_sec.data() if text_sec is not None else b""
        dmem = data_sec.data() if data_sec is not None else b""
    return imem, dmem


def _split_chunks(data: bytes, chunk_size: int) -> List[bytes]:
    if not data:
        return []
    return [data[i:i + chunk_size] for i in range(0, len(data), chunk_size)]


def _compress_chunk(chunk: bytes, dictionary: bytes, level: int) -> bytes:
    return lz4.block.compress(
        chunk,
        mode="high_compression",
        compression=level,
        store_size=False,
        dict=dictionary,
    )


def _compress_section_size(data: bytes, dictionary: bytes, chunk_size: int,
                           level: int) -> int:
    """Exact compressed byte length matching util/otbn_build.py compress_chunked."""
    if not data:
        return _CHUNK_HEADER_BYTES
    total = 0
    for chunk in _split_chunks(data, chunk_size):
        total += _CHUNK_HEADER_BYTES + len(
            _compress_chunk(chunk, dictionary, level))
    return total


def _build_gram_index(chunks: Sequence[bytes]) -> Dict[bytes, Set[int]]:
    """Map every 4-byte substring to the set of chunk indices containing it."""
    index: Dict[bytes, Set[int]] = defaultdict(set)
    for idx, chunk in enumerate(chunks):
        for off in range(0, len(chunk) - 3):
            index[chunk[off:off + 4]].add(idx)
    return index


def _affected_chunks(
    gram_index: Dict[bytes, Set[int]],
    chunks: Sequence[bytes],
    dict_tail: bytes,
    cand: bytes,
) -> Set[int]:
    """Return all chunk indices whose LZ4 output could change when appending cand."""
    # Any newly created LZ4 match touching cand has length >= 4, so it contains
    # at least one 4-byte gram from (dict_tail[-3:] + cand).
    tail = dict_tail[-3:]
    span = tail + cand
    affected: Set[int] = set()
    for off in range(0, len(span) - 3):
        hit = gram_index.get(span[off:off + 4])
        if hit:
            affected.update(hit)

    # Appending cand replaces the dict|chunk[0] boundary tail: dict_tail[-3:]
    # is separated from chunk[0] (potentially breaking a cross-boundary match),
    # and (dict_tail + cand)[-3:] becomes adjacent to chunk[0] (potentially
    # creating a new cross-boundary match). Any cross-boundary match spanning
    # tail[-k:] + chunk[:m] (k >= 1, m >= 1, k + m >= 4) contains a 4-byte gram
    # in (tail + chunk[:3]) that occurs inside that chunk.
    new_tail = (tail + cand)[-3:]
    tails = []
    if tail:
        tails.append(tail)
    if new_tail and new_tail != tail:
        tails.append(new_tail)
    if tails:
        for idx, chunk in enumerate(chunks):
            if idx in affected or len(chunk) < 4:
                continue
            prefix = chunk[:3]
            for boundary_tail in tails:
                bspan = boundary_tail + prefix
                for off in range(0, len(bspan) - 3):
                    hit = gram_index.get(bspan[off:off + 4])
                    if hit and idx in hit:
                        affected.add(idx)
                        break
                if idx in affected:
                    break

    return affected


def build_greedy_dictionary(
    chunks: Sequence[bytes],
    candidate_blobs: Sequence[bytes],
    level: int,
    max_dict_size: int,
    enable_prune: bool = True,
    enable_trim: bool = True,
) -> Tuple[bytes, List[bytes]]:
    """Construct an uncompressed LZ4 dictionary via lazy greedy selection."""
    gram_index = _build_gram_index(chunks)
    candidates = _extract_repeated_word_candidates(candidate_blobs)

    cur_lens = [len(_compress_chunk(c, b"", level)) for c in chunks]

    def eval_append_gain(cur_dict: bytes,
                         cand: bytes) -> Tuple[int, Dict[int, int]]:
        """Net flash byte reduction (> 0 is better) from appending cand to cur_dict."""
        new_dict = cur_dict + cand
        affected = _affected_chunks(gram_index, chunks, cur_dict, cand)
        saved = 0
        updated: Dict[int, int] = {}
        for idx in affected:
            new_len = len(_compress_chunk(chunks[idx], new_dict, level))
            if new_len != cur_lens[idx]:
                saved += cur_lens[idx] - new_len
                updated[idx] = new_len
        return saved - len(cand), updated

    # Initial exact evaluation of all candidates against the empty dictionary.
    # Max-heap entries: (-net_gain, -len(cand), cand) for deterministic ties.
    heap: List[Tuple[int, int, bytes]] = []
    for cand, _ in candidates:
        if len(cand) > max_dict_size:
            continue
        net_gain, _ = eval_append_gain(b"", cand)
        if net_gain > 0:
            heapq.heappush(heap, (-net_gain, -len(cand), cand))

    segments: List[bytes] = []
    cur_dict = b""

    # Lazy greedy forward selection (Minoux accelerated greedy).
    while heap:
        neg_est, neg_len, cand = heapq.heappop(heap)
        if len(cur_dict) + len(cand) > max_dict_size:
            continue
        if cand in cur_dict:
            continue

        exact_gain, updated = eval_append_gain(cur_dict, cand)
        if exact_gain <= 0:
            continue

        # If another candidate has a higher upper bound, re-queue this one.
        if heap and exact_gain < -heap[0][0]:
            heapq.heappush(heap, (-exact_gain, neg_len, cand))
            continue

        segments.append(cand)
        cur_dict += cand
        for idx, new_len in updated.items():
            cur_lens[idx] = new_len

    def total_objective(segs: Sequence[bytes]) -> int:
        d = b"".join(segs)
        return len(d) + sum(len(_compress_chunk(c, d, level)) for c in chunks)

    # Recompute exact objective across all chunks before pruning and trimming.
    cur_obj = total_objective(segments)

    # Backward pruning: remove segments rendered redundant by later additions.
    if enable_prune and len(segments) > 1:
        changed = True
        while changed:
            changed = False
            i = 0
            while i < len(segments):
                trial_segs = segments[:i] + segments[i + 1:]
                trial_obj = total_objective(trial_segs)
                if trial_obj <= cur_obj:
                    segments = trial_segs
                    cur_obj = trial_obj
                    changed = True
                else:
                    i += 1

    # Word-level edge trimming: trim leading/trailing 4-byte words from each
    # segment when doing so reduces or preserves total flash size.
    if enable_trim and segments:
        for i in range(len(segments)):
            seg = segments[i]
            # Trim from left in 4-byte steps.
            while len(seg) > 4:
                trial_segs = segments[:i] + [seg[4:]] + segments[i + 1:]
                trial_obj = total_objective(trial_segs)
                if trial_obj <= cur_obj:
                    seg = seg[4:]
                    segments[i] = seg
                    cur_obj = trial_obj
                else:
                    break
            # Trim from right in 4-byte steps.
            while len(seg) > 4:
                trial_segs = segments[:i] + [seg[:-4]] + segments[i + 1:]
                trial_obj = total_objective(trial_segs)
                if trial_obj <= cur_obj:
                    seg = seg[:-4]
                    segments[i] = seg
                    cur_obj = trial_obj
                else:
                    break

    return b"".join(segments), segments


def verify_roundtrip(chunks: Sequence[bytes], dictionary: bytes,
                     level: int) -> None:
    """Verify every chunk decompresses losslessly with the built dictionary."""
    for idx, chunk in enumerate(chunks):
        comp = _compress_chunk(chunk, dictionary, level)
        decomp = lz4.block.decompress(comp,
                                      uncompressed_size=len(chunk),
                                      dict=dictionary)
        if decomp != chunk:
            raise RuntimeError(
                f"Round-trip verification failed for chunk {idx}")


def package_dict_object(
    dict_path: Path,
    dict_name: str,
    dict_bytes: bytes,
    out_obj: Path,
    out_archive: Optional[Path],
) -> None:
    """Package raw dictionary bytes as an RV32 .rodata.otbn.lz4_dict object/archive."""
    rv32_objcopy = os.environ.get("RV32_TOOL_OBJCOPY",
                                  "riscv32-unknown-elf-objcopy")
    rv32_as = os.environ.get("RV32_TOOL_AS", "riscv32-unknown-elf-as")
    rv32_ar = os.environ.get("RV32_TOOL_AR", "riscv32-unknown-elf-ar")

    out_obj.parent.mkdir(parents=True, exist_ok=True)
    if dict_name:
        start_sym = f"_otbn_lz4_dict_{dict_name}_start"
        end_sym = f"_otbn_lz4_dict_{dict_name}_end"
    else:
        start_sym = "_otbn_lz4_dict_start"
        end_sym = "_otbn_lz4_dict_end"

    with tempfile.TemporaryDirectory() as tmpdir:
        if not dict_bytes:
            # objcopy -I binary rejects empty files; assemble an empty section.
            empty_s = Path(tmpdir) / "empty_dict.s"
            empty_s.write_text('.section .rodata.otbn.lz4_dict, "a"\n'
                               ".balign 4\n"
                               f".globl {start_sym}\n"
                               f".globl {end_sym}\n"
                               f"{start_sym}:\n"
                               f"{end_sym}:\n")
            subprocess.run(
                [
                    rv32_as,
                    "-mno-relax",
                    "-mno-arch-attr",
                    "-mabi=ilp32",
                    "-march=rv32i",
                    "-o",
                    str(out_obj),
                    str(empty_s),
                ],
                check=True,
            )
        else:
            tmp_obj = Path(tmpdir) / "dict_raw.o"
            subprocess.run(
                [
                    rv32_objcopy,
                    "-I",
                    "binary",
                    "-O",
                    "elf32-littleriscv",
                    "-B",
                    "riscv",
                    str(dict_path),
                    str(tmp_obj),
                ],
                check=True,
            )
            sym_base = "_binary_" + re.sub(r"[^a-zA-Z0-9]", "_",
                                           str(dict_path))
            subprocess.run(
                [
                    rv32_objcopy,
                    "--rename-section",
                    ".data=.rodata.otbn.lz4_dict,alloc,load,readonly,data,contents",
                    "--set-section-alignment",
                    ".rodata.otbn.lz4_dict=4",
                    "--redefine-sym",
                    f"{sym_base}_start={start_sym}",
                    "--redefine-sym",
                    f"{sym_base}_end={end_sym}",
                    "--strip-symbol",
                    f"{sym_base}_size",
                    str(tmp_obj),
                    str(out_obj),
                ],
                check=True,
            )

    if out_archive is not None:
        out_archive.parent.mkdir(parents=True, exist_ok=True)
        if out_archive.exists():
            out_archive.unlink()
        subprocess.run(
            [rv32_ar, "rcs", str(out_archive),
             str(out_obj)], check=True)


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "--output-dict",
        "-o",
        required=True,
        help="Path to write the generated raw LZ4 dictionary binary.",
    )
    parser.add_argument(
        "--output-report",
        required=False,
        help="Optional path to write a JSON comparison report.",
    )
    parser.add_argument(
        "--dict-name",
        default="",
        required=False,
        help="Optional symbol name stem for _otbn_lz4_dict_<name>_{start,end}; "
        "omit for canonical _otbn_lz4_dict_{start,end} symbols.",
    )
    parser.add_argument(
        "--output-obj",
        required=False,
        help="Optional path to write an embeddable RV32 .o containing the "
        "dictionary in .rodata.otbn.lz4_dict.",
    )
    parser.add_argument(
        "--output-archive",
        required=False,
        help=
        "Optional path to write a static archive (.a) wrapping --output-obj.",
    )
    parser.add_argument(
        "--chunk-size",
        type=int,
        default=1024,
        help="Compression chunk size in bytes (default: %(default)s).",
    )
    parser.add_argument(
        "--compression-level",
        type=int,
        default=9,
        help="LZ4 HC compression level 1..12 (default: %(default)s).",
    )
    parser.add_argument(
        "--max-dict-size",
        type=int,
        default=None,
        help="Maximum dictionary size in bytes (default: 65535 - chunk_size).",
    )
    parser.add_argument(
        "elf_files",
        nargs="+",
        type=Path,
        metavar="ELF_FILE",
        help="Linked OTBN .elf files to train the shared dictionary on.",
    )
    args = parser.parse_args()

    max_dict_size = args.max_dict_size
    if max_dict_size is None:
        max_dict_size = _LZ4_MAX_OFFSET - args.chunk_size
    if max_dict_size > _LZ4_MAX_OFFSET - args.chunk_size:
        raise ValueError(
            f"max_dict_size ({max_dict_size}) exceeds LZ4 reachable window "
            f"({_LZ4_MAX_OFFSET - args.chunk_size})")

    app_data: List[Tuple[str, bytes, bytes]] = []
    chunks: List[bytes] = []
    candidate_blobs: List[bytes] = []
    for elf_path in args.elf_files:
        imem, dmem = _extract_elf_sections(elf_path)
        app_data.append((elf_path.stem, imem, dmem))
        chunks.extend(_split_chunks(imem, args.chunk_size))
        candidate_blobs.append(imem)
        if dmem:
            chunks.extend(_split_chunks(dmem, args.chunk_size))
            candidate_blobs.append(dmem)

    dictionary, segments = build_greedy_dictionary(
        chunks=chunks,
        candidate_blobs=candidate_blobs,
        level=args.compression_level,
        max_dict_size=max_dict_size,
    )
    verify_roundtrip(chunks, dictionary, args.compression_level)

    out_dict = Path(args.output_dict)
    out_dict.parent.mkdir(parents=True, exist_ok=True)
    out_dict.write_bytes(dictionary)

    if args.output_obj or args.output_archive:
        if not args.output_obj:
            raise ValueError("--output-archive requires --output-obj")
        package_dict_object(
            dict_path=out_dict,
            dict_name=args.dict_name,
            dict_bytes=dictionary,
            out_obj=Path(args.output_obj),
            out_archive=Path(args.output_archive)
            if args.output_archive else None,
        )

    # Build comparison report.
    per_app = []
    tot_imem_raw = tot_dmem_raw = 0
    tot_base_imem = tot_base_dmem = 0
    tot_dict_imem = tot_dict_dmem = 0
    for app_name, imem, dmem in app_data:
        base_imem = _compress_section_size(imem, b"", args.chunk_size,
                                           args.compression_level)
        base_dmem = _compress_section_size(dmem, b"", args.chunk_size,
                                           args.compression_level)
        dict_imem = _compress_section_size(imem, dictionary, args.chunk_size,
                                           args.compression_level)
        dict_dmem = _compress_section_size(dmem, dictionary, args.chunk_size,
                                           args.compression_level)
        per_app.append({
            "app":
            app_name,
            "imem_raw":
            len(imem),
            "dmem_raw":
            len(dmem),
            "baseline_imem_compressed":
            base_imem,
            "baseline_dmem_compressed":
            base_dmem,
            "baseline_total":
            base_imem + base_dmem,
            "dict_imem_compressed":
            dict_imem,
            "dict_dmem_compressed":
            dict_dmem,
            "dict_total":
            dict_imem + dict_dmem,
            "saved_bytes": (base_imem + base_dmem) - (dict_imem + dict_dmem),
        })
        tot_imem_raw += len(imem)
        tot_dmem_raw += len(dmem)
        tot_base_imem += base_imem
        tot_base_dmem += base_dmem
        tot_dict_imem += dict_imem
        tot_dict_dmem += dict_dmem

    baseline_total = tot_base_imem + tot_base_dmem
    dict_apps_total = tot_dict_imem + tot_dict_dmem
    dict_plus_apps_total = len(dictionary) + dict_apps_total
    report = {
        "chunk_size": args.chunk_size,
        "compression_level": args.compression_level,
        "dict_size_bytes": len(dictionary),
        "num_segments": len(segments),
        "segment_sizes": [len(s) for s in segments],
        "raw_imem_total": tot_imem_raw,
        "raw_dmem_total": tot_dmem_raw,
        "baseline_total": baseline_total,
        "dict_apps_total": dict_apps_total,
        "dict_plus_apps_total": dict_plus_apps_total,
        "net_saved_bytes": baseline_total - dict_plus_apps_total,
        "per_app": per_app,
    }

    if args.output_report:
        out_report = Path(args.output_report)
        out_report.parent.mkdir(parents=True, exist_ok=True)
        out_report.write_text(json.dumps(report, indent=2) + "\n")

    return 0


if __name__ == "__main__":
    sys.exit(main())
