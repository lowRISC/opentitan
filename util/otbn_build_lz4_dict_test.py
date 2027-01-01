# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for util/otbn_build_lz4_dict.py."""

import random
import struct
import sys
import unittest
from unittest import mock

import otbn_build_lz4_dict as dict_builder


def _words_to_bytes(words):
    return struct.pack(f"<{len(words)}I", *words)


def _unique_words(rng, count):
    """Generate `count` distinct pseudorandom 32-bit words."""
    words = []
    seen = set()
    while len(words) < count:
        w = rng.getrandbits(32)
        if w not in seen:
            seen.add(w)
            words.append(w)
    return words


def _objective(chunks, dictionary, level):
    return len(dictionary) + sum(
        len(dict_builder._compress_chunk(c, dictionary, level))
        for c in chunks)


class TestSuffixArrayAndCandidates(unittest.TestCase):

    def _ref_sa_lcp(self, seq):
        n = len(seq)
        sa = sorted(range(n), key=lambda i: seq[i:])
        lcp = [0] * n
        for r in range(1, n):
            a, b = sa[r - 1], sa[r]
            h = 0
            while a + h < n and b + h < n and seq[a + h] == seq[b + h]:
                h += 1
            lcp[r] = h
        return sa, lcp

    def test_suffix_array_and_lcp_edge_cases(self):
        cases = [
            [],
            [42],
            [7, 7, 7, 7, 7],
            [1, 2, 3, 1, 2, 3, 1, 2],
            [5, 4, 3, 2, 1, 0],
            [10, 20, -1, 10, 20, -2, 20, 10],
        ]
        for seq in cases:
            sa, lcp = dict_builder._build_suffix_array_and_lcp(seq)
            ref_sa, ref_lcp = self._ref_sa_lcp(seq)
            self.assertEqual(sa, ref_sa, msg=f"SA mismatch for {seq}")
            self.assertEqual(lcp, ref_lcp, msg=f"LCP mismatch for {seq}")

    def test_suffix_array_and_lcp_random(self):
        rng = random.Random(12345)
        for _ in range(20):
            seq = [rng.randint(0, 4) for _ in range(rng.randint(2, 60))]
            sa, lcp = dict_builder._build_suffix_array_and_lcp(seq)
            ref_sa, ref_lcp = self._ref_sa_lcp(seq)
            self.assertEqual(sa, ref_sa)
            self.assertEqual(lcp, ref_lcp)

    def test_extract_candidates_respects_blob_boundaries(self):
        # Two blobs share a 4-word sequence at their seam if concatenated, but
        # each blob individually has unique words; no candidate may cross the
        # sentinel separating blobs.
        w = list(range(100, 112))
        blob_a = _words_to_bytes(w[0:4] + w[4:6])
        blob_b = _words_to_bytes(w[6:8] + w[4:6])
        blob_c = _words_to_bytes(w[6:8] + w[8:12])
        cands = dict_builder._extract_repeated_word_candidates(
            [blob_a, blob_b, blob_c])
        cand_map = dict(cands)
        # w[4:6] appears twice (end of a, end of b): L=8, 2*(8-3)=10 > 8 -> kept.
        self.assertIn(_words_to_bytes(w[4:6]), cand_map)
        self.assertEqual(cand_map[_words_to_bytes(w[4:6])], 2)
        # w[6:8] appears twice (start of b, start of c) -> kept.
        self.assertIn(_words_to_bytes(w[6:8]), cand_map)
        # Cross-blob span w[4:8] must NOT appear.
        self.assertNotIn(_words_to_bytes(w[4:8]), cand_map)

    def test_extract_candidates_filters_unprofitable_and_caps_length(self):
        # A single 4-byte word occurring 4 times has upper bound 4*(4-3)=4 <= 4
        # (filtered out); occurring 5 times has 5*(4-3)=5 > 4 (kept).
        w4 = _words_to_bytes([0x11223344])
        w5 = _words_to_bytes([0x55667788])
        sep = _words_to_bytes(list(range(1, 30)))
        blobs = [w4 + sep[i * 4:(i + 1) * 4] for i in range(4)]
        blobs += [w5 + sep[(i + 10) * 4:(i + 11) * 4] for i in range(5)]
        cand_map = dict(dict_builder._extract_repeated_word_candidates(blobs))
        self.assertNotIn(w4, cand_map)
        self.assertIn(w5, cand_map)
        self.assertEqual(cand_map[w5], 5)

        # Length cap at max_cand_words.
        long_seq = _words_to_bytes(list(range(1000, 1020)))
        cands = dict_builder._extract_repeated_word_candidates(
            [long_seq, long_seq], max_cand_words=8)
        self.assertTrue(cands)
        for raw, _ in cands:
            self.assertLessEqual(len(raw), 8 * 4)


class TestAffectedChunks(unittest.TestCase):

    def test_broken_cross_boundary_match_is_detected(self):
        # Craft a chunk that shares NO 4-gram with (cur_dict[-3:] + cand),
        # but has a forward cross-boundary match starting at cur_dict[-4:] and
        # extending into chunk[:8] that breaks when cand is appended.
        cur_dict = bytes([0x10, 0x11, 0x12, 0x13, 0xA1, 0xA2, 0xA3, 0xA4])
        prefix = bytes([0xB1, 0xB2, 0xB3, 0xB4, 0xB5, 0xB6, 0xB7, 0xB8])
        filler1 = bytes(range(0x30, 0x50))
        filler2 = bytes(range(0x50, 0x70))
        seam_pat = cur_dict[-4:] + prefix
        chunk = prefix + filler1 + seam_pat + filler2

        cand = bytes([0xC1, 0xC2, 0xC3, 0xC4, 0xC5, 0xC6, 0xC7, 0xC8])
        # Double check: chunk shares no 4-gram with (cur_dict[-3:] + cand).
        span = cur_dict[-3:] + cand
        for off in range(len(span) - 3):
            self.assertNotIn(span[off:off + 4], chunk)

        # Confirm appending cand actually breaks the cross-boundary match.
        len_before = len(dict_builder._compress_chunk(chunk, cur_dict, 9))
        len_after = len(dict_builder._compress_chunk(chunk, cur_dict + cand,
                                                     9))
        self.assertGreater(len_after, len_before)

        chunks = [chunk]
        gram_index = dict_builder._build_gram_index(chunks)
        affected = dict_builder._affected_chunks(gram_index, chunks, cur_dict,
                                                 cand)
        self.assertIn(0, affected)

    def test_newly_created_cross_boundary_match_is_detected(self):
        # Craft a chunk sharing NO 4-gram with (cur_dict[-3:] + cand), where
        # (cur_dict + cand)[-3:] + chunk[:3] contains a 4-gram present in chunk.
        prefix = bytes([0xD1, 0xD2, 0xD3, 0xD4, 0xD5, 0xD6])
        cand = bytes([0xE1, 0xE2, 0xE3, 0xE4, 0xE5, 0xE6, 0xE7, 0xE8])
        seam_pat = cand[-3:] + prefix
        filler1 = bytes(range(0x20, 0x40))
        filler2 = bytes(range(0x40, 0x60))
        chunk = prefix + filler1 + seam_pat + filler2

        for cur_dict in (b"", bytes([0x01, 0x02, 0x03, 0x04])):
            span = cur_dict[-3:] + cand
            for off in range(len(span) - 3):
                self.assertNotIn(span[off:off + 4], chunk)

            chunks = [chunk]
            gram_index = dict_builder._build_gram_index(chunks)
            affected = dict_builder._affected_chunks(gram_index, chunks,
                                                     cur_dict, cand)
            self.assertIn(0, affected)

    def test_seam_cur_dict_to_cand_match_is_detected(self):
        cur_dict = bytes([0x11, 0x22, 0x33, 0x44])
        cand = bytes([0x55, 0x66, 0x77, 0x88])
        # Chunk contains cur_dict[-2:] + cand[:2] + filler, matching across the
        # cur_dict|cand seam without matching cur_dict or cand alone.
        seam = cur_dict[-2:] + cand[:2]
        chunk = bytes(range(0x90, 0xA0)) + seam + bytes(range(0xA0, 0xB0))
        chunks = [chunk]
        gram_index = dict_builder._build_gram_index(chunks)
        affected = dict_builder._affected_chunks(gram_index, chunks, cur_dict,
                                                 cand)
        self.assertIn(0, affected)

    def test_affected_chunks_matches_exact_oracle(self):
        # Differential test: over a diverse set of chunks and candidate appends,
        # every chunk whose compressed length actually changes must be reported.
        rng = random.Random(2026)
        alphabet = [
            bytes([rng.randrange(256) for _ in range(4)]) for _ in range(16)
        ]
        chunks = []
        for _ in range(20):
            # Mix shared 4-byte words and unique bytes to trigger interior and
            # cross-boundary matches.
            parts = []
            for _ in range(24):
                if rng.random() < 0.6:
                    parts.append(rng.choice(alphabet))
                else:
                    parts.append(bytes([rng.randrange(256) for _ in range(4)]))
            chunks.append(b"".join(parts))

        gram_index = dict_builder._build_gram_index(chunks)
        cur_dict = b""
        for _ in range(12):
            cand = b"".join(rng.choices(alphabet, k=rng.randint(1, 5)))
            affected = dict_builder._affected_chunks(gram_index, chunks,
                                                     cur_dict, cand)
            new_dict = cur_dict + cand
            for idx, chunk in enumerate(chunks):
                old_len = len(dict_builder._compress_chunk(chunk, cur_dict, 9))
                new_len = len(dict_builder._compress_chunk(chunk, new_dict, 9))
                if new_len != old_len:
                    self.assertIn(
                        idx,
                        affected,
                        msg=
                        f"Chunk {idx} changed ({old_len}->{new_len}) but was missed",
                    )
            cur_dict = new_dict


class TestGreedyDictionaryBuilder(unittest.TestCase):

    def test_repeated_corpus_saves_space_and_is_deterministic(self):
        rng = random.Random(7)
        shared_a = _words_to_bytes(_unique_words(rng, 40))
        shared_b = _words_to_bytes(_unique_words(rng, 32))
        shared_c = _words_to_bytes(_unique_words(rng, 24))

        apps = []
        for _ in range(4):
            pad1 = _words_to_bytes(_unique_words(rng, 30))
            pad2 = _words_to_bytes(_unique_words(rng, 30))
            pad3 = _words_to_bytes(_unique_words(rng, 30))
            apps.append(pad1 + shared_a + pad2 + shared_b + pad3 + shared_c)

        chunks = []
        for app in apps:
            chunks.extend(dict_builder._split_chunks(app, 1024))

        base_obj = _objective(chunks, b"", 9)
        d1, segs1 = dict_builder.build_greedy_dictionary(
            chunks=chunks,
            candidate_blobs=apps,
            level=9,
            max_dict_size=4096,
        )
        d2, segs2 = dict_builder.build_greedy_dictionary(
            chunks=chunks,
            candidate_blobs=apps,
            level=9,
            max_dict_size=4096,
        )

        self.assertEqual(d1, d2)
        self.assertEqual(segs1, segs2)
        self.assertGreater(len(d1), 0)
        self.assertLessEqual(len(d1), 4096)

        dict_obj = _objective(chunks, d1, 9)
        self.assertLess(dict_obj, base_obj)
        # All 3 shared blocks (96 words = 384 B) repeated 4x should save > 600 B.
        self.assertGreater(base_obj - dict_obj, 600)
        dict_builder.verify_roundtrip(chunks, d1, 9)

    def test_incompressible_unique_corpus_produces_empty_dict(self):
        rng = random.Random(99)
        words = _unique_words(rng, 400)
        blobs = [
            _words_to_bytes(words[i * 100:(i + 1) * 100]) for i in range(4)
        ]
        chunks = []
        for b in blobs:
            chunks.extend(dict_builder._split_chunks(b, 1024))

        dictionary, segments = dict_builder.build_greedy_dictionary(
            chunks=chunks,
            candidate_blobs=blobs,
            level=9,
            max_dict_size=4096,
        )
        self.assertEqual(dictionary, b"")
        self.assertEqual(segments, [])

    def test_max_dict_size_is_enforced(self):
        rng = random.Random(314)
        shared1 = _words_to_bytes(_unique_words(rng, 40))
        shared2 = _words_to_bytes(_unique_words(rng, 40))
        blobs = [
            _words_to_bytes(_unique_words(rng, 16)) + shared1 + shared2
            for _ in range(4)
        ]
        chunks = [b for b in blobs]
        dictionary, _ = dict_builder.build_greedy_dictionary(
            chunks=chunks,
            candidate_blobs=blobs,
            level=9,
            max_dict_size=64,
        )
        self.assertLessEqual(len(dictionary), 64)
        self.assertLessEqual(_objective(chunks, dictionary, 9),
                             _objective(chunks, b"", 9))

    def test_backward_pruning_removes_subsumed_segment(self):
        # Construct a corpus where:
        #   - S = a_tail (12 B) + b_head (12 B) = 24 B appears 20x -> picked 1st.
        #   - A = a_head (20 B) + a_tail (12 B) = 32 B appears 8x -> picked 2nd
        #     (merging two matches saves 8*3 = 24 B > 12 B extra dict cost,
        #     beating a_head alone).
        #   - B = b_head (12 B) + b_tail (20 B) = 32 B appears 7x -> picked 3rd
        #     (merging saves 7*3 = 21 B > 12 B, beating b_tail alone).
        # Forward selection yields [S, A, B]. Once A and B are adjacent in D,
        # A + B contains a_tail + b_head == S across their seam, making the
        # earlier standalone S segment completely redundant. Backward pruning
        # drops S and saves len(S) = 24 B.
        rng = random.Random(2718)
        a_head = _words_to_bytes(_unique_words(rng, 5))
        a_tail = _words_to_bytes(_unique_words(rng, 3))
        b_head = _words_to_bytes(_unique_words(rng, 3))
        b_tail = _words_to_bytes(_unique_words(rng, 5))

        s_seg = a_tail + b_head
        a_seg = a_head + a_tail
        b_seg = b_head + b_tail

        blobs = []
        for _ in range(20):
            blobs.append(
                _words_to_bytes(_unique_words(rng, 16)) + s_seg +
                _words_to_bytes(_unique_words(rng, 4)))
        for _ in range(8):
            blobs.append(
                _words_to_bytes(_unique_words(rng, 16)) + a_seg +
                _words_to_bytes(_unique_words(rng, 4)))
        for _ in range(7):
            blobs.append(
                _words_to_bytes(_unique_words(rng, 16)) + b_seg +
                _words_to_bytes(_unique_words(rng, 4)))

        chunks = list(blobs)
        d_no_prune, segs_no_prune = dict_builder.build_greedy_dictionary(
            chunks=chunks,
            candidate_blobs=blobs,
            level=9,
            max_dict_size=4096,
            enable_prune=False,
            enable_trim=False,
        )
        d_pruned, segs_pruned = dict_builder.build_greedy_dictionary(
            chunks=chunks,
            candidate_blobs=blobs,
            level=9,
            max_dict_size=4096,
            enable_prune=True,
            enable_trim=False,
        )
        self.assertLess(
            len(segs_pruned),
            len(segs_no_prune),
            msg=f"no_prune={[len(s) for s in segs_no_prune]}, "
            f"pruned={[len(s) for s in segs_pruned]}",
        )
        self.assertLess(
            _objective(chunks, d_pruned, 9),
            _objective(chunks, d_no_prune, 9),
        )
        dict_builder.verify_roundtrip(chunks, d_pruned, 9)

    def test_edge_trimming_trims_redundant_boundary_words(self):
        # Construct a corpus where `edge_l + core + edge_r` (1 + 20 + 1 words)
        # repeats across 2 chunks (so it is extracted and selected as a single
        # candidate), while in chunk 1 `edge_l` and `edge_r` are already
        # covered by longer intra-chunk matches (`pre + edge_l` and
        # `edge_r + post`). Trimming those 4-byte outer words shrinks D without
        # hurting total flash size (and saves bytes when edge matches in chunk 0).
        rng = random.Random(1618)
        pre = _words_to_bytes(_unique_words(rng, 6))
        post = _words_to_bytes(_unique_words(rng, 6))
        edge_l = _words_to_bytes(_unique_words(rng, 1))
        core = _words_to_bytes(_unique_words(rng, 20))
        edge_r = _words_to_bytes(_unique_words(rng, 1))

        # Chunk 0: edge_l and edge_r also appear earlier in chunk 0 (each as a
        # 4-byte match costing 3 B vs 4 B stored in D).
        p0 = _words_to_bytes(_unique_words(rng, 10))
        p1 = _words_to_bytes(_unique_words(rng, 10))
        p2 = _words_to_bytes(_unique_words(rng, 10))
        chunk0 = p0 + edge_l + p1 + edge_r + p2 + edge_l + core + edge_r

        # Chunk 1: pre + edge_l and edge_r + post repeat earlier in chunk 1,
        # so intra-chunk matches already subsume both outer words.
        q0 = _words_to_bytes(_unique_words(rng, 10))
        q1 = _words_to_bytes(_unique_words(rng, 10))
        q2 = _words_to_bytes(_unique_words(rng, 10))
        chunk1 = (q0 + pre + edge_l + q1 + edge_r + post + q2 + pre + edge_l +
                  core + edge_r + post)

        blobs = [chunk0, chunk1]
        chunks = list(blobs)
        d_no_trim, _ = dict_builder.build_greedy_dictionary(
            chunks=chunks,
            candidate_blobs=blobs,
            level=9,
            max_dict_size=4096,
            enable_prune=True,
            enable_trim=False,
        )
        d_trimmed, _ = dict_builder.build_greedy_dictionary(
            chunks=chunks,
            candidate_blobs=blobs,
            level=9,
            max_dict_size=4096,
            enable_prune=True,
            enable_trim=True,
        )
        self.assertLess(len(d_trimmed), len(d_no_trim))
        self.assertLessEqual(
            _objective(chunks, d_trimmed, 9),
            _objective(chunks, d_no_trim, 9),
        )
        dict_builder.verify_roundtrip(chunks, d_trimmed, 9)


class TestHelpersAndCli(unittest.TestCase):

    def test_compress_section_size_empty_and_multichunk(self):
        self.assertEqual(
            dict_builder._compress_section_size(b"", b"", 1024, 9),
            dict_builder._CHUNK_HEADER_BYTES,
        )
        data = bytes(range(256)) * 6  # 1536 bytes -> 2 chunks at 1024
        expected = (4 +
                    len(dict_builder._compress_chunk(data[:1024], b"", 9)) +
                    4 + len(dict_builder._compress_chunk(data[1024:], b"", 9)))
        self.assertEqual(
            dict_builder._compress_section_size(data, b"", 1024, 9),
            expected,
        )

    def test_verify_roundtrip_raises_on_mismatch(self):
        chunks = [b"ABCD" * 16]
        with mock.patch.object(dict_builder.lz4.block,
                               "decompress",
                               return_value=b"WRONG"):
            with self.assertRaises(RuntimeError):
                dict_builder.verify_roundtrip(chunks, b"", 9)

    def test_main_rejects_excessive_max_dict_size(self):
        argv = [
            "otbn_build_lz4_dict.py",
            "--output-dict=/tmp/unused.dict",
            "--chunk-size=1024",
            "--max-dict-size=65000",
            "nonexistent.elf",
        ]
        with mock.patch.object(sys, "argv", argv):
            with self.assertRaises(ValueError):
                dict_builder.main()


if __name__ == "__main__":
    unittest.main()
