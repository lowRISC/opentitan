#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for gen-otp-rot-auth-json.py (unified 52-byte OTP root slots)."""

import hashlib
import importlib
import unittest

rot_auth = importlib.import_module("gen-otp-rot-auth-json")

# Fixed Known-Answer Test (KAT) key material shared bit-for-bit with
# `sw/device/silicon_creator/rom/sigverify_otp_keys_unittest.cc`.
_KAT_ECDSA_LE = bytes(range(64))
_KAT_SPX_LE = bytes(range(0x80, 0xA0))

# Expected SHA-384 `H_root` digests computed directly from the canonical
# 128-byte preimage specification (Decision D1).
_KAT_ECDSA_ONLY_PREIMAGE = (
    b"OT-ROOT-v1\x00\x00"
    + (0x36353250).to_bytes(4, "little")
    + _KAT_ECDSA_LE
    + (b"\x00" * 48)
)
_KAT_HYBRID_SPX_PURE_PREIMAGE = (
    b"OT-ROOT-v1\x00\x00"
    + (0x75502B48).to_bytes(4, "little")
    + _KAT_ECDSA_LE
    + _KAT_SPX_LE
    + (0x0142410E).to_bytes(4, "little")
    + (b"\x00" * 12)
)
_KAT_HYBRID_SPX_PREHASH_PREIMAGE = (
    b"OT-ROOT-v1\x00\x00"
    + (0x32532B48).to_bytes(4, "little")
    + _KAT_ECDSA_LE
    + _KAT_SPX_LE
    + (0x4694E9CB).to_bytes(4, "little")
    + (b"\x00" * 12)
)


class GenOtpRotAuthJsonTest(unittest.TestCase):

    def test_compute_root_key_commit_ecdsa_only_kat(self):
        commit = rot_auth.compute_root_key_commit(
            rot_auth.KEY_ALG_ECDSA_P256, _KAT_ECDSA_LE
        )
        expected = hashlib.sha384(_KAT_ECDSA_ONLY_PREIMAGE).digest()
        self.assertEqual(len(commit), 48)
        self.assertEqual(commit, expected)
        self.assertEqual(
            commit.hex(),
            "d8e5207fa715b3c3d88f1bd798a4eec9d427c4ad0e022c20"
            "edfc9d410b30758b85e55952693ec5ea86d1c6afe3ed033a",
        )
        # Verify byte-reversal round-trip through OTP HJSON hex literal.
        otp_hex = rot_auth.bytes_to_otp_hex(commit)
        self.assertEqual(rot_auth.parse_hex_to_le_bytes(otp_hex, 48), commit)

    def test_compute_root_key_commit_hybrid_spx_pure_and_prehash_kat(self):
        commit_pure = rot_auth.compute_root_key_commit(
            rot_auth.KEY_ALG_HYBRID_SPX_PURE,
            _KAT_ECDSA_LE,
            _KAT_SPX_LE,
            rot_auth.SPX_CONFIG_ID_SHA2_128S,
        )
        self.assertEqual(
            commit_pure, hashlib.sha384(_KAT_HYBRID_SPX_PURE_PREIMAGE).digest()
        )
        self.assertEqual(
            commit_pure.hex(),
            "edc48d186f4b866b830be8f8bc5607d9fd61be9037bbf842"
            "2e893f8aefba72d7ae647fdb8cd2005ad188afd821545242",
        )

        commit_prehash = rot_auth.compute_root_key_commit(
            rot_auth.KEY_ALG_HYBRID_SPX_PREHASH,
            _KAT_ECDSA_LE,
            _KAT_SPX_LE,
            rot_auth.SPX_CONFIG_ID_SHA2_128S_PREHASH,
        )
        self.assertEqual(
            commit_prehash,
            hashlib.sha384(_KAT_HYBRID_SPX_PREHASH_PREIMAGE).digest(),
        )
        self.assertEqual(
            commit_prehash.hex(),
            "3a7216fddfe838d489803b81cb6316f86220b264ee871baf"
            "2300e59ae9fa6d644cf00e0b9d4c2f6a289aa9e676cf7d17",
        )
        self.assertNotEqual(commit_pure, commit_prehash)

    def test_build_partition_buffer_size_reserved_and_sha256(self):
        key_type_prod = 0x43A839AD
        key_type_test = 0x3FF0C819
        json_in = {
            "partitions": [
                {
                    "name": "ROT_CREATOR_AUTH_CODESIGN",
                    "items": [
                        {
                            "name": "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_TYPE0",
                            "value": hex(key_type_test),
                        },
                        {
                            "name": "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ALG0",
                            "value": hex(rot_auth.KEY_ALG_ECDSA_P256),
                        },
                        {
                            "name": "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ECDSA0",
                            "value": rot_auth.bytes_to_otp_hex(_KAT_ECDSA_LE),
                        },
                        {
                            "name": "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_TYPE2",
                            "value": hex(key_type_prod),
                        },
                        {
                            "name": "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ALG2",
                            "value": hex(rot_auth.KEY_ALG_HYBRID_SPX_PURE),
                        },
                        {
                            "name": "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ECDSA2",
                            "value": rot_auth.bytes_to_otp_hex(_KAT_ECDSA_LE),
                        },
                        {
                            "name": "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_SPX2",
                            "value": rot_auth.bytes_to_otp_hex(_KAT_SPX_LE),
                        },
                        {
                            "name": "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_SPX_CONFIG2",
                            "value": hex(rot_auth.SPX_CONFIG_ID_SHA2_128S),
                        },
                    ],
                }
            ]
        }

        parser = rot_auth.RotCreatorAuthCodesign(json_in)
        buf, digest = parser.build_partition_buffer()
        parser.update_json_with_partition_digest(digest)

        # 4 * 52 B slots + 224 B zero-padded reserved = 432 B.
        self.assertEqual(len(buf), 432)
        self.assertEqual(buf[208:432], b"\x00" * 224)

        # Verify Slot 0 layout: 4 B LE type + 48 B H_root.
        expected_c0 = hashlib.sha384(_KAT_ECDSA_ONLY_PREIMAGE).digest()
        self.assertEqual(buf[0:4], key_type_test.to_bytes(4, "little"))
        self.assertEqual(buf[4:52], expected_c0)

        # Verify blank Slot 1 is 52 zero bytes.
        self.assertEqual(buf[52:104], b"\x00" * 52)

        # Verify Slot 2 layout: 4 B LE type + 48 B hybrid H_root.
        expected_c2 = hashlib.sha384(_KAT_HYBRID_SPX_PURE_PREIMAGE).digest()
        self.assertEqual(buf[104:108], key_type_prod.to_bytes(4, "little"))
        self.assertEqual(buf[108:156], expected_c2)

        # Verify blank Slot 3 is 52 zero bytes.
        self.assertEqual(buf[156:208], b"\x00" * 52)

        # Verify output JSON has stripped temporary builder keys and emitted
        # byte-reversed commits + unreversed BLOCK_SHA2_256_HASH.
        items = {
            item["name"]: item["value"]
            for item in parser.json_data["partitions"][0]["items"]
        }
        self.assertNotIn("ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ALG0", items)
        self.assertNotIn("ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ECDSA0", items)
        self.assertNotIn("ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_SPX2", items)
        self.assertEqual(
            items["ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_COMMIT0"],
            "0x" + bytes(reversed(expected_c0)).hex(),
        )
        self.assertEqual(
            items["ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_COMMIT2"],
            "0x" + bytes(reversed(expected_c2)).hex(),
        )
        self.assertEqual(
            items["ROT_CREATOR_AUTH_CODESIGN_BLOCK_SHA2_256_HASH"],
            "0x" + hashlib.sha256(buf).hexdigest(),
        )

    def test_direct_commit_mode_matches_high_level_mode(self):
        expected_c0 = hashlib.sha384(_KAT_ECDSA_ONLY_PREIMAGE).digest()
        json_in = {
            "partitions": [
                {
                    "name": "ROT_CREATOR_AUTH_CODESIGN",
                    "items": [
                        {
                            "name": "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_TYPE0",
                            "value": "0x43a839ad",
                        },
                        {
                            "name": "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_COMMIT0",
                            "value": "0x" + bytes(reversed(expected_c0)).hex(),
                        },
                    ],
                }
            ]
        }
        parser = rot_auth.RotCreatorAuthCodesign(json_in)
        buf, digest = parser.build_partition_buffer()
        self.assertEqual(buf[4:52], expected_c0)
        self.assertEqual(digest, hashlib.sha256(buf).digest())

    def test_invalid_inputs_rejected(self):
        # Mismatched SPX config vs alg_id.
        with self.assertRaises(ValueError):
            rot_auth.compute_root_key_commit(
                rot_auth.KEY_ALG_HYBRID_SPX_PURE,
                _KAT_ECDSA_LE,
                _KAT_SPX_LE,
                rot_auth.SPX_CONFIG_ID_SHA2_128S_PREHASH,
            )

        # SPX key provided for ECDSA-only alg_id.
        with self.assertRaises(ValueError):
            rot_auth.compute_root_key_commit(
                rot_auth.KEY_ALG_ECDSA_P256,
                _KAT_ECDSA_LE,
                _KAT_SPX_LE,
                rot_auth.SPX_CONFIG_ID_SHA2_128S,
            )

        # Non-zero reserved region rejected.
        with self.assertRaises(ValueError):
            rot_auth.RotCreatorAuthCodesign(
                {
                    "partitions": [
                        {
                            "name": "ROT_CREATOR_AUTH_CODESIGN",
                            "items": [
                                {
                                    "name": "ROT_CREATOR_AUTH_CODESIGN_RESERVED",
                                    "value": "0x1",
                                }
                            ],
                        }
                    ]
                }
            ).build_partition_buffer()


if __name__ == "__main__":
    unittest.main()
