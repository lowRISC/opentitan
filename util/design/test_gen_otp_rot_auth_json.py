#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for gen-otp-rot-auth-json.py."""

import hashlib
import importlib.util
from pathlib import Path
import unittest


def _load_module():
    script_path = Path(__file__).with_name("gen-otp-rot-auth-json.py")
    spec = importlib.util.spec_from_file_location("gen_otp_rot_auth_json",
                                                  script_path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


gen_rot = _load_module()

_TEST_MLDSA_ONLY = "0x3368b341"
_PROD_MLDSA_ONLY = "0x4f4e554e"
_PROD_HYBRID = "0x1854fe8c"
_ALLOW_GATE = "0x8d6c8c17"


def _make_commitment(seed: int) -> str:
    return "0x" + bytes([(seed + i) & 0xff for i in range(48)]).hex()


class GenOtpRotAuthJsonTest(unittest.TestCase):

    def test_valid_eight_slots_sha384_digest(self):
        items = []
        for i in range(8):
            items.append({
                "name": f"ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE{i}",
                "value": _PROD_HYBRID,
            })
            items.append({
                "name": f"ROT_CREATOR_AUTH_CODESIGN_KEY{i}",
                "value": _make_commitment(i * 17 + 1),
            })
        data = {
            "partitions": [{
                "name": "ROT_CREATOR_AUTH_CODESIGN",
                "items": items,
            }]
        }
        parser = gen_rot.RotCreatorAuthCodesign(data)
        buf, digest = parser.build_partition_buffer()
        self.assertEqual(len(buf), 8 * 52)
        self.assertEqual(digest, hashlib.sha384(buf).digest())

        parser.update_json_with_partition_digest(digest)
        hash_items = [
            it["value"]
            for it in data["partitions"][0]["items"]
            if it["name"] == "ROT_CREATOR_AUTH_CODESIGN_BLOCK_SHA2_384_HASH"
        ]
        self.assertEqual(hash_items, [f"0x{digest[::-1].hex()}"])

    def test_duplicate_nonzero_commitment_rejected(self):
        dup = _make_commitment(0x42)
        data = {
            "partitions": [{
                "name": "ROT_CREATOR_AUTH_CODESIGN",
                "items": [
                    {
                        "name": "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE0",
                        "value": _TEST_MLDSA_ONLY,
                    },
                    {
                        "name": "ROT_CREATOR_AUTH_CODESIGN_KEY0",
                        "value": dup,
                    },
                    {
                        "name": "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE5",
                        "value": _PROD_HYBRID,
                    },
                    {
                        "name": "ROT_CREATOR_AUTH_CODESIGN_KEY5",
                        "value": dup,
                    },
                ],
            }]
        }
        parser = gen_rot.RotCreatorAuthCodesign(data)
        with self.assertRaisesRegex(ValueError, "Duplicate key commitment"):
            parser.build_partition_buffer()

    def test_multiple_blank_slots_allowed(self):
        data = {
            "partitions": [{
                "name": "ROT_CREATOR_AUTH_CODESIGN",
                "items": [
                    {
                        "name": "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE0",
                        "value": _TEST_MLDSA_ONLY,
                    },
                    {
                        "name": "ROT_CREATOR_AUTH_CODESIGN_KEY0",
                        "value": _make_commitment(1),
                    },
                ],
            }]
        }
        parser = gen_rot.RotCreatorAuthCodesign(data)
        buf, _digest = parser.build_partition_buffer()
        self.assertEqual(len(buf), 416)

    def test_prod_mldsa_only_with_allow_gate_accepted(self):
        data = {
            "partitions": [
                {
                    "name": "ROT_CREATOR_AUTH_CODESIGN",
                    "items": [
                        {
                            "name": "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE4",
                            "value": _PROD_MLDSA_ONLY,
                        },
                        {
                            "name": "ROT_CREATOR_AUTH_CODESIGN_KEY4",
                            "value": _make_commitment(9),
                        },
                    ],
                },
                {
                    "name": "CREATOR_SW_CFG",
                    "items": [{
                        "name": "CREATOR_SW_CFG_SIGVERIFY_SPX_EN",
                        "value": _ALLOW_GATE,
                    }],
                },
            ]
        }
        parser = gen_rot.RotCreatorAuthCodesign(data, check_prod_gate=True)
        buf, _digest = parser.build_partition_buffer()
        self.assertEqual(len(buf), 416)

    def test_prod_mldsa_only_without_allow_gate_rejected(self):
        for gate_val in ["0x0", "0x00000739"]:
            data = {
                "partitions": [
                    {
                        "name": "ROT_CREATOR_AUTH_CODESIGN",
                        "items": [
                            {
                                "name": "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE4",
                                "value": _PROD_MLDSA_ONLY,
                            },
                            {
                                "name": "ROT_CREATOR_AUTH_CODESIGN_KEY4",
                                "value": _make_commitment(9),
                            },
                        ],
                    },
                    {
                        "name": "CREATOR_SW_CFG",
                        "items": [{
                            "name": "CREATOR_SW_CFG_SIGVERIFY_SPX_EN",
                            "value": gate_val,
                        }],
                    },
                ]
            }
            parser = gen_rot.RotCreatorAuthCodesign(data)
            with self.assertRaisesRegex(ValueError,
                                        "Prod ML-DSA-only slot provisioned"):
                parser.build_partition_buffer()

    def test_prod_mldsa_only_check_prod_gate_flag_requires_creator_sw_cfg(self):
        data = {
            "partitions": [{
                "name": "ROT_CREATOR_AUTH_CODESIGN",
                "items": [
                    {
                        "name": "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE4",
                        "value": _PROD_MLDSA_ONLY,
                    },
                    {
                        "name": "ROT_CREATOR_AUTH_CODESIGN_KEY4",
                        "value": _make_commitment(9),
                    },
                ],
            }]
        }
        # Without CREATOR_SW_CFG and without check_prod_gate, allowed (overlay mode).
        gen_rot.RotCreatorAuthCodesign(data).build_partition_buffer()
        # With check_prod_gate=True, missing CREATOR_SW_CFG is rejected.
        with self.assertRaisesRegex(ValueError,
                                    "Prod ML-DSA-only slot provisioned"):
            gen_rot.RotCreatorAuthCodesign(
                data, check_prod_gate=True).build_partition_buffer()

    def test_prod_hybrid_only_allows_blank_gate(self):
        data = {
            "partitions": [
                {
                    "name": "ROT_CREATOR_AUTH_CODESIGN",
                    "items": [
                        {
                            "name": "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE6",
                            "value": _PROD_HYBRID,
                        },
                        {
                            "name": "ROT_CREATOR_AUTH_CODESIGN_KEY6",
                            "value": _make_commitment(12),
                        },
                    ],
                },
                {
                    "name": "CREATOR_SW_CFG",
                    "items": [{
                        "name": "CREATOR_SW_CFG_SIGVERIFY_SPX_EN",
                        "value": "0x0",
                    }],
                },
            ]
        }
        parser = gen_rot.RotCreatorAuthCodesign(data, check_prod_gate=True)
        buf, _digest = parser.build_partition_buffer()
        self.assertEqual(len(buf), 416)


if __name__ == "__main__":
    unittest.main()
