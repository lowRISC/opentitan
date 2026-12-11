#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
r"""Generate ROT creator authentication data from JSON file.

This script validates the 8-slot unified `ROT_CREATOR_AUTH_CODESIGN` partition
and updates the JSON file with the generated
`ROT_CREATOR_AUTH_CODESIGN_BLOCK_SHA2_384_HASH`.

Expected JSON structure:

{
    "partitions": [
        {
            "name": "ROT_CREATOR_AUTH_CODESIGN",
            "items": [
                {
                    "name": "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE0",
                    "value": "0x3368b341"
                },
                {
                    "name": "ROT_CREATOR_AUTH_CODESIGN_KEY0",
                    "value": "0x..."
                }
                ...
            ]
        }
    ]
}

Validation rules enforced:
- No two slots may carry the same non-zero 48-byte key commitment.
- If any slot uses `kSigverifyKeyTypeProdMldsaOnly` (`0x4f4e554e`) and either
  `CREATOR_SW_CFG` is present in the JSON or `--check-prod-gate` is enabled,
  `CREATOR_SW_CFG_SIGVERIFY_SPX_EN` must be set to `0x8d6c8c17`.
"""

import argparse
import binascii
import json

import hjson
from Crypto.Hash import SHA384

_PARTITION_NAME = "ROT_CREATOR_AUTH_CODESIGN"
_CREATOR_SW_CFG_PARTITION = "CREATOR_SW_CFG"
_ALLOW_GATE_ITEM_NAME = "CREATOR_SW_CFG_SIGVERIFY_SPX_EN"

_KEY_TYPE_PREFIX = "ROT_CREATOR_AUTH_CODESIGN_KEY_TYPE"
_KEY_PREFIX = "ROT_CREATOR_AUTH_CODESIGN_KEY"

_STRUCT_ITEM_NAMES = [
    _KEY_TYPE_PREFIX,
    _KEY_PREFIX,
]

_EXPECTED_ITEM_SIZES = {
    _KEY_TYPE_PREFIX: 4,
    _KEY_PREFIX: 48,
}

_SLOT_COUNT = 8

_DIGEST_FIELD_NAME = "ROT_CREATOR_AUTH_CODESIGN_BLOCK_SHA2_384_HASH"

# Must match `kSigverifyKeyTypeProdMldsaOnly` in sigverify_key_types.h and
# `kSigverifyMldsaOnlyAllowGate` in sigverify_otp_keys.h.
_PROD_MLDSA_ONLY_KEY_TYPE = 0x4f4e554e
_MLDSA_ONLY_ALLOW_GATE = 0x8d6c8c17


def _parse_hex_bytes(raw_value) -> bytes:
    """Parse an integer or hex string item value into big-endian bytes."""
    if isinstance(raw_value, int):
        if raw_value < 0:
            raise ValueError(f"Negative OTP item value: {raw_value}")
        if raw_value == 0:
            return b"\x00"
        length = (raw_value.bit_length() + 7) // 8
        return raw_value.to_bytes(length, "big")
    value = str(raw_value).strip()
    if value.startswith(("0x", "0X")):
        value = value[2:]
    if len(value) % 2 == 1:
        value = "0" + value
    return binascii.unhexlify(value)


class RotCreatorAuthCodesign:

    def __init__(self, json_data, check_prod_gate: bool = False):
        self.json_data = json_data
        self.check_prod_gate = check_prod_gate

    def _find_partition(self, partition_name: str):
        for partition in self.json_data.get("partitions", []):
            if partition["name"] == partition_name:
                return partition
        return None

    def get_item_value(self, partition_name: str, item_name: str):
        """Return raw parsed bytes for `item_name` in `partition_name`, or None."""
        partition = self._find_partition(partition_name)
        if partition is None:
            return None
        for item in partition.get("items", []):
            if item["name"] == item_name:
                return _parse_hex_bytes(item["value"])
        return None

    def get_key_value(self, item_name: str):
        """Get the value of an item in `ROT_CREATOR_AUTH_CODESIGN`."""
        return self.get_item_value(_PARTITION_NAME, item_name)

    def upsert_key_value(self, item_name: str, value: str):
        """Update the value of the item if it exists, otherwise add a new item."""
        partition = self._find_partition(_PARTITION_NAME)
        if partition is None:
            raise ValueError(f"Missing {_PARTITION_NAME} partition in input JSON")
        for item in partition["items"]:
            if item["name"] == item_name:
                item["value"] = value
                return
        partition["items"].append({"name": item_name, "value": value})

    def _padded_item_bytes(self, item_prefix: str, slot_idx: int) -> bytes:
        item_name = f"{item_prefix}{slot_idx}"
        value = self.get_key_value(item_name)
        expected_size = _EXPECTED_ITEM_SIZES[item_prefix]
        if value is None:
            return b"\x00" * expected_size
        if len(value) > expected_size:
            raise ValueError(
                f"{item_name} exceeds {expected_size} bytes: {len(value)}")
        padding_length = expected_size - len(value)
        return b"\x00" * padding_length + value

    def validate_slots(self):
        """Validate slot uniqueness and the Prod ML-DSA-only allow gate."""
        seen_commitments = {}
        has_prod_mldsa_only = False

        for i in range(_SLOT_COUNT):
            key_type_bytes = self._padded_item_bytes(_KEY_TYPE_PREFIX, i)
            key_type = int.from_bytes(key_type_bytes, "big")
            commitment = self._padded_item_bytes(_KEY_PREFIX, i)

            if key_type == _PROD_MLDSA_ONLY_KEY_TYPE:
                has_prod_mldsa_only = True

            if any(commitment):
                if commitment in seen_commitments:
                    first = seen_commitments[commitment]
                    raise ValueError(
                        f"Duplicate key commitment in slots {first} and {i}")
                seen_commitments[commitment] = i

        if has_prod_mldsa_only:
            creator_sw_cfg = self._find_partition(_CREATOR_SW_CFG_PARTITION)
            if creator_sw_cfg is not None or self.check_prod_gate:
                gate_bytes = self.get_item_value(_CREATOR_SW_CFG_PARTITION,
                                                 _ALLOW_GATE_ITEM_NAME)
                gate_val = int.from_bytes(gate_bytes,
                                          "big") if gate_bytes is not None else 0
                if gate_val != _MLDSA_ONLY_ALLOW_GATE:
                    raise ValueError(
                        f"Prod ML-DSA-only slot provisioned without "
                        f"{_ALLOW_GATE_ITEM_NAME} == "
                        f"0x{_MLDSA_ONLY_ALLOW_GATE:08x} "
                        f"(got 0x{gate_val:08x})")

    def build_partition_buffer(self):
        """Validate slots and build the 416-byte partition buffer and SHA-384 digest."""
        self.validate_slots()
        partition_buffer = bytearray()
        for i in range(_SLOT_COUNT):
            for item in _STRUCT_ITEM_NAMES:
                bin_data = self._padded_item_bytes(item, i)
                partition_buffer += bin_data[::-1]
        digest = SHA384.new(partition_buffer).digest()
        return partition_buffer, bytes(digest)

    def update_json_with_partition_digest(self, digest):
        """Update the JSON with the partition digest.

        OtpMemImg serializes multi-byte hex items in little-endian byte order,
        so reverse the big-endian SHA-384 digest here to match `hmac_sha384()`
        on device byte-for-byte.
        """
        self.upsert_key_value(_DIGEST_FIELD_NAME, f"0x{digest[::-1].hex()}")


def main():
    parser = argparse.ArgumentParser(
        prog="gen-otp-rot-auth-json",
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('-i',
                        '--input',
                        type=str,
                        metavar='<path>',
                        required=True,
                        help='Input JSON file path.')
    parser.add_argument('-o',
                        '--output',
                        type=str,
                        metavar='<path>',
                        required=True,
                        help='Output JSON file path.')
    parser.add_argument(
        '--check-prod-gate',
        action='store_true',
        help=('Require CREATOR_SW_CFG_SIGVERIFY_SPX_EN == 0x8d6c8c17 whenever '
              'a Prod ML-DSA-only slot is present, even if CREATOR_SW_CFG is '
              'absent from the input JSON.'))
    args = parser.parse_args()
    with open(args.input, 'r') as f:
        json_in = hjson.load(f)

    partition_parser = RotCreatorAuthCodesign(
        json_in, check_prod_gate=args.check_prod_gate)
    _partition_buffer, digest = partition_parser.build_partition_buffer()
    partition_parser.update_json_with_partition_digest(digest)

    with open(args.output, 'w') as f:
        f.write(json.dumps(partition_parser.json_data, indent=4))


if __name__ == "__main__":
    main()
