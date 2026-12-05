#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
r"""Generate ROT creator authentication data from JSON file.

This script builds the unified 52-byte root key commitment slots in
`ROT_CREATOR_AUTH_CODESIGN` and updates the JSON file with
`ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_COMMIT{0..3}` and
`ROT_CREATOR_AUTH_CODESIGN_BLOCK_SHA2_256_HASH`.

Each slot `i` (`0..3`) in `ROT_CREATOR_AUTH_CODESIGN` is 52 bytes in OTP SRAM:
  - `ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_TYPE{i}`   (4 B, little-endian uint32)
  - `ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_COMMIT{i}` (48 B, SHA-384 `H_root`)

followed by 224 bytes of zero-filled `ROT_CREATOR_AUTH_CODESIGN_RESERVED`
(432 bytes total hashed by SHA-256 into `BLOCK_SHA2_256_HASH`).

Canonical 128-byte `H_root` preimage:
  - `[0..11]`  (12 B): `"OT-ROOT-v1\0\0"`
  - `[12..15]` (4 B LE): `alg_id` (`0x36353250` P256, `0x75502b48` H+Pu,
                         `0x32532b48` H+S2)
  - `[16..79]` (64 B): `ecdsa_p256_public_key_t` in Ibex LE byte order
  - `[80..127]` (48 B): `pq_anchor_48`:
      * ECDSA-only: `0^48`
      * Hybrid SLH-DSA: `spx_key (32 B LE) || config_id (4 B LE) || 0^12`

Each slot may be specified in the input JSON either directly via
`ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_COMMIT{i}` (byte-reversed OTP hex literal)
or via high-level key material items (`ROOT_KEY_ALG{i}`, `ROOT_KEY_ECDSA{i}`,
and optional `ROOT_KEY_SPX{i}` + `ROOT_KEY_SPX_CONFIG{i}`), which are replaced
with the computed byte-reversed `ROOT_KEY_COMMIT{i}` before emitting output.
"""

import argparse
import hashlib
import json

import hjson

_PARTITION_NAME = "ROT_CREATOR_AUTH_CODESIGN"

_ROOT_KEY_COUNT = 4
_KEY_TYPE_SIZE = 4
_KEY_COMMIT_SIZE = 48
_ECDSA_KEY_SIZE = 64
_SPX_KEY_SIZE = 32
_SPX_CONFIG_SIZE = 4
_PQ_ANCHOR_SIZE = 48
_RESERVED_SIZE = 224
_PARTITION_MSG_SIZE = (
    _ROOT_KEY_COUNT * (_KEY_TYPE_SIZE + _KEY_COMMIT_SIZE) + _RESERVED_SIZE
)

_ROOT_PREFIX = b"OT-ROOT-v1\x00\x00"

# Must match `ownership_key_alg_t` in
# `sw/device/silicon_creator/lib/ownership/datatypes.h`.
KEY_ALG_ECDSA_P256 = 0x36353250
KEY_ALG_HYBRID_SPX_PURE = 0x75502B48
KEY_ALG_HYBRID_SPX_PREHASH = 0x32532B48

# Must match `sigverify_spx_config_id_t` in
# `sw/device/silicon_creator/lib/sigverify/spx_key.h`.
SPX_CONFIG_ID_SHA2_128S = 0x0142410E
SPX_CONFIG_ID_SHA2_128S_PREHASH = 0x4694E9CB

_ITEM_KEY_TYPE_PREFIX = "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_TYPE"
_ITEM_KEY_COMMIT_PREFIX = "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_COMMIT"
_ITEM_KEY_ALG_PREFIX = "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ALG"
_ITEM_KEY_ECDSA_PREFIX = "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_ECDSA"
_ITEM_KEY_SPX_PREFIX = "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_SPX"
_ITEM_KEY_SPX_CONFIG_PREFIX = "ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_SPX_CONFIG"
_ITEM_RESERVED_NAME = "ROT_CREATOR_AUTH_CODESIGN_RESERVED"
_DIGEST_FIELD_NAME = "ROT_CREATOR_AUTH_CODESIGN_BLOCK_SHA2_256_HASH"

_TEMP_PREFIXES = (
    _ITEM_KEY_ALG_PREFIX,
    _ITEM_KEY_ECDSA_PREFIX,
    _ITEM_KEY_SPX_PREFIX,
    _ITEM_KEY_SPX_CONFIG_PREFIX,
)


def parse_hex_to_le_bytes(value: str, expected_size: int) -> bytes:
    """Parses an OTP HJSON hex/int literal into little-endian SRAM bytes.

    `OtpMemImg.py` interprets `"0x..."` hex literals as unsigned big-endian
    integers and writes their bytes little-endian into OTP memory. Converting
    via `int(value, 0).to_bytes(expected_size, "little")` therefore recovers the
    exact in-SRAM byte representation read by Mask ROM.
    """
    if isinstance(value, int):
        int_val = value
    else:
        int_val = int(value, 0)
    if int_val < 0:
        raise ValueError(f"Negative OTP integer value: {value}")
    return int_val.to_bytes(expected_size, byteorder="little", signed=False)


def bytes_to_otp_hex(raw_le_bytes: bytes) -> str:
    """Encodes in-SRAM bytes as an OTP HJSON hex literal (byte-reversed)."""
    return "0x" + bytes(reversed(raw_le_bytes)).hex()


def compute_root_key_commit(
    alg_id: int,
    ecdsa_pk_le: bytes,
    spx_pk_le: bytes = None,
    spx_config_id: int = None,
) -> bytes:
    """Computes the canonical 48-byte SHA-384 root key commitment `H_root`.

    Returns the 48-byte digest in natural FIPS 180-4 big-endian byte order
    matching `hmac_sha384()` on Ibex (`((uint8_t*)digest)[j] == SHA384[j]`).
    """
    if len(ecdsa_pk_le) != _ECDSA_KEY_SIZE:
        raise ValueError(
            f"ECDSA public key must be {_ECDSA_KEY_SIZE} bytes, got {len(ecdsa_pk_le)}"
        )

    if alg_id == KEY_ALG_ECDSA_P256:
        if spx_pk_le is not None or spx_config_id is not None:
            raise ValueError(
                "ECDSA-only root slot must not specify SPX key or config."
            )
        pq_anchor = b"\x00" * _PQ_ANCHOR_SIZE
    elif alg_id in (KEY_ALG_HYBRID_SPX_PURE, KEY_ALG_HYBRID_SPX_PREHASH):
        if spx_pk_le is None or spx_config_id is None:
            raise ValueError(
                f"Hybrid SLH-DSA root slot ({alg_id:#x}) requires both SPX key and config."
            )
        if len(spx_pk_le) != _SPX_KEY_SIZE:
            raise ValueError(
                f"SPX public key must be {_SPX_KEY_SIZE} bytes, got {len(spx_pk_le)}"
            )
        expected_cfg = (
            SPX_CONFIG_ID_SHA2_128S
            if alg_id == KEY_ALG_HYBRID_SPX_PURE
            else SPX_CONFIG_ID_SHA2_128S_PREHASH
        )
        if spx_config_id != expected_cfg:
            raise ValueError(
                f"SPX config {spx_config_id:#x} does not match alg_id {alg_id:#x} "
                f"(expected {expected_cfg:#x})."
            )
        pq_anchor = (
            spx_pk_le
            + spx_config_id.to_bytes(_SPX_CONFIG_SIZE, "little")
            + (b"\x00" * (_PQ_ANCHOR_SIZE - _SPX_KEY_SIZE - _SPX_CONFIG_SIZE))
        )
    else:
        raise ValueError(f"Unsupported root key alg_id: {alg_id:#x}")

    preimage = (
        _ROOT_PREFIX
        + alg_id.to_bytes(4, "little")
        + ecdsa_pk_le
        + pq_anchor
    )
    assert len(preimage) == 128
    return hashlib.sha384(preimage).digest()


class RotCreatorAuthCodesign:

    def __init__(self, json_data):
        self.json_data = json_data

    def _get_partition(self):
        for partition in self.json_data["partitions"]:
            if partition["name"] == _PARTITION_NAME:
                return partition
        raise ValueError(f"Missing {_PARTITION_NAME} partition in input JSON.")

    def get_raw_item(self, item_name: str):
        """Returns the raw JSON string/int value of an item, or None."""
        partition = self._get_partition()
        for item in partition["items"]:
            if item["name"] == item_name:
                return item["value"]
        return None

    def upsert_key_value(self, item_name: str, value: str):
        """Updates an existing item or appends a new item."""
        partition = self._get_partition()
        for item in partition["items"]:
            if item["name"] == item_name:
                item["value"] = value
                return
        partition["items"].append({"name": item_name, "value": value})

    def _strip_temporary_items(self):
        """Removes builder-only high-level key material items from output JSON."""
        partition = self._get_partition()
        partition["items"] = [
            item
            for item in partition["items"]
            if not any(item["name"].startswith(p) for p in _TEMP_PREFIXES)
        ]

    def build_partition_buffer(self):
        """Resolves all 4 unified 52-byte slots and computes the SHA-256 hash.

        Also updates `ROT_CREATOR_AUTH_CODESIGN_ROOT_KEY_COMMIT{0..3}` in the
        JSON representation when high-level slot inputs are provided, and strips
        builder-only temporary items before output.

        Returns:
            Tuple of `(partition_buffer_432B, sha256_digest_32B)`.
        """
        partition_buffer = bytearray()

        for i in range(_ROOT_KEY_COUNT):
            raw_type = self.get_raw_item(f"{_ITEM_KEY_TYPE_PREFIX}{i}")
            key_type_le = (
                parse_hex_to_le_bytes(raw_type, _KEY_TYPE_SIZE)
                if raw_type is not None
                else b"\x00" * _KEY_TYPE_SIZE
            )

            raw_commit = self.get_raw_item(f"{_ITEM_KEY_COMMIT_PREFIX}{i}")
            raw_alg = self.get_raw_item(f"{_ITEM_KEY_ALG_PREFIX}{i}")
            raw_ecdsa = self.get_raw_item(f"{_ITEM_KEY_ECDSA_PREFIX}{i}")
            raw_spx = self.get_raw_item(f"{_ITEM_KEY_SPX_PREFIX}{i}")
            raw_spx_cfg = self.get_raw_item(f"{_ITEM_KEY_SPX_CONFIG_PREFIX}{i}")

            has_high_level = any(
                v is not None
                for v in (raw_alg, raw_ecdsa, raw_spx, raw_spx_cfg)
            )
            if raw_commit is not None and has_high_level:
                raise ValueError(
                    f"Slot {i} specifies both ROOT_KEY_COMMIT{i} and high-level "
                    f"key material items."
                )

            if has_high_level:
                if raw_alg is None or raw_ecdsa is None:
                    raise ValueError(
                        f"Slot {i} requires both ROOT_KEY_ALG{i} and ROOT_KEY_ECDSA{i}."
                    )
                alg_id = int(raw_alg, 0) if isinstance(raw_alg, str) else raw_alg
                ecdsa_le = parse_hex_to_le_bytes(raw_ecdsa, _ECDSA_KEY_SIZE)
                spx_le = (
                    parse_hex_to_le_bytes(raw_spx, _SPX_KEY_SIZE)
                    if raw_spx is not None
                    else None
                )
                spx_cfg = (
                    (
                        int(raw_spx_cfg, 0)
                        if isinstance(raw_spx_cfg, str)
                        else raw_spx_cfg
                    )
                    if raw_spx_cfg is not None
                    else None
                )
                commit_bytes = compute_root_key_commit(
                    alg_id, ecdsa_le, spx_le, spx_cfg
                )
                # Store byte-reversed so OtpMemImg.py writes natural SHA-384
                # order (`commit_bytes[0]` at lowest address) into OTP SRAM.
                self.upsert_key_value(
                    f"{_ITEM_KEY_COMMIT_PREFIX}{i}",
                    bytes_to_otp_hex(commit_bytes),
                )
            elif raw_commit is not None:
                commit_bytes = parse_hex_to_le_bytes(
                    raw_commit, _KEY_COMMIT_SIZE
                )
            else:
                commit_bytes = b"\x00" * _KEY_COMMIT_SIZE

            partition_buffer += key_type_le
            partition_buffer += commit_bytes

        raw_reserved = self.get_raw_item(_ITEM_RESERVED_NAME)
        if raw_reserved is not None:
            reserved_bytes = parse_hex_to_le_bytes(raw_reserved, _RESERVED_SIZE)
            if any(b != 0 for b in reserved_bytes):
                raise ValueError(
                    f"{_ITEM_RESERVED_NAME} must be all-zero."
                )
        partition_buffer += b"\x00" * _RESERVED_SIZE

        assert len(partition_buffer) == _PARTITION_MSG_SIZE
        self._strip_temporary_items()

        digest = hashlib.sha256(partition_buffer).digest()
        return partition_buffer, digest

    def update_json_with_partition_digest(self, digest: bytes):
        """Updates the JSON with the unreversed SHA-256 partition digest.

        Written unreversed so `OtpMemImg.py` writes it little-endian into OTP,
        matching Ibex `hmac_sha256()` (`DIGEST_SWAP = 0`).
        """
        self.upsert_key_value(_DIGEST_FIELD_NAME, f"0x{digest.hex()}")


def main():
    parser = argparse.ArgumentParser(
        prog="gen-otp-rot-auth-json",
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "-i",
        "--input",
        type=str,
        metavar="<path>",
        help="Input JSON file path.",
    )
    parser.add_argument(
        "-o",
        "--output",
        type=str,
        metavar="<path>",
        help="Output JSON file path.",
    )
    args = parser.parse_args()
    with open(args.input, 'r') as f:
        json_in = hjson.load(f)

    partition_parser = RotCreatorAuthCodesign(json_in)
    _partition_buffer, digest = partition_parser.build_partition_buffer()
    partition_parser.update_json_with_partition_digest(digest)

    with open(args.output, 'w') as f:
        f.write(json.dumps(partition_parser.json_data, indent=4))


if __name__ == "__main__":
    main()
