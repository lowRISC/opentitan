#!/usr/bin/env python3
# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""Mutate and re-sign an Option 2 delegated BL0 image for negative E2E tests.

This test-only post-processor modifies specific fields in a valid Option 2
`DLGC` delegation chain (or outer BL0 manifest) that `opentitantool`'s strict
production validator intentionally refuses to emit, then re-signs every
affected certificate tier and the outer BL0 payload with real ECDSA P-256
private keys via `opentitantool ecdsa sign`.

Supports `--zero-cert-sig` exclusively for the negative test proving that
ROM_EXT rejects all-zero certificate signatures even in RMA lifecycle.
"""

import argparse
import hashlib
import os
import struct
import subprocess
import tempfile

MANIFEST_ECDSA_SIG_OFF = 0
MANIFEST_USAGE_CONSTRAINTS_OFF = 384
MANIFEST_SIGNED_REGION_END_OFF = 828
MANIFEST_VERSION_MAJOR_OFF = 836
MANIFEST_SECVER_OFF = 844
MANIFEST_EXT_TABLE_OFF = 904
MANIFEST_EXT_DLGC_IDX = 8
MANIFEST_EXT_DLGC_ENTRY_OFF = MANIFEST_EXT_TABLE_OFF + MANIFEST_EXT_DLGC_IDX * 8

EXT_ID_DLGC = 0xcb49a2b1
EXT_NAME_DLGC = b"DLGC"

DLGC_HEADER_SIZE = 12
CERT_SIZE = 252
CERT_SIGNED_AREA_SIZE = 188
CERT_SIG_SIZE = 64

CERT_OFF_CERT_TYPE = 0
CERT_OFF_TARGET_ID = 80
CERT_OFF_MIN_SECVER = 84
CERT_OFF_MAX_SECVER = 88
CERT_OFF_ALLOWED_SLOTS = 92
CERT_OFF_KEY_DOMAIN = 156
CERT_OFF_KEY_DIVERSIFIER = 160
CERT_OFF_ISSUER_SIG = 188

PREIMAGE_PREFIX = b"OT-DLGC-v1\x00\x00"


def parse_tier_val(spec: str) -> tuple[int, int]:
    tier_s, val_s = spec.split(":", 1)
    return int(tier_s, 0), int(val_s, 0)


def sign_digest(opentitantool: str, key_path: str, digest_bytes: bytes,
                tmpdir: str, tag: str) -> bytes:
    assert len(digest_bytes) == 32
    digest_path = os.path.join(tmpdir, f"{tag}.digest.bin")
    sig_path = os.path.join(tmpdir, f"{tag}.sig.bin")
    with open(digest_path, "wb") as f:
        f.write(digest_bytes)
    subprocess.run(
        [
            opentitantool,
            "--rcfile=",
            "--quiet",
            "ecdsa",
            "sign",
            f"--input={digest_path}",
            f"--output={sig_path}",
            key_path,
        ],
        check=True,
    )
    with open(sig_path, "rb") as f:
        sig = f.read()
    assert len(sig) == CERT_SIG_SIZE, f"Unexpected ECDSA sig length {len(sig)}"
    assert any(b != 0 for b in sig), "Refusing to write all-zero signature"
    return sig


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opentitantool", required=True)
    parser.add_argument("--input", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--issuer0-key", required=True)
    parser.add_argument("--issuer1-key", default=None)
    parser.add_argument("--leaf-key", required=True)
    parser.add_argument("--set-cert-type", action="append", default=[])
    parser.add_argument("--set-target-id", action="append", default=[])
    parser.add_argument("--set-min-secver", action="append", default=[])
    parser.add_argument("--set-max-secver", action="append", default=[])
    parser.add_argument("--set-allowed-slots", action="append", default=[])
    parser.add_argument("--set-key-domain", action="append", default=[])
    parser.add_argument("--set-manifest-secver", default=None)
    parser.add_argument("--set-manifest-version-major", default=None)
    parser.add_argument("--corrupt-cert-sig", type=int, default=None)
    parser.add_argument("--zero-cert-sig", type=int, default=None)
    args = parser.parse_args()

    with open(args.input, "rb") as f:
        data = bytearray(f.read())

    signed_region_end = struct.unpack_from("<I", data,
                                           MANIFEST_SIGNED_REGION_END_OFF)[0]
    ext_id, dlgc_off = struct.unpack_from("<II", data,
                                          MANIFEST_EXT_DLGC_ENTRY_OFF)
    if ext_id != EXT_ID_DLGC or dlgc_off == 0:
        raise ValueError(
            f"Input image missing DLGC in entries[8] (id=0x{ext_id:08x}, off=0x{dlgc_off:x})"
        )

    hdr_id, hdr_name, cert_count = struct.unpack_from("<I4sI", data, dlgc_off)
    if hdr_id != EXT_ID_DLGC or hdr_name != EXT_NAME_DLGC:
        raise ValueError(
            f"Malformed DLGC header at 0x{dlgc_off:x}: id=0x{hdr_id:08x}, name={hdr_name!r}"
        )
    if cert_count not in (1, 2):
        raise ValueError(f"Unsupported DLGC cert_count={cert_count}")

    def cert_off(tier: int) -> int:
        if tier < 0 or tier >= cert_count:
            raise ValueError(f"Tier {tier} out of range for cert_count={cert_count}")
        return dlgc_off + DLGC_HEADER_SIZE + tier * CERT_SIZE

    for spec in args.set_cert_type:
        tier, val = parse_tier_val(spec)
        struct.pack_into("<I", data, cert_off(tier) + CERT_OFF_CERT_TYPE, val)

    for spec in args.set_target_id:
        tier, val = parse_tier_val(spec)
        struct.pack_into("<I", data, cert_off(tier) + CERT_OFF_TARGET_ID, val)

    for spec in args.set_min_secver:
        tier, val = parse_tier_val(spec)
        struct.pack_into("<I", data, cert_off(tier) + CERT_OFF_MIN_SECVER, val)

    for spec in args.set_max_secver:
        tier, val = parse_tier_val(spec)
        struct.pack_into("<I", data, cert_off(tier) + CERT_OFF_MAX_SECVER, val)

    for spec in args.set_allowed_slots:
        tier, val = parse_tier_val(spec)
        struct.pack_into("<I", data, cert_off(tier) + CERT_OFF_ALLOWED_SLOTS, val)

    for spec in args.set_key_domain:
        tier, val = parse_tier_val(spec)
        off = cert_off(tier)
        struct.pack_into("<I", data, off + CERT_OFF_KEY_DOMAIN, val)
        if val == 0:
            data[off + CERT_OFF_KEY_DIVERSIFIER:off + CERT_OFF_ISSUER_SIG] = (
                b"\x00" * 28
            )

    if args.set_manifest_secver is not None:
        struct.pack_into("<I", data, MANIFEST_SECVER_OFF,
                         int(args.set_manifest_secver, 0))

    if args.set_manifest_version_major is not None:
        struct.pack_into("<I", data, MANIFEST_VERSION_MAJOR_OFF,
                         int(args.set_manifest_version_major, 0))

    with tempfile.TemporaryDirectory() as tmpdir:
        # Re-sign Tier 1 (`certs[0]`) with real Tier-0 Root private key.
        c0 = cert_off(0)
        pre0 = PREIMAGE_PREFIX + bytes(data[c0:c0 + CERT_SIGNED_AREA_SIZE])
        sig0 = sign_digest(args.opentitantool, args.issuer0_key,
                           hashlib.sha256(pre0).digest(), tmpdir, "tier0")
        data[c0 + CERT_OFF_ISSUER_SIG:c0 + CERT_SIZE] = sig0

        # Re-sign Tier 2 (`certs[1]`) chained to `SHA256_BE(certs[0])`.
        if cert_count == 2:
            if not args.issuer1_key:
                raise ValueError("--issuer1-key is required for depth-2 images")
            c1 = cert_off(1)
            parent_hash = hashlib.sha256(bytes(data[c0:c0 + CERT_SIZE])).digest()
            pre1 = (PREIMAGE_PREFIX + parent_hash +
                    bytes(data[c1:c1 + CERT_SIGNED_AREA_SIZE]))
            sig1 = sign_digest(args.opentitantool, args.issuer1_key,
                               hashlib.sha256(pre1).digest(), tmpdir, "tier1")
            data[c1 + CERT_OFF_ISSUER_SIG:c1 + CERT_SIZE] = sig1

        # Optionally corrupt or zero a certificate signature AFTER signing,
        # while still re-signing the outer BL0 payload validly below so ROM_EXT
        # deterministically reports `kErrorDelegationBadSignature` (0x0d444c03).
        if args.corrupt_cert_sig is not None:
            ct = cert_off(args.corrupt_cert_sig)
            data[ct + CERT_OFF_ISSUER_SIG] ^= 0x01
        if args.zero_cert_sig is not None:
            ct = cert_off(args.zero_cert_sig)
            data[ct + CERT_OFF_ISSUER_SIG:ct + CERT_SIZE] = b"\x00" * CERT_SIG_SIZE

        # Re-sign the outer payload (`manifest.ecdsa_signature`) with the real
        # leaf private key over `usage_constraints || digest_region`.
        selector_bits = struct.unpack_from("<I", data,
                                           MANIFEST_USAGE_CONSTRAINTS_OFF)[0]
        if selector_bits != 0:
            raise ValueError(
                f"Expected selector_bits == 0 for negative test image, got 0x{selector_bits:08x}"
            )
        payload_digest = hashlib.sha256(
            bytes(data[MANIFEST_USAGE_CONSTRAINTS_OFF:signed_region_end])
        ).digest()
        payload_sig = sign_digest(args.opentitantool, args.leaf_key,
                                  payload_digest, tmpdir, "payload")
        data[MANIFEST_ECDSA_SIG_OFF:MANIFEST_ECDSA_SIG_OFF + CERT_SIG_SIZE] = (
            payload_sig
        )

    with open(args.output, "wb") as f:
        f.write(data)


if __name__ == "__main__":
    main()
