# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Fault-injection values for FIPS 140-3 CMVP negative self-test demos.

All values map to compile-time `FIPS_DEMO_FAIL_<UPPER>` macros and are compiled
out completely when `fips_fault_inject_flag` is at its default `"none"`.
"""

FIPS_KAT_FAULTS = [
    "kat_hash_sha256",
    "kat_hash_sha512",
    "kat_hmac_sha256",
    "kat_hmac_sha512",
    "kat_p256_sign",
    "kat_p256_verify",
    "kat_p256_base_point_mul",
    "kat_p256_point_on_curve",
    "kat_p384_sign",
    "kat_p384_verify",
    "kat_p384_base_point_mul",
    "kat_p384_point_on_curve",
    "kat_rsa2048_verify",
    "kat_rsa4096_sign",
    "kat_rsa4096_verify",
    "kat_aes_gcm_256_encrypt",
    "kat_aes_gcm_256_decrypt",
    "kat_aes_ecb_256_decrypt",
    "kat_shake_256",
    "kat_kmac_256",
    "kat_ed25519_sign",
    "kat_ed25519_verify",
    "kat_kdf_ctr_hmac",
    "kat_kmac_kdf",
    "kat_p256_ecdh",
    "kat_p384_ecdh",
]

FIPS_ENTROPY_KAT_FAULTS = [
    "kat_rng",
    "kat_entropy_sha3",
]

FIPS_PCT_FAULTS = [
    "pct_ecdsa_p256",
    "pct_ecdh_p256",
    "pct_ecdsa_p384",
    "pct_ecdh_p384",
    "pct_ed25519",
    "pct_rsa",
]

FIPS_ENTROPY_FAULTS = [
    "entropy_repcnt",
    "entropy_repcnts",
    "entropy_adaptp_hi",
    "entropy_adaptp_lo",
    "entropy_bucket",
    "entropy_markov_hi",
    "entropy_markov_lo",
]

FIPS_ALL_FAULTS = (
    FIPS_KAT_FAULTS +
    FIPS_ENTROPY_KAT_FAULTS +
    FIPS_PCT_FAULTS +
    FIPS_ENTROPY_FAULTS
)

def fips_fault_select(faults):
    """Returns a select() mapping each fault name to its FIPS_DEMO_FAIL_* macro."""
    mapping = {
        "//sw/device/lib/crypto/configs:fault_" + name: [
            "FIPS_DEMO_FAIL_" + name.upper(),
        ]
        for name in faults
    }
    mapping["//conditions:default"] = []
    return select(mapping)
