# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
"""CMVP testplan entries for OpenTitan Cryptolib (OpenTitan-Cryptolib_TestPlan.xlsx).

Format:
  "<id>": {"desc": "<description>", "cmd": "NULL|SUB_ID|<Bazel target/args>"}

- "NULL": manual or unautomated step (skipped when run).
- "SUB_ID": fans out to all entries matching "<id>.*".
- `{target}` is substituted by `otcrypto_cmvp_test.py` with the selected
  execution environment suffix (e.g. `silicon_owner_gb_rom_ext` or
  `fpga_cw340_sival_rom_ext`).
"""

_CMVP_PKG = "//sw/device/tests/crypto/cmvp"
_FAULT_PKG = "//sw/device/tests/crypto/cmvp/fips_test"

_KAT_ENTRIES = [
    ("39.1", "HASH_SHA256", "kat_hash_sha256"),
    ("39.2", "HASH_SHA512", "kat_hash_sha512"),
    ("39.3", "HMAC_SHA256", "kat_hmac_sha256"),
    ("39.4", "HMAC_SHA512", "kat_hmac_sha512"),
    ("39.5", "RNG (CSRNG)", "kat_rng"),
    ("39.6", "ENTROPY_SRC SHA-3 conditioning", "kat_entropy_sha3"),
    ("39.7", "P-256 sign", "kat_p256_sign"),
    ("39.8", "P-256 verify", "kat_p256_verify"),
    ("39.9", "P-256 base-point mult", "kat_p256_base_point_mul"),
    ("39.10", "P-256 point-on-curve", "kat_p256_point_on_curve"),
    ("39.11", "P-384 sign", "kat_p384_sign"),
    ("39.12", "P-384 verify", "kat_p384_verify"),
    ("39.13", "P-384 base-point mult", "kat_p384_base_point_mul"),
    ("39.14", "P-384 point-on-curve", "kat_p384_point_on_curve"),
    ("39.15", "RSA-2048 verify", "kat_rsa2048_verify"),
    ("39.16", "RSA-4096 sign", "kat_rsa4096_sign"),
    ("39.17", "RSA-4096 verify", "kat_rsa4096_verify"),
    ("39.18", "AES-GCM-256 encrypt", "kat_aes_gcm_256_encrypt"),
    ("39.19", "AES-GCM-256 decrypt", "kat_aes_gcm_256_decrypt"),
    ("39.20", "AES-ECB-256 decrypt", "kat_aes_ecb_256_decrypt"),
    ("39.21", "SHAKE-256", "kat_shake_256"),
    ("39.22", "KMAC-256", "kat_kmac_256"),
    ("39.23", "Ed25519 sign", "kat_ed25519_sign"),
    ("39.24", "Ed25519 verify", "kat_ed25519_verify"),
    ("39.25", "KDF-CTR-HMAC", "kat_kdf_ctr_hmac"),
    ("39.26", "KMAC-KDF", "kat_kmac_kdf"),
    ("39.27", "P-256 ECDH", "kat_p256_ecdh"),
    ("39.28", "P-384 ECDH", "kat_p384_ecdh"),
]

_PCT_ENTRIES = [
    ("40.1", "ECDSA P-256", "pct_ecdsa_p256"),
    ("40.2", "ECDH P-256", "pct_ecdh_p256"),
    ("40.3", "ECDSA P-384", "pct_ecdsa_p384"),
    ("40.4", "ECDH P-384", "pct_ecdh_p384"),
    ("40.5", "Ed25519", "pct_ed25519"),
    ("40.6", "RSA", "pct_rsa"),
]

_ENTROPY_ENTRIES = [
    ("41.1", "RCT (repcnt)", "entropy_repcnt"),
    ("41.2", "RCTs (repcnts)", "entropy_repcnts"),
    ("41.3", "APT high (adaptp_hi)", "entropy_adaptp_hi"),
    ("41.4", "APT low (adaptp_lo)", "entropy_adaptp_lo"),
    ("41.5", "Bucket", "entropy_bucket"),
    ("41.6", "Markov high (markov_hi)", "entropy_markov_hi"),
    ("41.7", "Markov low (markov_lo)", "entropy_markov_lo"),
]

_FAULT_MODULES = [
    ("1", "AES", "aes"),
    ("2", "AES-GCM", "gcm"),
    ("3", "CMAC", "cmac"),
    ("4", "Hash/XOF", "hash"),
    ("5", "HMAC/KMAC", "hmac"),
    ("6", "KDF", "kdf"),
    ("7", "DRBG/HMAC-DRBG", "drbg"),
    ("8", "Key transport", "key_transport"),
    ("9", "TDES", "tdes"),
    ("10", "ECC P-256", "p256"),
    ("11", "ECC P-384", "p384"),
    ("12", "Curve25519 (Ed25519/X25519)", "curve25519"),
    ("13", "RSA", "rsa"),
]

TEST_DATA = {
    "2": {
        "desc": "General - Show picture or video of SoC which contains the cryptographic module.",
        "cmd": "NULL",
    },
    "3": {
        "desc": (
            "General - Show power being provided to the chip that contains "
            "the cryptographic module."
        ),
        "cmd": "NULL",
    },
    "4": {
        "desc": (
            "General - Show the name and version of the operating system "
            "on which the software runs."
        ),
        "cmd": "NULL",
    },
    "5": {
        "desc": "General - Perform all required installation and configuration steps (if any).",
        "cmd": "NULL",
    },
    "6": {
        "desc": "General - Show that the module indicates it is operational.",
        "cmd": f"{_CMVP_PKG}:self_integrity_test_{{target}}",
    },
    "7": {
        "desc": (
            "Execution Timing - Show that the integrity test is performed "
            "before the module is operational."
        ),
        "cmd": f"{_CMVP_PKG}:sequence_fips_otcrypto_{{target}}",
    },
    "8": {
        "desc": (
            "Pre-requisite - Show that the KAT for the SHA2-384 "
            "implementation used in the integrity test is performed before "
            "the integrity test."
        ),
        "cmd": f"{_CMVP_PKG}:self_integrity_test_{{target}}",
    },
    "9": {
        "desc": (
            "Induce Failure - Modify the module's software binary and show "
            "that the integrity check fails."
        ),
        "cmd": f"{_CMVP_PKG}:self_integrity_neg_bin_test_{{target}}",
    },
    "10": {
        "desc": (
            "Induce Failure - Modify the integrity check value and show "
            "that the integrity check fails."
        ),
        "cmd": f"{_CMVP_PKG}:self_integrity_neg_hash_test_{{target}}",
    },
    "11": {
        "desc": (
            "Error Handling - Show that the module enters the error state "
            "when the integrity check fails."
        ),
        "cmd": f"{_CMVP_PKG}:self_integrity_neg_hash_test_{{target}}",
    },
    "12": {
        "desc": (
            "Cover tests 12 to 30:\n"
            "    12: For each module service, invoke the service and show: "
            "- a. the service indicator is correct.\n"
            "    13: For each module service, invoke the service and show: "
            "- b. the output is valid and matches the expected output (ALL "
            "algorithms, including ones omitted for CAVP/marked as "
            "non-approved).\n"
            "    14: AES (ECB/CBC/CTR/CFB/OFB, KWP, CMAC, GCM) - a. key not "
            "128/192/256 bits is rejected.\n"
            "    15: AES-GCM - b. tag verification with tag length < 32 bits "
            "is rejected.\n"
            "    16: HMAC - a. key < 112 bits -> indicator is non-approved.\n"
            "    17: CMAC - b. tag length < 64 bits is rejected.\n"
            "    18: RSA keygen - a. modulus < 3072 bits -> indicator is not "
            "approved.\n"
            "    19: RSA siggen/sigver - b. SHA2-256 with 4096-bit modulus "
            "is rejected.\n"
            "    20: RSA sigver - c. public key failing SP 800-89 Section "
            "5.3.3 is rejected.\n"
            "    21: ECDSA siggen/sigver - a. hash not matching curve "
            "security strength is rejected.\n"
            "    22: ECDSA sigver - b. invalid public key (point not on "
            "curve) is rejected.\n"
            "    23: KBKDF - a. output key < 112 bits -> indicator is not "
            "approved.\n"
            "    24: KBKDF - b. input key < 112 bits -> indicator is not "
            "approved.\n"
            "    25: DRBG Generate - a. CSRNG -> indicator is approved.\n"
            "    26: DRBG Generate - b. HMAC DRBG -> indicator is "
            "non-approved.\n"
            "    27: DRBG Generate - c. Manually instantiate CSRNG then "
            "generate -> indicator is non-approved.\n"
            "    28: cSHAKE - a. empty function name & customization string "
            "matches SHAKE output.\n"
            "    29: HW-bound keys - a. non-HW-bound key on approved service "
            "-> indicator is approved.\n"
            "    30: HW-bound keys - b. HW-bound key -> indicator is "
            "non-approved."
        ),
        "cmd": f"{_CMVP_PKG}:fips_cmvp_checks_demo_{{target}} --cache_test_results=no",
    },
    "31": {
        "desc": """Cover tests 31 and 32:
    31: Module name/version service includes module name (or identifier) and version.
    32: Output accurately represents the module components.""",
        "cmd": f"{_CMVP_PKG}:version_info_test_{{target}}",
    },
    "33": {
        "desc": "For the Show Status service: - a. show the output of the service.",
        "cmd": f"{_CMVP_PKG}:show_status_fips_otcrypto_{{target}}",
    },
    "34": {
        "desc": (
            "Access Control - Show that SSPs in hardware cannot be accessed "
            "except by the correct cryptolib process."
        ),
        "cmd": "NULL",
    },
    "35": {
        "desc": (
            "Perform the zeroization service (e.g. by resetting the module) "
            "and show that: - a. SSPs are zeroized."
        ),
        "cmd": "NULL",
    },
    "36": {
        "desc": (
            "Perform the zeroization service (e.g. by resetting the module) "
            "and show that: - b. the zeroization is performed 'quickly'."
        ),
        "cmd": "NULL",
    },
    "37": {
        "desc": (
            "Context Management - For each type of context, zeroize the "
            "SSP(s) within the context, then attempt a cryptographic "
            "operation and show it is not possible."
        ),
        "cmd": "NULL",
    },
    "38": {
        "desc": (
            "Execution Timing - Show that for each cryptographic algorithm "
            "implementation, a self-test is performed before the "
            "implementation is used in an approved service."
        ),
        "cmd": f"{_CMVP_PKG}:fips_cmvp_checks_demo_{{target}} --cache_test_results=no",
    },
    "39": {
        "desc": (
            "KAT Failure - For each KAT, induce an error and show that the "
            "module enters the error state."
        ),
        "cmd": "SUB_ID",
    },
    **{
        tid: {
            "desc": (
                f"KAT Failure - For {label} KAT, induce an error and show "
                "that the module enters the error state."
            ),
            "cmd": f"{_CMVP_PKG}:fips_broken_kat_demo_{{target}} --fips_fault_inject={flag}",
        }
        for tid, label, flag in _KAT_ENTRIES
    },
    "40": {
        "desc": (
            "PCT Failure - For each PCT, induce an error and show that the "
            "module enters the error state."
        ),
        "cmd": "SUB_ID",
    },
    **{
        tid: {
            "desc": (
                f"PCT Failure - For {label} PCT, induce an error and show "
                "that the module enters the error state."
            ),
            "cmd": f"{_CMVP_PKG}:fips_broken_pct_demo_{{target}} --fips_fault_inject={flag}",
        }
        for tid, label, flag in _PCT_ENTRIES
    },
    "41": {
        "desc": (
            "Entropy Source Failure - For each entropy source health test, "
            "trigger a permanent failure, then request data from CSRNG and "
            "show that the module enters the error state."
        ),
        "cmd": "SUB_ID",
    },
    **{
        tid: {
            "desc": (
                f"Entropy Source Failure - {label} threshold triggers "
                "permanent failure and module enters error state."
            ),
            "cmd": f"{_CMVP_PKG}:entropy_health_demo_{{target}} --fips_fault_inject={flag}",
        }
        for tid, label, flag in _ENTROPY_ENTRIES
    },
    "42": {
        "desc": (
            "On-Demand Integrity - Show that the pre-operational self-tests "
            "(integrity check) can be performed on demand (i.e. via module "
            "restart)."
        ),
        "cmd": f"{_CMVP_PKG}:on_demand_fips_otcrypto_{{target}}",
    },
    "43": {
        "desc": (
            "On-Demand Conditional Tests - Show that the conditional "
            "self-tests can be performed on demand (by resetting the module)."
        ),
        "cmd": f"{_CMVP_PKG}:on_demand_conditional_fips_otcrypto_{{target}}",
    },
    "44": {
        "desc": (
            "While in the error state: - a. show that the module indicates "
            "that it is in the error state."
        ),
        "cmd": f"{_FAULT_PKG}:init_fips_fault_test_{{target}}",
    },
    "45": {
        "desc": (
            "While in the error state: - b. show that the module does not "
            "accept any service requests (otcrypto_* function calls)."
        ),
        "cmd": "SUB_ID",
    },
    **{
        f"45.{idx}": {
            "desc": f"While in the error state: {label} does not accept service requests.",
            "cmd": f"{_FAULT_PKG}:{mod}_fips_fault_test_{{target}}",
        }
        for idx, label, mod in _FAULT_MODULES
    },
    "46": {
        "desc": "While in the error state: - c. show that the module does not output any data.",
        "cmd": "SUB_ID",
    },
    **{
        f"46.{idx}": {
            "desc": f"While in the error state: {label} does not output any data.",
            "cmd": f"{_FAULT_PKG}:{mod}_fips_fault_test_{{target}}",
        }
        for idx, label, mod in _FAULT_MODULES
    },
    "47": {
        "desc": (
            "While in the error state: - d. show that the module can be "
            "reset to recover from the error state."
        ),
        "cmd": f"{_CMVP_PKG}:mode_fips_otcrypto_{{target}}",
    },
}
