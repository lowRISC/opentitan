# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//rules:otbn.bzl", "otbn_binary", "otbn_library")
load("//rules/coverage:view.bzl", "coverage_view_test")

package(default_visibility = ["//visibility:public"])

otbn_binary(
    name = "boot",
    srcs = [
        "boot.s",
    ],
    deps = [
        ":p256_base",
        ":p256_isoncurve",
        ":p256_sign",
        ":p256_verify",
    ],
)

coverage_view_test(
    name = "boot_coverage_view",
    elf = ":boot",
    kind = "otbn",
)

otbn_library(
    name = "25519",
    srcs = [
        "25519.s",
    ],
)

otbn_library(
    name = "25519_scalar",
    srcs = [
        "25519_scalar.s",
    ],
)

otbn_library(
    name = "div_word",
    srcs = [
        "div_word.s",
    ],
)

otbn_library(
    name = "div",
    srcs = [
        "div.s",
        "div_word.s",
    ],
)

otbn_library(
    name = "field25519",
    srcs = [
        "field25519.s",
    ],
)

otbn_binary(
    name = "run_curve25519",
    srcs = [
        "run_curve25519.s",
    ],
    args = select({
        "//sw/device/lib/crypto/configs:hashed": [
            "--defsym",
            "FIPS_MODE=1",
        ],
        "//conditions:default": [],
    }),
    deps = [
        ":25519",
        ":25519_scalar",
        ":field25519",
        ":p256_a2b",
        ":p256_b2a",
    ],
)

otbn_library(
    name = "gcd",
    srcs = [
        "gcd.s",
    ],
)

otbn_library(
    name = "lcm",
    srcs = [
        "lcm.s",
    ],
)

otbn_library(
    name = "modexp",
    srcs = [
        "modexp.s",
    ],
)

otbn_library(
    name = "montmul",
    srcs = [
        "montmul.s",
    ],
)

otbn_library(
    name = "mul",
    srcs = [
        "mul.s",
    ],
)

otbn_library(
    name = "p256_shared_key",
    srcs = [
        "p256_a2b.s",
        "p256_shared_key.s",
    ],
)

otbn_library(
    name = "p256_base",
    srcs = [
        "p256_b2a.s",
        "p256_base.s",
    ],
)

otbn_library(
    name = "p256_isoncurve",
    srcs = [
        "p256_isoncurve.s",
    ],
)

otbn_library(
    name = "p256_isoncurve_check",
    srcs = [
        "p256_isoncurve_check.s",
    ],
)

otbn_library(
    name = "p256_isoncurve_proj",
    srcs = [
        "p256_isoncurve_proj.s",
    ],
)

otbn_library(
    name = "p256_sign",
    srcs = [
        "p256_sign.s",
    ],
)

otbn_library(
    name = "p256_verify",
    srcs = [
        "p256_verify.s",
    ],
)

otbn_binary(
    name = "run_p256",
    srcs = [
        "run_p256.s",
    ],
    deps = [
        ":p256_base",
        ":p256_isoncurve",
        ":p256_isoncurve_check",
        ":p256_isoncurve_proj",
        ":p256_shared_key",
        ":p256_sign",
        ":p256_verify",
    ],
)

otbn_library(
    name = "p384_base",
    srcs = [
        "p384_base.s",
    ],
)

otbn_library(
    name = "p384_a2b",
    srcs = [
        "p384_a2b.s",
    ],
)

otbn_library(
    name = "p384_b2a",
    srcs = [
        "p384_b2a.s",
    ],
)

otbn_library(
    name = "p384_isoncurve",
    srcs = [
        "p384_isoncurve.s",
    ],
)

otbn_library(
    name = "p384_isoncurve_proj",
    srcs = [
        "p384_isoncurve_proj.s",
    ],
)

otbn_library(
    name = "p384_mem",
    srcs = [
        "p384_mem.s",
    ],
)

otbn_library(
    name = "p384_sign",
    srcs = [
        "p384_sign.s",
    ],
)

otbn_library(
    name = "p384_internal_mult",
    srcs = [
        "p384_internal_mult.s",
    ],
)

otbn_library(
    name = "p384_keygen",
    srcs = [
        "p384_keygen.s",
    ],
)

otbn_library(
    name = "p384_keygen_from_seed",
    srcs = [
        "p384_keygen_from_seed.s",
    ],
)

otbn_library(
    name = "p384_base_mult",
    srcs = [
        "p384_base_mult.s",
    ],
)

otbn_library(
    name = "p384_modinv",
    srcs = [
        "p384_modinv.s",
    ],
)

otbn_library(
    name = "p384_scalar_mult",
    srcs = [
        "p384_scalar_mult.s",
    ],
)

otbn_library(
    name = "p384_verify",
    srcs = [
        "p384_verify.s",
    ],
)

otbn_library(
    name = "rsa_primality",
    srcs = [
        "rsa_primality.s",
    ],
)

otbn_library(
    name = "rsa_check_modulus",
    srcs = [
        "rsa_check_modulus.s",
    ],
)

otbn_library(
    name = "run_rsa_mem",
    srcs = [
        "run_rsa_mem.s",
    ],
)

otbn_library(
    name = "rsa_keygen",
    srcs = [
        "rsa_keygen.s",
    ],
)

otbn_library(
    name = "rsa_trial_div",
    srcs = [
        "rsa_trial_div.s",
    ],
)

otbn_library(
    name = "run_rsa_keygen_mem",
    srcs = [
        "run_rsa_keygen_mem.s",
    ],
)

otbn_library(
    name = "rsa_modinv_f4",
    srcs = [
        "rsa_modinv_f4.s",
    ],
)

otbn_binary(
    name = "run_rsa",
    srcs = [
        "gcd.s",
        "modexp.s",
        "montmul.s",
        "rsa_check_modulus.s",
        "rsa_primality.s",
        "run_rsa.s",
        "run_rsa_mem.s",
    ],
)

otbn_binary(
    name = "run_rsa_keygen",
    srcs = [
        "div_word.s",
        "gcd.s",
        "modexp.s",
        "montmul.s",
        "mul.s",
        "rsa_keygen.s",
        "rsa_modinv_f4.s",
        "rsa_primality.s",
        "rsa_trial_div.s",
        "run_rsa_keygen.s",
        "run_rsa_keygen_mem.s",
    ],
)

otbn_library(
    name = "run_rsa_key_from_cofactor_mem",
    srcs = [
        "run_rsa_key_from_cofactor_mem.s",
    ],
)

otbn_library(
    name = "rsa_key_from_cofactor",
    srcs = [
        "rsa_key_from_cofactor.s",
    ],
)

otbn_library(
    name = "p256_a2b",
    srcs = [
        "p256_a2b.s",
    ],
)

otbn_library(
    name = "p256_b2a",
    srcs = [
        "p256_b2a.s",
    ],
)

otbn_binary(
    name = "run_rsa_key_from_cofactor",
    srcs = [
        "run_rsa_key_from_cofactor.s",
    ],
    deps = [
        ":div",
        ":gcd",
        ":lcm",
        ":mul",
        ":rsa_key_from_cofactor",
        ":rsa_modinv_f4",
        ":run_rsa_key_from_cofactor_mem",
    ],
)

otbn_binary(
    name = "p256_ecdsa_sca",
    srcs = [
        "p256_ecdsa_sca.s",
    ],
    deps = [
        ":p256_base",
        ":p256_isoncurve",
        ":p256_sign",
        ":p256_verify",
    ],
)

otbn_binary(
    name = "p256_key_from_seed_sca",
    srcs = [
        "p256_key_from_seed_sca.s",
    ],
    deps = [
        ":p256_base",
        ":p256_isoncurve",
    ],
)

otbn_binary(
    name = "p256_mod_inv_sca",
    srcs = [
        "p256_mod_inv_sca.s",
    ],
    deps = [
        ":p256_base",
        ":p256_isoncurve",
    ],
)

otbn_binary(
    name = "p384_ecdsa_sca",
    srcs = [
        "p384_ecdsa_sca.s",
    ],
    deps = [
        ":p384_base",
        ":p384_internal_mult",
        ":p384_isoncurve",
        ":p384_mem",
        ":p384_modinv",
        ":p384_sign",
    ],
)

otbn_binary(
    name = "run_p384",
    srcs = [
        "run_p384.s",
    ],
    deps = [
        ":p384_a2b",
        ":p384_b2a",
        ":p384_base",
        ":p384_base_mult",
        ":p384_internal_mult",
        ":p384_isoncurve",
        ":p384_isoncurve_proj",
        ":p384_keygen",
        ":p384_keygen_from_seed",
        ":p384_mem",
        ":p384_modinv",
        ":p384_scalar_mult",
        ":p384_sign",
        ":p384_verify",
    ],
)

otbn_library(
    name = "sha256",
    srcs = [
        "sha256.s",
    ],
)

otbn_binary(
    name = "run_sha256",
    srcs = [
        "run_sha256.s",
    ],
    deps = [
        ":sha256",
    ],
)

otbn_library(
    name = "sha512",
    srcs = [
        "sha512.s",
    ],
)

otbn_binary(
    name = "run_sha512",
    srcs = [
        "run_sha512.s",
    ],
    deps = [
        ":sha512",
    ],
)

otbn_library(
    name = "sha512_compact",
    srcs = [
        "sha512_compact.s",
    ],
)

otbn_library(
    name = "sha3_shake",
    srcs = [
        "sha3_shake.s",
    ],
)

# Currently unused but implements x25519 accepted twisted curve points.
# Implements https://datatracker.ietf.org/doc/html/rfc7748#section-5
otbn_library(
    name = "x25519",
    srcs = [
        "x25519.s",
    ],
)

CRYPTOLIB_OTBN_APPS = [
    "run_curve25519",
    "run_p256",
    "run_rsa",
    "run_rsa_keygen",
    "run_rsa_key_from_cofactor",
    "run_p384",
]

[
    coverage_view_test(
        name = "{}_cryptolib_coverage_view".format(app),
        elf = ":{}".format(app),
        kind = "otbn",
    )
    for app in CRYPTOLIB_OTBN_APPS
]

test_suite(
    name = "cryptolib_coverage_view",
    tests = [
        ":{}_cryptolib_coverage_view".format(app)
        for app in CRYPTOLIB_OTBN_APPS
    ],
)
