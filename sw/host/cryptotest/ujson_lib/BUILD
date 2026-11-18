# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//rules:ujson.bzl", "ujson_rust")
load("@rules_rust//rust:defs.bzl", "rust_binary", "rust_library")

package(default_visibility = ["//visibility:public"])

ujson_rust(
    name = "commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:commands"],
)

ujson_rust(
    name = "aes_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:aes_commands"],
)

ujson_rust(
    name = "aes_gcm_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:aes_gcm_commands"],
)

ujson_rust(
    name = "aes_kwp_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:aes_kwp_commands"],
)

ujson_rust(
    name = "cmac_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:cmac_commands"],
)

ujson_rust(
    name = "gmac_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:gmac_commands"],
)

ujson_rust(
    name = "drbg_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:drbg_commands"],
)

ujson_rust(
    name = "hash_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:hash_commands"],
)

ujson_rust(
    name = "ecdh_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:ecdh_commands"],
)

ujson_rust(
    name = "ecdsa_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:ecdsa_commands"],
)

ujson_rust(
    name = "ecc_acvp_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:ecc_acvp_commands"],
)

ujson_rust(
    name = "ed25519_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:ed25519_commands"],
)

ujson_rust(
    name = "hmac_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:hmac_commands"],
)

ujson_rust(
    name = "hkdf_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:hkdf_commands"],
)

ujson_rust(
    name = "hmac_drbg_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:hmac_drbg_commands"],
)

ujson_rust(
    name = "kdf_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:kdf_commands"],
)

ujson_rust(
    name = "kmac_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:kmac_commands"],
)

ujson_rust(
    name = "mct_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:mct_commands"],
)

ujson_rust(
    name = "mldsa_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:mldsa_commands"],
)

ujson_rust(
    name = "stream_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:stream_commands"],
)

ujson_rust(
    name = "rsa_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:rsa_commands"],
)

ujson_rust(
    name = "sha_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:sha_commands"],
)

ujson_rust(
    name = "sphincsplus_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:sphincsplus_commands"],
)

ujson_rust(
    name = "mlkem_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:mlkem_commands"],
)

ujson_rust(
    name = "x25519_commands_rust",
    srcs = ["//sw/device/tests/crypto/cryptotest/json:x25519_commands"],
)

rust_library(
    name = "cryptotest_commands",
    srcs = [
        "src/aes_commands.rs",
        "src/aes_gcm_commands.rs",
        "src/aes_kwp_commands.rs",
        "src/cmac_commands.rs",
        "src/commands.rs",
        "src/drbg_commands.rs",
        "src/ecc_acvp_commands.rs",
        "src/ecdh_commands.rs",
        "src/ecdsa_commands.rs",
        "src/ed25519_commands.rs",
        "src/gmac_commands.rs",
        "src/hash_commands.rs",
        "src/hkdf_commands.rs",
        "src/hmac_commands.rs",
        "src/hmac_drbg_commands.rs",
        "src/kdf_commands.rs",
        "src/kmac_commands.rs",
        "src/lib.rs",
        "src/mct_commands.rs",
        "src/mldsa_commands.rs",
        "src/mlkem_commands.rs",
        "src/rsa_commands.rs",
        "src/sha_commands.rs",
        "src/sphincsplus_commands.rs",
        "src/stream_commands.rs",
        "src/x25519_commands.rs",
    ],
    compile_data = [
        ":commands_rust",
        ":aes_commands_rust",
        ":aes_gcm_commands_rust",
        ":aes_kwp_commands_rust",
        ":cmac_commands_rust",
        ":gmac_commands_rust",
        ":ecdh_commands_rust",
        ":drbg_commands_rust",
        ":ecdsa_commands_rust",
        ":ecc_acvp_commands_rust",
        ":ed25519_commands_rust",
        ":hash_commands_rust",
        ":hkdf_commands_rust",
        ":hmac_commands_rust",
        ":hmac_drbg_commands_rust",
        ":kdf_commands_rust",
        ":kmac_commands_rust",
        ":mct_commands_rust",
        ":mldsa_commands_rust",
        ":mlkem_commands_rust",
        ":rsa_commands_rust",
        ":sha_commands_rust",
        ":sphincsplus_commands_rust",
        ":stream_commands_rust",
        ":x25519_commands_rust",
    ],
    rustc_env = {
        "commands_loc": "$(execpath :commands_rust)",
        "aes_commands_loc": "$(execpath :aes_commands_rust)",
        "aes_gcm_commands_loc": "$(execpath :aes_gcm_commands_rust)",
        "aes_kwp_commands_loc": "$(execpath :aes_kwp_commands_rust)",
        "cmac_commands_loc": "$(execpath :cmac_commands_rust)",
        "gmac_commands_loc": "$(execpath :gmac_commands_rust)",
        "ecdh_commands_loc": "$(execpath :ecdh_commands_rust)",
        "drbg_commands_loc": "$(execpath :drbg_commands_rust)",
        "ecdsa_commands_loc": "$(execpath :ecdsa_commands_rust)",
        "ecc_acvp_commands_loc": "$(execpath :ecc_acvp_commands_rust)",
        "ed25519_commands_loc": "$(execpath :ed25519_commands_rust)",
        "hash_commands_loc": "$(execpath :hash_commands_rust)",
        "hkdf_commands_loc": "$(execpath :hkdf_commands_rust)",
        "hmac_commands_loc": "$(execpath :hmac_commands_rust)",
        "hmac_drbg_commands_loc": "$(execpath :hmac_drbg_commands_rust)",
        "kdf_commands_loc": "$(execpath :kdf_commands_rust)",
        "kmac_commands_loc": "$(execpath :kmac_commands_rust)",
        "mct_commands_loc": "$(execpath :mct_commands_rust)",
        "mldsa_commands_loc": "$(execpath :mldsa_commands_rust)",
        "mlkem_commands_loc": "$(execpath :mlkem_commands_rust)",
        "rsa_commands_loc": "$(execpath :rsa_commands_rust)",
        "sha_commands_loc": "$(execpath :sha_commands_rust)",
        "sphincsplus_commands_loc": "$(execpath :sphincsplus_commands_rust)",
        "stream_commands_loc": "$(execpath :stream_commands_rust)",
        "x25519_commands_loc": "$(execpath :x25519_commands_rust)",
    },
    deps = [
        "//sw/host/opentitanlib",
        "@crate_index//:arrayvec",
        "@crate_index//:serde",
    ],
)
