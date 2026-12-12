# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//rules:ujson.bzl", "ujson_rust")
load("@rules_rust//rust:defs.bzl", "rust_binary")

package(default_visibility = ["//visibility:public"])

rust_binary(
    name = "harness",
    srcs = [
        "src/aes.rs",
        "src/cmac.rs",
        "src/cshake.rs",
        "src/drbg.rs",
        "src/ecdsa.rs",
        "src/eddsa.rs",
        "src/gmac.rs",
        "src/hmac.rs",
        "src/kas_ecc.rs",
        "src/kdf.rs",
        "src/keyver.rs",
        "src/kmac.rs",
        "src/kwp.rs",
        "src/main.rs",
        "src/mct.rs",
        "src/rsa.rs",
        "src/sha.rs",
        "src/stream.rs",
        "src/x25519.rs",
    ],
    edition = "2024",
    deps = [
        "//sw/host/cryptotest/ujson_lib:cryptotest_commands",
        "//sw/host/opentitanlib",
        "@crate_index//:anyhow",
        "@crate_index//:arrayvec",
        "@crate_index//:clap",
        "@crate_index//:deser-hjson",
        "@crate_index//:hex",
        "@crate_index//:humantime",
        "@crate_index//:log",
        "@crate_index//:num-bigint-dig",
        "@crate_index//:rand",
        "@crate_index//:rand_chacha",
        "@crate_index//:serde",
        "@crate_index//:serde_json",
    ],
)
