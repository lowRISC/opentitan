# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@rules_rust//rust:defs.bzl", "rust_binary")
load("//rules:ujson.bzl", "ujson_rust")

package(default_visibility = ["//visibility:public"])

ujson_rust(
    name = "mode_commands_rust",
    srcs = ["//sw/device/tests/crypto/cmvp:mode_commands"],
)

rust_binary(
    name = "harness",
    srcs = [
        "src/main.rs",
        "src/mode_commands.rs",
    ],
    compile_data = [
        ":mode_commands_rust",
    ],
    edition = "2024",
    rustc_env = {
        "mode_commands_loc": "$(execpath :mode_commands_rust)",
    },
    deps = [
        "//sw/host/opentitanlib",
        "@crate_index//:anyhow",
        "@crate_index//:arrayvec",
        "@crate_index//:clap",
        "@crate_index//:humantime",
        "@crate_index//:log",
        "@crate_index//:serde",
    ],
)
