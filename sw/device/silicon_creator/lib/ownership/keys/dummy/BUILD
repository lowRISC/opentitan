# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@opentitan_signing_infra//signing:defs.bzl", "keyset")
load("@rules_pkg//pkg:mappings.bzl", "pkg_filegroup", "pkg_files")

package(default_visibility = ["//visibility:public"])

filegroup(
    name = "all_keys",
    srcs = glob([
        "*.der",
        "*.pem",
    ]),
)

filegroup(
    name = "owner_key",
    srcs = ["owner_ecdsa_p256.der"],
)

filegroup(
    name = "owner_key_pub",
    srcs = ["owner_ecdsa_p256.pub.der"],
)

filegroup(
    name = "activate_key",
    srcs = ["activate_ecdsa_p256.der"],
)

filegroup(
    name = "activate_key_pub",
    srcs = ["activate_ecdsa_p256.pub.der"],
)

filegroup(
    name = "unlock_key",
    srcs = ["unlock_ecdsa_p256.der"],
)

filegroup(
    name = "all_zero_sig",
    srcs = ["all_zero_sig.bin"],
)

filegroup(
    name = "owner_key_spx",
    srcs = ["owner_spx.pem"],
)

filegroup(
    name = "owner_key_spx_pub",
    srcs = ["owner_spx.pub.pem"],
)

filegroup(
    name = "activate_key_spx",
    srcs = ["activate_spx.pem"],
)

filegroup(
    name = "activate_key_spx_pub",
    srcs = ["activate_spx.pub.pem"],
)

filegroup(
    name = "unlock_key_spx",
    srcs = ["unlock_spx.pem"],
)

filegroup(
    name = "app_prod_ecdsa_pub",
    srcs = ["app_prod_ecdsa_p256.pub.der"],
)

pkg_files(
    name = "dev_files",
    testonly = True,
    srcs = [
        ":activate_key_pub",
        ":activate_key_spx_pub",
        ":app_prod_ecdsa_pub",
        ":owner_key",
        ":owner_key_pub",
        ":owner_key_spx",
        ":owner_key_spx_pub",
        "//sw/device/silicon_creator/lib/ownership/keys/dummy:ecdsa_keyset",
    ],
)

pkg_filegroup(
    name = "dev_pkg",
    testonly = True,
    srcs = [
        ":dev_files",
    ],
    prefix = "dummy_keys",
)

keyset(
    name = "ecdsa_keyset",
    build_setting_default = "",
    keys = {
        "app_prod_ecdsa_p256.der": "app_prod_0",
    },
    keytype = "ecdsa",
    profile = "local",
    tool = "//signing/tokens:local",
)
