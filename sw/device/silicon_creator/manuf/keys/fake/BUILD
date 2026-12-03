# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@rules_pkg//pkg:mappings.bzl", "pkg_filegroup", "pkg_files")

package(default_visibility = ["//visibility:public"])

exports_files(glob(["**"]))

filegroup(
    name = "ca_data",
    srcs = [
        ":dice_ca.pem",
        ":dice_mldsa_ca.pem",
        ":ext_ca.pem",
        ":rma_unlock_enc_rsa3072.pub.der",
        ":sk.pkcs8.der",
        ":sk_mldsa.pkcs8.der",
    ],
)

pkg_files(
    name = "dev_files",
    testonly = True,
    srcs = [
        ":ca_data",
    ],
)

pkg_filegroup(
    name = "dev_pkg",
    testonly = True,
    srcs = [
        ":dev_files",
    ],
    prefix = "fake_manuf_keys",
)
