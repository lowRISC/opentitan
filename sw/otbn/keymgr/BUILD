# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//rules:otbn.bzl", "otbn_binary", "otbn_library")

package(default_visibility = ["//visibility:public"])

otbn_library(
    name = "keymgr",
    srcs = [
        "keymgr.s",
    ],
)

otbn_library(
    name = "keymgr_strobe",
    srcs = [
        "keymgr_strobe.s",
    ],
)

otbn_library(
    name = "keymgr_hkdf_core",
    srcs = [
        "keymgr_hkdf_core.s",
    ],
)

otbn_binary(
    name = "keymgr_hkdf",
    srcs = [
        "keymgr_hkdf.s",
    ],
    deps = [
        ":keymgr",
        ":keymgr_hkdf_core",
        ":keymgr_strobe",
        "//sw/otbn/crypto/sha2:hkdf_sha384_masked",
        "//sw/otbn/crypto/sha2:sha384_masked",
    ],
)

otbn_binary(
    name = "keymgr_test",
    srcs = [
        # do not sort
        "keymgr.s",
        "keymgr_test.s",
    ],
)
