# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//rules:otbn.bzl", "otbn_sim_test_suite")

package(default_visibility = ["//visibility:public"])

otbn_sim_test_suite(
    name = "keymgr_strobe_test",
    srcs = [
        "keymgr_strobe_test.s",
    ],
    tests = [
        "keymgr_strobe_invalid_hi_bits_test.hjson",
        "keymgr_strobe_noncontiguous_test.hjson",
        "keymgr_strobe_test.hjson",
    ],
    deps = [
        "//sw/otbn/keymgr:keymgr_strobe",
    ],
)
