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

otbn_sim_test_suite(
    name = "keymgr_hkdf_test",
    srcs = [
        "keymgr_hkdf_core_test.s",
    ],
    tests = [
        "keymgr_hkdf_adv_144b_test.hjson",
        "keymgr_hkdf_empty_0b_test.hjson",
        "keymgr_hkdf_exact_128b_test.hjson",
        "keymgr_hkdf_gen_100b_test.hjson",
        "keymgr_hkdf_invalid_len_test.hjson",
        "keymgr_hkdf_max_248b_test.hjson",
        "keymgr_hkdf_odd_133b_test.hjson",
    ],
    deps = [
        "//sw/otbn/crypto/sha2:hkdf_sha384_masked",
        "//sw/otbn/crypto/sha2:sha384_masked",
        "//sw/otbn/keymgr:keymgr_hkdf_core",
    ],
)
