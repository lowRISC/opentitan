# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load(
    "//rules/opentitan:defs.bzl",
    "EARLGREY_TEST_ENVS",
    "opentitan_test",
    "qemu_params",
)

package(default_visibility = ["//visibility:public"])

cc_library(
    name = "mldsa_test_utils",
    srcs = [
        "mldsa_test_utils.c",
    ],
    hdrs = [
        "mldsa_test_utils.h",
    ],
    deps = [
        "//sw/device/lib/runtime:log",
    ],
)

cc_library(
    name = "mldsa_testvectors",
    srcs = ["mldsa_testvectors.c"],
    hdrs = ["mldsa_testvectors.h"],
    deps = [
        "//third_party/embedpqc:mldsa44_tiny",
        "//third_party/embedpqc:mldsa87_tiny",
    ],
)

opentitan_test(
    name = "mldsa44_tiny_test",
    srcs = ["mldsa44_tiny_test.c"],
    exec_env = EARLGREY_TEST_ENVS,
    deps = [
        ":mldsa_test_utils",
        ":mldsa_testvectors",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib/cert:dice_mldsa_api",
        "//third_party/embedpqc:mldsa44_tiny",
        "//third_party/embedpqc/ports:mldsa44_tiny_caller",
    ],
)

opentitan_test(
    name = "mldsa87_tiny_test",
    srcs = ["mldsa87_tiny_test.c"],
    exec_env = EARLGREY_TEST_ENVS,
    qemu = qemu_params(timeout = "long"),
    deps = [
        ":mldsa_test_utils",
        ":mldsa_testvectors",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/base:status",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib/cert:dice_mldsa_api",
        "//third_party/embedpqc:mldsa87_tiny",
        "//third_party/embedpqc/ports:mldsa87_tiny_caller",
    ],
)

cc_test(
    name = "mldsa_tiny_common_unittest",
    srcs = ["mldsa_tiny_common_unittest.cc"],
    linkopts = [
        "-Wl,--wrap=SHAKE256_init",
        "-Wl,--wrap=SHAKE256_absorb",
        "-Wl,--wrap=SHAKE256_squeeze",
        "-Wl,--wrap=SHAKE256_free",
    ],
    linkstatic = True,
    deps = [
        "//third_party/embedpqc:mldsa_tiny_common",
        "//third_party/embedpqc/ports:shake",
        "@googletest//:gtest_main",
    ],
)
