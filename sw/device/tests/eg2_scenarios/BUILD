# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

package(default_visibility = ["//visibility:public"])

cc_library(
    name = "scenario_protocol",
    srcs = ["scenario_protocol.c"],
    hdrs = ["scenario_protocol.h"],
)

cc_test(
    name = "scenario_protocol_unittest",
    srcs = ["scenario_protocol_unittest.cc"],
    deps = [
        ":scenario_protocol",
        "@googletest//:gtest_main",
    ],
)
