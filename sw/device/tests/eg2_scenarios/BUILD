# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

package(default_visibility = ["//visibility:public"])

cc_library(
    name = "scenario_protocol",
    srcs = ["scenario_protocol.c"],
    hdrs = [
        "scenario.h",
        "scenario_ids.h",
        "scenario_protocol.h",
    ],
)

cc_test(
    name = "scenario_protocol_unittest",
    srcs = ["scenario_protocol_unittest.cc"],
    deps = [
        ":scenario_protocol",
        "@googletest//:gtest_main",
    ],
)

# The session and the scenario switch; a test image adds its scenarios.
cc_library(
    name = "dispatcher",
    srcs = [
        "eg2_scenarios.c",
        "scenario_dispatch.c",
    ],
    hdrs = ["scenario_internal.h"],
    deps = [
        ":scenario_protocol",
        "//hw/top:pinmux_c_regs",
        "//hw/top:spi_device_c_regs",
        "//hw/top:top_lib",
        "//sw/device/lib/arch:device",
        "//sw/device/lib/dif:spi_device",
        "//sw/device/lib/testing/eg2:test",
    ],
    alwayslink = True,
)
