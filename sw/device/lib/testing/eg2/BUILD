# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//hw/top:defs.bzl", "opentitan_require_top")
load("//rules/opentitan:defs.bzl", "OPENTITAN_CPU")

package(default_visibility = ["//visibility:public"])

cc_library(
    name = "dev",
    srcs = ["eg2_dev.c"],
    hdrs = ["eg2_dev.h"],
    target_compatible_with = [OPENTITAN_CPU] + opentitan_require_top("earlgrey"),
    deps = [
        "//hw/top:top_lib",
        "//hw/top/dt",
    ],
)

cc_library(
    name = "console",
    srcs = ["eg2_console.c"],
    hdrs = ["eg2_console.h"],
    target_compatible_with = [OPENTITAN_CPU] + opentitan_require_top("earlgrey"),
    deps = [
        ":dev",
        "//hw/top:rv_core_ibex_c_regs",
        "//hw/top:uart_c_regs",
        "//sw/device/lib/arch:device",
        "//sw/device/lib/base:macros",
    ],
)
