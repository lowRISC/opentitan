# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@rules_python//python:defs.bzl", "py_binary")

package(default_visibility = ["//visibility:public"])

filegroup(
    name = "doc_files",
    srcs = glob(["**/*.md"]),
)

py_binary(
    name = "standalone",
    srcs = ["standalone.py"],
    imports = ["."],
    deps = [
        "//hw/ip/otbn/dv/otbnsim/sim:load_elf",
        "//hw/ip/otbn/dv/otbnsim/sim:standalonesim",
        "//hw/ip/otbn/dv/otbnsim/sim:stats",
        "//hw/ip/otbn/util/shared:testcase",
    ],
)
