# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@rules_python//python:defs.bzl", "py_binary", "py_library", "py_test")
load("@ot_python_deps//:requirements.bzl", "requirement")
load("//hw/top:defs.bzl", "ALL_TOPS")
load("//rules/opentitan:hw.bzl", "get_top_attr")

package(default_visibility = ["//visibility:public"])

py_library(
    name = "mem",
    srcs = ["mem.py"],
    imports = ["."],
    deps = [
        "//util/design:secded_gen",
        requirement("pyelftools"),
    ],
)

py_binary(
    name = "scramble_image",
    srcs = ["scramble_image.py"],
    deps = [
        ":mem",
        "//util/design:prince",
        "//util/design:secded_gen",
        requirement("hjson"),
        requirement("pycryptodome"),
    ],
)

py_test(
    name = "scramble_image_test",
    srcs = ["scramble_image_test.py"],
    data = [get_top_attr(top, "hjson") for top in ALL_TOPS] + [
        secrets
        for top in ALL_TOPS
        for secrets in get_top_attr(top, "secret_cfgs", False, {}).values()
    ],
    deps = [
        ":mem",
        ":scramble_image",
        "//util/design:secded_gen",
    ],
)
