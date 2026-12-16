# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@rules_python//python:defs.bzl", "py_library")
load("@ot_python_deps//:requirements.bzl", "requirement")

package(default_visibility = ["//visibility:public"])

py_library(
    name = "ipgen",
    srcs = [
        "__init__.py",
        "clkmgr_gen.py",
        "lib.py",
        "manager_split.py",
        "pinmux_gen.py",
        "renderer.py",
        "split_ip.py",
    ],
    imports = [".."],
    deps = [
        "//util/basegen",
        "//util/reggen:gen_rtl",
        "//util/reggen:lib",
        "//util/reggen:params",
        "//util/topgen:lib",
        "//util/topgen:merge",
        requirement("hjson"),
        requirement("mako"),
    ],
)

py_test(
    name = "test_render",
    srcs = ["tests/test_render.py"],
    deps = [
        ":ipgen",
        requirement("pytest"),
    ],
)

filegroup(
    name = "doc_files",
    srcs = [":README.md"],
)
