# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@ot_python_deps//:requirements.bzl", "requirement")
load("@rules_python//python:defs.bzl", "py_binary")

package(default_visibility = ["//visibility:public"])

py_library(
    name = "prince",
    srcs = ["prince.py"],
)

py_library(
    name = "secded_gen",
    srcs = ["secded_gen.py"],
    data = ["//util/design/data:secded_cfg.hjson"],
    deps = [
        "//util/basegen",
        requirement("hjson"),
        requirement("mako"),
    ],
)

py_test(
    name = "secded_gen_test",
    srcs = ["test_secded_gen.py"],
    main = "test_secded_gen.py",
    deps = [":secded_gen"],
)

py_binary(
    name = "gen-flash-img",
    srcs = ["gen-flash-img.py"],
    deps = [
        ":secded_gen",
        "//util/design/lib:common",
        "//util/design/lib:otp_mem_map",
        "//util/design/lib:otp_scrambling_keys",
        "//util/design/lib:present",
        "//util/topgen",
        requirement("pyfinite"),
    ],
)

py_binary(
    name = "gen-rram-img",
    srcs = ["gen-rram-img.py"],
    deps = [
        ":secded_gen",
        "//util/design/lib:common",
        "//util/design/lib:otp_mem_map",
        "//util/design/lib:otp_scrambling_keys",
        "//util/design/lib:present",
        "//util/topgen",
        requirement("pyfinite"),
    ],
)

py_binary(
    name = "gen-lc-state-enc",
    srcs = ["gen-lc-state-enc.py"],
    data = ["//hw/ip/lc_ctrl/data:lc_ctrl_state.hjson"],
    imports = ["."],
    deps = [
        ":secded_gen",
        "//util/design/lib:common",
        "//util/design/lib:lc_st_enc",
        requirement("hjson"),
        requirement("mako"),
    ],
)

py_binary(
    name = "gen-otp-img",
    srcs = ["gen-otp-img.py"],
    imports = ["."],
    deps = [
        "//util/design/lib:common",
        "//util/design/lib:otp_mem_img",
        requirement("hjson"),
    ],
)

py_binary(
    name = "gen-otp-mmap",
    srcs = ["gen-otp-mmap.py"],
    deps = [
        "//util/design/lib:common",
        "//util/design/lib:otp_mem_map",
        requirement("hjson"),
    ],
)

py_test(
    name = "otp_gen_test",
    srcs = ["test_otp_gen.py"],
    data = [
        "//hw/top_darjeeling/data/otp:otp_ctrl_mmap.hjson",
        "//util/design/data:otp_ctrl_img.c.tpl",
    ],
    main = "test_otp_gen.py",
    deps = [
        "//util/design/lib:otp_mem_map",
        requirement("hjson"),
        requirement("mako"),
    ],
)

py_binary(
    name = "gen-otp-rot-auth-json",
    srcs = ["gen-otp-rot-auth-json.py"],
    imports = ["."],
    deps = [
        requirement("hjson"),
        requirement("pycryptodome"),
    ],
)

py_binary(
    name = "gen-otp-immutable-rom-ext-json",
    srcs = ["gen-otp-immutable-rom-ext-json.py"],
    imports = ["."],
    deps = [
        "//util/design/lib:immutable_section_processor",
        requirement("hjson"),
    ],
)

py_binary(
    name = "sparse-fsm-encode",
    srcs = ["sparse-fsm-encode.py"],
    imports = ["."],
    deps = ["//util/design/lib:common"],
)

py_test(
    name = "sparse-fsm-encode-test",
    srcs = ["sparse-fsm-encode-test.py"],
    deps = [":sparse-fsm-encode"],
)

filegroup(
    name = "doc_files",
    srcs = ["README.md"],
)
