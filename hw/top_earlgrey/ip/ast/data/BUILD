# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

package(default_visibility = ["//visibility:public"])

load(
    "//rules:autogen.bzl",
    "autogen_hjson_c_header",
    "autogen_hjson_rust_header",
)

autogen_hjson_c_header(
    name = "ast_c_regs",
    srcs = [
        "ast.hjson",
    ],
)

autogen_hjson_rust_header(
    name = "ast_rust_regs",
    srcs = [
        "ast.hjson",
    ],
)

# AST configuration map of this top, generated from ast_trim.hjson with
# util/design/gen-ast-trim.py. Usable from C and assembly.
cc_library(
    name = "ast_trim",
    hdrs = ["ast_trim.h"],
    deps = [
        ":ast_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
    ],
)

filegroup(
    name = "all_files",
    srcs = glob(["**"]),
)
