# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//rules:autogen.bzl", "autogen_stamp_include")
load("//rules:stamp.bzl", "stamp_flag")
load("//rules/opentitan:defs.bzl", "OPENTITAN_PLATFORM")

package(default_visibility = ["//visibility:public"])

# See stamp.bzl for explanation.
stamp_flag(name = "stamp_flag")

# This target provides a C header containing all stamping variables.
#
#  By default, or when building with --nostamp, this rule produces an empty
#  C header file.
#
#  When building with --stamp, this rule will output a C header like the
#  following example:
#    #define BAZEL_BUILD_SCM_REVISION_SHORT 0d6b3555
#    #define BAZEL_BUILD_SCM_STATUS clean
#    #define BAZEL_BUILD_TIMESTAMP 1743189267
#    ...
#
# To avoid rebuilding to all dependents as transitive header, this generated
# file should be included in srcs instead of deps.
autogen_stamp_include(
    name = "autogen_stamp_include",
)

# Sentinel target indicating no shared OTBN LZ4 dictionary is in use.
filegroup(
    name = "no_otbn_lz4_dict",
)

# Shared preset LZ4 dictionary target used to compress/decompress OTBN applets.
# Defaults to :no_otbn_lz4_dict (disabled); override via --otbn_lz4_dict=<target>,
# e.g. --otbn_lz4_dict=//sw/device/lib/crypto:otcrypto_lz4_dict.
label_flag(
    name = "otbn_lz4_dict",
    build_setting_default = ":no_otbn_lz4_dict",
)

config_setting(
    name = "otbn_lz4_dict_rv32",
    constraint_values = ["@platforms//cpu:riscv32"],
)

config_setting(
    name = "no_otbn_lz4_dict_rv32",
    constraint_values = ["@platforms//cpu:riscv32"],
    flag_values = {
        ":otbn_lz4_dict": "//rules:no_otbn_lz4_dict",
    },
)

# Links the active shared OTBN LZ4 dictionary and defines OTBN_SHARED_LZ4_DICT
# on RV32 builds when --otbn_lz4_dict is enabled; empty otherwise.
cc_library(
    name = "otbn_lz4_dict_lib",
    defines = select({
        ":no_otbn_lz4_dict_rv32": [],
        ":otbn_lz4_dict_rv32": ["OTBN_SHARED_LZ4_DICT"],
        "//conditions:default": [],
    }),
    deps = select({
        ":no_otbn_lz4_dict_rv32": [],
        ":otbn_lz4_dict_rv32": [":otbn_lz4_dict"],
        "//conditions:default": [],
    }),
)
