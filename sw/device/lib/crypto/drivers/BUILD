# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

package(
    default_visibility = ["//visibility:public"],
    features = ["cryptolib_warnings"],
)

load("//rules:autogen.bzl", "autogen_cryptolib_build_info")
load("//rules/opentitan:defs.bzl", "OPENTITAN_CPU")
load("//hw/top:defs.bzl", "opentitan_require_top")
load(
    "//rules:cross_platform.bzl",
    "dual_cc_device_library_of",
    "dual_cc_library",
    "dual_inputs",
)
load(
    "//rules/opentitan:defs.bzl",
    "EARLGREY_SILICON_OWNER_ROM_EXT_ENVS",
    "EARLGREY_TEST_ENVS",
    "fpga_params",
    "opentitan_test",
    "qemu_params",
    "verilator_params",
)
load(
    "@bazel_skylib//lib:dicts.bzl",
    "dicts",
)

CRYPTO_EXEC_ENVS = dicts.add(
    EARLGREY_TEST_ENVS,
    EARLGREY_SILICON_OWNER_ROM_EXT_ENVS,
    {
        "//hw/top_earlgrey:fpga_cw340_sival_rom_ext": None,
    },
)

autogen_cryptolib_build_info(name = "cryptolib_build_info")

cc_library(
    name = "cryptolib_build_info_hdrs",
    hdrs = ["cryptolib_build_info.h"],
    deps = ["//sw/device/lib/crypto/include:datatypes"],
)

dual_cc_library(
    name = "alert",
    srcs = dual_inputs(
        device = ["alert.c"],
        host = ["mock_alert.cc"],
    ),
    hdrs = [
        "alert.h",
    ],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = dual_inputs(
        device = [
            "//hw/top:alert_handler_c_regs",
            "//hw/top:sensor_ctrl_c_regs",
            "//hw/top:top_lib",
            "//sw/device/lib/base:bitfield",
            "//sw/device/lib/base:hardened_memory",
            "//sw/device/lib/base:macros",
            "//sw/device/lib/base:mmio",
        ],
        shared = [
            "//sw/device/lib/crypto/impl:status",
        ],
    ),
)

opentitan_test(
    name = "alert_test",
    srcs = ["alert_test.c"],
    exec_env = CRYPTO_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        ":alert",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_alerts",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

cc_library(
    name = "aes",
    srcs = ["aes.c"],
    hdrs = ["aes.h"],
    # We add the compiler option -fno-jump-tables to prevent the compiler making the code position dependent.
    features = ["no_jump_tables"],
    deps = [
        ":rv_core_ibex",
        "//hw/top:aes_c_regs",
        "//hw/top/dt:aes",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:crc32",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crypto/impl:status",
    ],
)

opentitan_test(
    name = "aes_test",
    srcs = ["aes_test.c"],
    exec_env = CRYPTO_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        ":aes",
        ":rv_core_ibex",
        "//hw/top:aes_c_regs",
        "//hw/top/dt:aes",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/crypto/drivers:entropy",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_alerts",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

cc_library(
    name = "keymgr_dpe",
    srcs = ["keymgr_dpe.c"],
    hdrs = [
        "keymgr_dpe.h",
    ],
    # We add the compiler option -fno-jump-tables to prevent the compiler making the code position dependent.
    features = ["no_jump_tables"],
    deps = [
        ":rv_core_ibex",
        "//hw/top:keymgr_dpe_c_regs",
        "//hw/top/dt:keymgr_dpe",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crypto/impl:status",
    ],
)

opentitan_test(
    name = "keymgr_dpe_test",
    srcs = ["keymgr_dpe_test.c"],
    exec_env = CRYPTO_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        ":keymgr_dpe",
        "//hw/top:keymgr_dpe_c_regs",
        "//hw/top/dt:keymgr_dpe",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/crypto/drivers:entropy",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/testing:keymgr_dpe_testutils",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_alerts",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

cc_library(
    name = "kmac",
    srcs = ["kmac.c"],
    hdrs = [
        "kmac.h",
        "//sw/device/lib/crypto/include:datatypes.h",
    ],
    # We add the compiler option -fno-jump-tables to prevent the compiler making the code position dependent.
    features = ["no_jump_tables"],
    deps = [
        ":rv_core_ibex",
        "//hw/top:kmac_c_regs",
        "//hw/top/dt:kmac",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:crc32",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:status",
    ],
)

opentitan_test(
    name = "kmac_test",
    srcs = ["kmac_test.c"],
    exec_env = CRYPTO_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        ":kmac",
        ":rv_core_ibex",
        "//hw/top:kmac_c_regs",
        "//hw/top/dt:kmac",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/crypto/drivers:entropy",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

dual_cc_library(
    name = "entropy",
    srcs = dual_inputs(
        device = ["entropy.c"],
        host = ["mock_entropy.cc"],
    ),
    hdrs = ["entropy.h"],
    # We add the compiler option -fno-jump-tables to prevent the compiler making the code position dependent.
    features = ["no_jump_tables"],
    deps = dual_inputs(
        device = [
            "//hw/top:csrng_c_regs",
            "//hw/top:edn_c_regs",
            "//hw/top:entropy_src_c_regs",
            "//hw/top/dt:csrng",
            "//hw/top/dt:entropy_src",
            "//hw/top/dt:edn",
            "//sw/device/lib/base:abs_mmio",
            "//sw/device/lib/base:bitfield",
            "//sw/device/lib/base:hardened",
            "//sw/device/lib/base:hardened_memory",
            "//sw/device/lib/base:macros",
            "//sw/device/lib/base:math",
            "//sw/device/lib/base:memory",
        ],
        shared = [
            "//sw/device/lib/crypto/impl:state",
            "//sw/device/lib/crypto/impl:status",
        ],
    ),
)

cc_library(
    name = "entropy_kat",
    srcs = ["entropy_kat.c"],
    hdrs = ["entropy_kat.h"],
    deps = [
        ":entropy",
        "//hw/top:csrng_c_regs",
        "//hw/top:edn_c_regs",
        "//hw/top:entropy_src_c_regs",
        "//hw/top/dt:csrng",
        "//hw/top/dt:edn",
        "//hw/top/dt:entropy_src",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/crypto/impl:status",
    ],
)

opentitan_test(
    name = "entropy_test",
    srcs = ["entropy_test.c"],
    exec_env = CRYPTO_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
        tags = ["broken"],  # TODO #16672 test broken by icache
    ),
    deps = [
        ":entropy",
        ":entropy_kat",
        "//hw/top:csrng_c_regs",
        "//hw/top:edn_c_regs",
        "//hw/top:entropy_src_c_regs",
        "//hw/top/dt:csrng",
        "//hw/top/dt:edn",
        "//hw/top/dt:entropy_src",
        "//hw/top/dt:otbn",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/base:multibits",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/dif:otbn",
        "//sw/device/lib/runtime:ibex",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_alerts",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/tests:otbn_randomness_impl",
    ],
)

cc_library(
    name = "hmac",
    srcs = ["hmac.c"],
    hdrs = ["hmac.h"],
    # We add the compiler option -fno-jump-tables to prevent the compiler making the code position dependent.
    features = ["no_jump_tables"],
    deps = [
        "//hw/top:hmac_c_regs",
        "//hw/top/dt:hmac",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:crc32",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/crypto/drivers:entropy",
        "//sw/device/lib/crypto/drivers:rv_core_ibex",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:status",
    ],
)

opentitan_test(
    name = "hmac_test",
    srcs = ["hmac_test.c"],
    exec_env = CRYPTO_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        ":hmac",
        ":rv_core_ibex",
        "//hw/top:hmac_c_regs",
        "//hw/top/dt:hmac",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/crypto/drivers:entropy",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

dual_cc_library(
    name = "rv_core_ibex",
    srcs = dual_inputs(
        device = ["rv_core_ibex.c"],
        host = ["mock_rv_core_ibex.cc"],
    ),
    hdrs = dual_inputs(
        shared = ["rv_core_ibex.h"],
    ),
    # We add the compiler option -fno-jump-tables to prevent the compiler making the code position dependent.
    features = ["no_jump_tables"],
    deps = dual_inputs(
        device = [
            "//hw/top/dt:rv_core_ibex",
            "//hw/top:rv_core_ibex_c_regs",
            "//sw/device/lib/base:abs_mmio",
            "//sw/device/lib/base:csr",
            "//sw/device/lib/base:macros",
        ],
        shared = [
            "//sw/device/lib/base:hardened",
            "//sw/device/lib/crypto/impl:status",
        ],
    ),
)

opentitan_test(
    name = "rv_core_ibex_test",
    srcs = ["rv_core_ibex_test.c"],
    exec_env = CRYPTO_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        ":rv_core_ibex",
        "//hw/top:rv_core_ibex_c_regs",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/base:status",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

cc_library(
    name = "otbn",
    srcs = ["otbn.c"],
    hdrs = ["otbn.h"],
    # We add the compiler option -fno-jump-tables to prevent the compiler making the code position dependent.
    features = ["no_jump_tables"],
    implementation_deps = [
        "//rules:otbn_lz4_dict_lib",
    ],
    deps = [
        ":entropy",
        "//hw/top:otbn_c_regs",
        "//hw/top/dt:otbn",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:crc32",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:lz4",
        "//sw/device/lib/base:random_order",
        "//sw/device/lib/crypto/impl:state",
        "//sw/device/lib/crypto/impl:status",
    ],
)

opentitan_test(
    name = "otbn_test",
    srcs = ["otbn_test.c"],
    exec_env = CRYPTO_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        ":otbn",
        ":rv_core_ibex",
        "//hw/top:otbn_c_regs",
        "//hw/top/dt:otbn",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/crypto/drivers:entropy",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:state",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_alerts",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/tests:otbn_randomness_impl",
    ],
)

test_suite(
    name = "drivers_test_suite",
    tests = [
        ":aes_test",
        ":alert_test",
        ":entropy_test",
        ":hmac_test",
        ":keymgr_dpe_test",
        ":kmac_test",
        ":otbn_test",
        ":rv_core_ibex_test",
    ],
)
