# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

package(
    default_visibility = ["//visibility:public"],
    features = ["cryptolib_warnings"],
)

load("//rules:autogen.bzl", "autogen_cryptolib_build_info")
load("//rules/opentitan:defs.bzl", "OPENTITAN_CPU")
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
    "cw310_params",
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
    deps = dual_inputs(
        device = [
            "//hw/top_earlgrey:alert_handler_c_regs",
            "//hw/top_earlgrey/ip/sensor_ctrl/data:sensor_ctrl_c_regs",
            "//hw/top_earlgrey/sw/autogen:top_earlgrey",
            "//sw/device/lib/base:abs_mmio",
            "//sw/device/lib/base:bitfield",
            "//sw/device/lib/base:hardened_memory",
            "//sw/device/lib/base:macros",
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
    deps = [
        ":rv_core_ibex",
        "//hw/ip/aes/data:aes_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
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
        "//hw/ip/aes/data:aes_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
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
    name = "keymgr",
    srcs = ["keymgr.c"],
    hdrs = [
        "keymgr.h",
    ],
    deps = [
        ":rv_core_ibex",
        "//hw/ip/keymgr/data:keymgr_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crypto/impl:status",
    ],
)

opentitan_test(
    name = "keymgr_test",
    srcs = ["keymgr_test.c"],
    exec_env = CRYPTO_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        ":keymgr",
        "//hw/ip/keymgr/data:keymgr_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/crypto/drivers:entropy",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/testing:keymgr_testutils",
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
    deps = [
        ":rv_core_ibex",
        "//hw/ip/kmac/data:kmac_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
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
        "//hw/ip/kmac/data:kmac_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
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
    local_defines = select({
        "//sw/device/lib/crypto/configs:fault_entropy_repcnt": ["FIPS_DEMO_FAIL_ENTROPY_REPCNT"],
        "//sw/device/lib/crypto/configs:fault_entropy_repcnts": ["FIPS_DEMO_FAIL_ENTROPY_REPCNTS"],
        "//sw/device/lib/crypto/configs:fault_entropy_adaptp_hi": ["FIPS_DEMO_FAIL_ENTROPY_ADAPTP_HI"],
        "//sw/device/lib/crypto/configs:fault_entropy_adaptp_lo": ["FIPS_DEMO_FAIL_ENTROPY_ADAPTP_LO"],
        "//sw/device/lib/crypto/configs:fault_entropy_bucket": ["FIPS_DEMO_FAIL_ENTROPY_BUCKET"],
        "//sw/device/lib/crypto/configs:fault_entropy_markov_hi": ["FIPS_DEMO_FAIL_ENTROPY_MARKOV_HI"],
        "//sw/device/lib/crypto/configs:fault_entropy_markov_lo": ["FIPS_DEMO_FAIL_ENTROPY_MARKOV_LO"],
        "//conditions:default": [],
    }),
    deps = dual_inputs(
        device = [
            "//hw/ip/csrng/data:csrng_c_regs",
            "//hw/ip/edn/data:edn_c_regs",
            "//hw/ip/entropy_src/data:entropy_src_c_regs",
            "//hw/top_earlgrey/sw/autogen:top_earlgrey",
            "//sw/device/lib/base:abs_mmio",
            "//sw/device/lib/base:hardened_memory",
            "//sw/device/lib/base:bitfield",
            "//sw/device/lib/base:hardened",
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
    local_defines = select({
        "//sw/device/lib/crypto/configs:fault_kat_rng": ["FIPS_DEMO_FAIL_KAT_RNG"],
        "//sw/device/lib/crypto/configs:fault_kat_entropy_sha3": ["FIPS_DEMO_FAIL_KAT_ENTROPY_SHA3"],
        "//conditions:default": [],
    }),
    deps = [
        ":entropy",
        "//hw/ip/csrng/data:csrng_c_regs",
        "//hw/ip/edn/data:edn_c_regs",
        "//hw/ip/entropy_src/data:entropy_src_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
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
    fpga = fpga_params(tags = ["coverage"]),
    verilator = verilator_params(
        timeout = "long",
        tags = ["broken"],  # TODO #16672 test broken by icache
    ),
    deps = [
        ":entropy",
        ":entropy_kat",
        "//hw/ip/csrng/data:csrng_c_regs",
        "//hw/ip/edn/data:edn_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/dif:otbn",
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
    deps = [
        "//hw/ip/hmac/data:hmac_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:crc32",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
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
        "//hw/ip/hmac/data:hmac_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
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
    deps = dual_inputs(
        device = [
            "//hw/top_earlgrey/sw/autogen:top_earlgrey",
            "//hw/ip/rv_core_ibex/data:rv_core_ibex_c_regs",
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
        "//hw/ip/rv_core_ibex/data:rv_core_ibex_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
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
    deps = [
        "//hw/ip/otbn/data:otbn_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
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
        "//hw/ip/otbn/data:otbn_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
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
        ":keymgr_test",
        ":kmac_test",
        ":otbn_test",
        ":rv_core_ibex_test",
    ],
)
