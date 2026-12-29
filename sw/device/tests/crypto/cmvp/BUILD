# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@bazel_skylib//lib:dicts.bzl", "dicts")
load("@provisioning_exts//:cfg.bzl", "EXT_EXEC_ENV_SILICON_ROM_EXT")
load("@rules_python//python:defs.bzl", "py_binary")
load(
    "//rules/opentitan:defs.bzl",
    "EARLGREY_SILICON_OWNER_ROM_EXT_ENVS",
    "fpga_params",
    "opentitan_test",
    "silicon_params",
)
load(
    "//sw/device/lib/crypto/configs:fips_fault_inject.bzl",
    "FIPS_ENTROPY_FAULTS",
    "FIPS_ENTROPY_KAT_FAULTS",
    "FIPS_KAT_FAULTS",
    "FIPS_PCT_FAULTS",
    "fips_fault_select",
)
load(":cmvp_test_blob.bzl", "cmvp_mutated_crypto_blob")

package(default_visibility = ["//visibility:public"])

CMVP_EXEC_ENVS = dicts.add(
    EARLGREY_SILICON_OWNER_ROM_EXT_ENVS,
    EXT_EXEC_ENV_SILICON_ROM_EXT,
    {
        "//hw/top_earlgrey:fpga_cw340_sival_rom_ext": None,
        "//hw/top_earlgrey:fpga_cw340_test_rom": None,
    },
)

FIPS_BLOB_COMPAT = select({
    "//sw/device/lib/crypto/configs:type_binary_blob": [],
    "//conditions:default": ["@platforms//:incompatible"],
})

py_binary(
    name = "mutate_blob",
    srcs = ["mutate_blob.py"],
    visibility = ["//visibility:private"],
)

cmvp_mutated_crypto_blob(
    name = "otcrypto_blob_valid",
    testonly = True,
    src = "//sw/device/lib/crypto:otcrypto",
    mode = "none",
    target_compatible_with = FIPS_BLOB_COMPAT,
    deps = ["//sw/device/lib/crypto/include:crypto_hdrs"],
)

cmvp_mutated_crypto_blob(
    name = "otcrypto_blob_neg_bin",
    testonly = True,
    src = "//sw/device/lib/crypto:otcrypto",
    mode = "neg_bin",
    target_compatible_with = FIPS_BLOB_COMPAT,
    deps = ["//sw/device/lib/crypto/include:crypto_hdrs"],
)

cmvp_mutated_crypto_blob(
    name = "otcrypto_blob_neg_hash",
    testonly = True,
    src = "//sw/device/lib/crypto:otcrypto",
    mode = "neg_hash",
    target_compatible_with = FIPS_BLOB_COMPAT,
    deps = ["//sw/device/lib/crypto/include:crypto_hdrs"],
)

cc_library(
    name = "cmvp_test_utils",
    srcs = ["cmvp_test_utils.c"],
    hdrs = ["cmvp_test_utils.h"],
    deps = [
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:status",
        "//sw/device/lib/crypto/include:crypto_hdrs",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/runtime:print",
        "//sw/device/lib/testing/test_framework:check",
    ],
)

cc_library(
    name = "mode_commands",
    srcs = ["mode_commands.c"],
    hdrs = ["mode_commands.h"],
    features = ["-coverage"],
    deps = [
        "//sw/device/lib/ujson",
    ],
)

[
    opentitan_test(
        name = name,
        srcs = ["self_integrity_test.c"],
        exec_env = CMVP_EXEC_ENVS,
        fpga = fpga_params(tags = ["manual"]),
        local_defines = defines,
        silicon = silicon_params(tags = ["manual"]),
        deps = [
            blob_dep,
            ":cmvp_test_utils",
            "//sw/device/lib/base:csr",
            "//sw/device/lib/crypto/include:crypto_hdrs",
            "//sw/device/lib/runtime:ibex",
            "//sw/device/lib/runtime:log",
            "//sw/device/lib/testing/test_framework:check",
            "//sw/device/lib/testing/test_framework:ottf_main",
        ],
    )
    for name, blob_dep, defines in [
        ("self_integrity_test", ":otcrypto_blob_valid", []),
        (
            "self_integrity_neg_bin_test",
            ":otcrypto_blob_neg_bin",
            ["CHECK_SELF_INTEGRITY_BINARY"],
        ),
        (
            "self_integrity_neg_hash_test",
            ":otcrypto_blob_neg_hash",
            ["CHECK_SELF_INTEGRITY_HASH"],
        ),
    ]
]

opentitan_test(
    name = "version_info_test",
    srcs = ["version_info_test.c"],
    exec_env = CMVP_EXEC_ENVS,
    fpga = fpga_params(tags = ["manual"]),
    silicon = silicon_params(tags = ["manual"]),
    deps = [
        ":cmvp_test_utils",
        ":otcrypto_blob_valid",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/crypto/include:crypto_hdrs",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "fips_cmvp_checks_demo",
    srcs = ["fips_cmvp_checks_demo.c"],
    exec_env = CMVP_EXEC_ENVS,
    fpga = fpga_params(
        timeout = "long",
        tags = ["manual"],
    ),
    silicon = silicon_params(
        timeout = "long",
        tags = ["manual"],
    ),
    deps = [
        ":cmvp_test_utils",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crypto",
        "//sw/device/lib/crypto/include:crypto_hdrs",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/runtime:print",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "fips_broken_kat_demo",
    srcs = ["fips_broken_kat_demo.c"],
    exec_env = CMVP_EXEC_ENVS,
    fpga = fpga_params(tags = ["manual"]),
    local_defines = fips_fault_select(FIPS_KAT_FAULTS + FIPS_ENTROPY_KAT_FAULTS),
    silicon = silicon_params(tags = ["manual"]),
    deps = [
        ":cmvp_test_utils",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crypto",
        "//sw/device/lib/crypto/include:crypto_hdrs",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "fips_broken_pct_demo",
    srcs = ["fips_broken_pct_demo.c"],
    exec_env = CMVP_EXEC_ENVS,
    fpga = fpga_params(
        timeout = "long",
        tags = ["manual"],
    ),
    local_defines = fips_fault_select(FIPS_PCT_FAULTS),
    silicon = silicon_params(
        timeout = "long",
        tags = ["manual"],
    ),
    deps = [
        ":cmvp_test_utils",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crypto",
        "//sw/device/lib/crypto/include:crypto_hdrs",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "entropy_health_demo",
    srcs = ["entropy_health_demo.c"],
    exec_env = CMVP_EXEC_ENVS,
    fpga = fpga_params(tags = ["manual"]),
    local_defines = fips_fault_select(FIPS_ENTROPY_FAULTS),
    silicon = silicon_params(tags = ["manual"]),
    deps = [
        ":cmvp_test_utils",
        "//hw/ip/entropy_src/data:entropy_src_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/crypto",
        "//sw/device/lib/crypto/include:crypto_hdrs",
        "//sw/device/lib/runtime:hart",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_alerts",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

[
    opentitan_test(
        name = name,
        srcs = ["mode_firmware.c"],
        exec_env = CMVP_EXEC_ENVS,
        fpga = fpga_params(
            tags = ["manual"],
            test_cmd = "--test=" + mode_arg,
            test_harness = "//sw/host/tests/crypto/mode_kat:harness",
        ),
        linkopts = [
            "-Wl,--defsym=no_ottf_nv_scratch=1",
            "-Wl,--defsym=no_ottf_nv_counter=1",
        ],
        silicon = silicon_params(
            tags = ["manual"],
            test_cmd = "--bootstrap={firmware} --test=" + mode_arg,
            test_harness = "//sw/host/tests/crypto/mode_kat:harness",
        ),
        deps = [
            ":cmvp_test_utils",
            ":mode_commands",
            "//hw/top_earlgrey/sw/autogen:top_earlgrey",
            "//sw/device/lib/base:csr",
            "//sw/device/lib/base:macros",
            "//sw/device/lib/base:status",
            "//sw/device/lib/crypto",
            "//sw/device/lib/crypto/include:crypto_hdrs",
            "//sw/device/lib/runtime:log",
            "//sw/device/lib/testing/test_framework:check",
            "//sw/device/lib/testing/test_framework:ottf_main",
            "//sw/device/lib/testing/test_framework:ujson_ottf",
            "//sw/device/lib/ujson",
        ],
    )
    for name, mode_arg in [
        ("sequence_fips_otcrypto", "sequence"),
        ("show_status_fips_otcrypto", "show_status"),
        ("on_demand_fips_otcrypto", "on_demand"),
        ("on_demand_conditional_fips_otcrypto", "on_demand_conditional"),
        ("mode_fips_otcrypto", "mode"),
    ]
]
