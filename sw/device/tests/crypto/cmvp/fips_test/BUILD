# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@bazel_skylib//lib:dicts.bzl", "dicts")
load("@provisioning_exts//:cfg.bzl", "EXT_EXEC_ENV_SILICON_ROM_EXT")
load(
    "//rules/opentitan:defs.bzl",
    "EARLGREY_SILICON_OWNER_ROM_EXT_ENVS",
    "fpga_params",
    "opentitan_test",
    "silicon_params",
)

package(default_visibility = ["//visibility:public"])

CMVP_EXEC_ENVS = dicts.add(
    EARLGREY_SILICON_OWNER_ROM_EXT_ENVS,
    EXT_EXEC_ENV_SILICON_ROM_EXT,
    {
        "//hw/top_earlgrey:fpga_cw340_sival_rom_ext": None,
        "//hw/top_earlgrey:fpga_cw340_test_rom": None,
    },
)

FAULT_TESTS = [
    "init_fips_fault_test",
    "aes_fips_fault_test",
    "gcm_fips_fault_test",
    "cmac_fips_fault_test",
    "hash_fips_fault_test",
    "hmac_fips_fault_test",
    "kdf_fips_fault_test",
    "drbg_fips_fault_test",
    "key_transport_fips_fault_test",
    "tdes_fips_fault_test",
    "p256_fips_fault_test",
    "p384_fips_fault_test",
    "curve25519_fips_fault_test",
    "rsa_fips_fault_test",
]

[
    opentitan_test(
        name = name,
        srcs = [name + ".c"],
        exec_env = CMVP_EXEC_ENVS,
        fpga = fpga_params(tags = ["manual"]),
        silicon = silicon_params(tags = ["manual"]),
        deps = [
            "//sw/device/lib/base:csr",
            "//sw/device/lib/base:hardened",
            "//sw/device/lib/crypto",
            "//sw/device/lib/crypto/include:crypto_hdrs",
            "//sw/device/lib/runtime:log",
            "//sw/device/lib/testing/test_framework:check",
            "//sw/device/lib/testing/test_framework:ottf_main",
            "//sw/device/tests/crypto/cmvp:cmvp_test_utils",
        ],
    )
    for name in FAULT_TESTS
]
