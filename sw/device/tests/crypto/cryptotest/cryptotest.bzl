# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Cryptotest test case definition"""

load(
    "//rules/opentitan:defs.bzl",
    "EARLGREY_SILICON_OWNER_ROM_EXT_ENVS",
    "fpga_params",
    "opentitan_test",
    "qemu_params",
    "silicon_params",
)

# Defines default execution environments for cryptotest targets. All
# opentitan_test must have the following attributes to configure
# each execution environment:
# - cw310
# - cw340
# - silicon
CRYPTOTEST_EXEC_ENVS = {
    "//hw/top_earlgrey:fpga_cw340_test_rom": "fpga_cw340",
    "//hw/top_earlgrey:fpga_cw340_sival_rom_ext": "fpga_cw340",
    "//hw/top_earlgrey:sim_qemu_rom_with_fake_keys": None,
    "//hw/top_earlgrey:sim_qemu_sival_rom_ext": None,
} | EARLGREY_SILICON_OWNER_ROM_EXT_ENVS

FIRMWARE_DEPS = [
    "//sw/device/tests/crypto/cryptotest/firmware:aes",
    "//sw/device/tests/crypto/cryptotest/firmware:aes_gcm",
    "//sw/device/tests/crypto/cryptotest/firmware:aes_kwp",
    "//sw/device/tests/crypto/cryptotest/firmware:cmac",
    "//sw/device/tests/crypto/cryptotest/firmware:drbg",
    "//sw/device/tests/crypto/cryptotest/firmware:ecdh",
    "//sw/device/tests/crypto/cryptotest/firmware:ecdsa",
    "//sw/device/tests/crypto/cryptotest/firmware:ecc_acvp",
    "//sw/device/tests/crypto/cryptotest/firmware:ed25519",
    "//sw/device/tests/crypto/cryptotest/firmware:gmac",
    "//sw/device/tests/crypto/cryptotest/firmware:hash",
    "//sw/device/tests/crypto/cryptotest/firmware:hkdf",
    "//sw/device/tests/crypto/cryptotest/firmware:hmac",
    "//sw/device/tests/crypto/cryptotest/firmware:hmac_drbg",
    "//sw/device/tests/crypto/cryptotest/firmware:kdf",
    "//sw/device/tests/crypto/cryptotest/firmware:kmac",
    "//sw/device/tests/crypto/cryptotest/firmware:mct",
    "//sw/device/tests/crypto/cryptotest/firmware:mldsa",
    "//sw/device/tests/crypto/cryptotest/firmware:mlkem",
    "//sw/device/tests/crypto/cryptotest/firmware:rsa",
    "//sw/device/tests/crypto/cryptotest/firmware:sha",
    "//sw/device/tests/crypto/cryptotest/firmware:sphincsplus",
    "//sw/device/tests/crypto/cryptotest/firmware:stream",
    "//sw/device/tests/crypto/cryptotest/firmware:x25519",
    "//sw/device/lib/base:csr",
    "//sw/device/lib/base:status",
    "//sw/device/lib/testing/test_framework:check",
    "//sw/device/lib/testing/test_framework:ottf_main",
    "//sw/device/lib/testing/test_framework:ujson_ottf",
    "//sw/device/lib/ujson",

    # Include all JSON commands.
    "//sw/device/tests/crypto/cryptotest/json:commands",
]

FIRMWARE_OTBN_DEPS = [
    "//sw/device/tests/crypto/cryptotest/firmware:hash_otbn" if dep == "//sw/device/tests/crypto/cryptotest/firmware:hash" else ("//sw/device/tests/crypto/cryptotest/firmware:hkdf_otbn" if dep == "//sw/device/tests/crypto/cryptotest/firmware:hkdf" else dep)
    for dep in FIRMWARE_DEPS
]

def cryptotest(name, test_vectors, test_args, test_harness, slow_test = False, use_otbn_hash = False, skip_stride = None):
    """A macro for defining a CryptoTest test case.

    Args:
        name: the name of the test.
        test_vectors: the test vectors to use.
        test_args: additional arguments to pass to the test.
        test_harness: the test harness to use.
        slow_test: indicate if the test should be run in the nightly CI.
        use_otbn_hash: whether to link hash_otbn instead of hash.
        skip_stride: optional stride factor to reduce the number of test vectors run.
    """
    tags = ["slow_test"] if slow_test else []
    if test_args:
        if skip_stride != None:
            test_args = "{} --skip-stride={}".format(test_args, skip_stride)
        else:
            test_args = "{} --skip-stride=$((CRYPTOTEST_SKIP_STRIDE+0))".format(test_args)
    deps = FIRMWARE_OTBN_DEPS if use_otbn_hash else FIRMWARE_DEPS
    opentitan_test(
        name = name,
        srcs = ["//sw/device/tests/crypto/cryptotest/firmware:firmware.c"],
        fpga = fpga_params(
            timeout = "long",
            data = test_vectors,
            tags = tags,
            test_cmd = """
                --bootstrap={firmware}
            """ + test_args,
            test_harness = test_harness,
        ),
        fpga_cw340 = fpga_params(
            timeout = "long",
            tags = tags,
            data = test_vectors,
            test_cmd = """
                --bootstrap={firmware}
            """ + test_args,
            test_harness = test_harness,
        ),
        qemu = qemu_params(
            timeout = "eternal",
            data = test_vectors,
            tags = tags,
            test_cmd = test_args,
            test_harness = test_harness,
        ),
        exec_env = CRYPTOTEST_EXEC_ENVS,
        silicon = silicon_params(
            timeout = "eternal",
            tags = tags,
            data = test_vectors,
            test_cmd = """
                --bootstrap={firmware}
            """ + test_args,
            test_harness = test_harness,
        ),
        deps = deps,
    )
