# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load(
    "@bazel_skylib//lib:dicts.bzl",
    "dicts",
)
load("//rules:autogen.bzl", "autogen_cryptotest_header")
load("//hw/top:defs.bzl", "opentitan_require_top")
load(
    "//rules/opentitan:defs.bzl",
    "EARLGREY_SILICON_OWNER_ROM_EXT_ENVS",
    "EARLGREY_TEST_ENVS",
    "fpga_params",
    "opentitan_binary",
    "opentitan_binary_blob",
    "opentitan_test",
    "qemu_params",
    "silicon_params",
    "verilator_params",
)
load(
    "@provisioning_exts//:cfg.bzl",
    "EXT_EXEC_ENV_SILICON_ROM_EXT",
)
load("@ot_python_deps//:requirements.bzl", "requirement")
load("//sw/device/lib/crypto/configs:fips_wrapper.bzl", "fips_transition_test", "fips_wrap_opentitan_test")

package(default_visibility = ["//visibility:public"])

CRYPTOTEST_EXEC_ENVS = dicts.add(
    EARLGREY_TEST_ENVS,
    EARLGREY_SILICON_OWNER_ROM_EXT_ENVS,
    {
        "//hw/top_earlgrey:fpga_cw340_sival_rom_ext": None,
    },
)

# Specifying more restricted platforms for the FIPS tests
# due to the transition environment not allowing to pass other flags
# such as Verilator flags
CRYPTOTEST_FIPS_EXEC_ENVS = dicts.add(
    EXT_EXEC_ENV_SILICON_ROM_EXT,
    {
        "//hw/top_earlgrey:fpga_cw340_sival_rom_ext": None,
    },
)

cc_library(
    name = "otcrypto_interface",
    srcs = ["otcrypto_interface.c"],
    hdrs = ["otcrypto_interface.h"],
    deps = [
        "//sw/device/lib/crypto:crypto_exported_for_test",
    ],
)

opentitan_binary(
    name = "otcrypto_export_size",
    testonly = True,
    srcs = [
        "otcrypto_export_size.c",
        "//sw/device/silicon_owner/bare_metal:bare_metal_start",
    ],
    # Disable link-time optimization to preserve unused cryptolib functions.
    copts = ["-fno-lto"],
    exec_env = [
        "//hw/top_earlgrey:fpga_cw340_rom_ext",
    ],
    linker_script = "//sw/device/silicon_owner/bare_metal:ld_slot_a",
    manifest = "//sw/device/silicon_owner/bare_metal:manifest",
    deps = [
        ":otcrypto_interface",
        "//sw/device/lib/crt",
        "//sw/device/silicon_creator/lib:manifest_def",
    ],
)

opentitan_test(
    name = "tdes_functest",
    srcs = ["tdes_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        ":tdes_testvectors",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl:tdes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

cc_library(
    name = "tdes_testvectors",
    srcs = ["tdes_testvectors.h"],
    deps = [
        "//sw/device/lib/crypto/impl:tdes",
    ],
)

opentitan_test(
    name = "aes_functest",
    srcs = ["aes_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        ":aes_testvectors",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "aes_kwp_kat_functest",
    srcs = ["aes_kwp_kat_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl/aes_kwp",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "aes_kwp_functest",
    srcs = ["aes_kwp_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/impl:aes",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/crypto/impl/aes_kwp",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "aes_kwp_sideload_functest",
    srcs = ["aes_kwp_sideload_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    qemu = qemu_params(
        globals = {
            # Test uses rstmgr, keep running on fatal resets:
            "ot-rstmgr.fatal_reset": 0,
        },
    ),
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/impl:aes",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:keymgr_dpe_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "aes_sideload_functest",
    srcs = ["aes_sideload_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    qemu = qemu_params(
        globals = {
            # Test uses rstmgr, keep running on fatal resets:
            "ot-rstmgr.fatal_reset": 0,
        },
    ),
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:aes",
        "//sw/device/lib/crypto/drivers:keymgr_dpe",
        "//sw/device/lib/crypto/impl:aes",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:keymgr_dpe_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

cc_library(
    name = "aes_testvectors",
    srcs = ["aes_testvectors.h"],
    deps = [
        "//sw/device/lib/crypto/impl:aes",
    ],
)

opentitan_test(
    name = "aes_gcm_functest",
    srcs = ["aes_gcm_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "eternal",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        ":aes_gcm_testutils",
        ":aes_gcm_testvectors",
        "//sw/device/lib/crypto/impl:aes_gcm",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:keymgr_dpe_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

cc_library(
    name = "aes_gcm_testutils",
    srcs = ["aes_gcm_testutils.c"],
    hdrs = ["aes_gcm_testutils.h"],
    deps = [
        "//sw/device/lib/crypto/impl:aes_gcm",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:profile",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/tests/crypto/lib:crypto_test_lib",
    ],
)

cc_library(
    name = "aes_gcm_testvectors",
    srcs = ["aes_gcm_testvectors.h"],
    deps = [
        ":aes_gcm_testutils",
    ],
)

opentitan_test(
    name = "aes_gcm_timing_functest",
    srcs = ["aes_gcm_timing_functest.c"],
    exec_env = dicts.add(
        CRYPTOTEST_EXEC_ENVS,
        {
            # This test expects constant cycle count which cannot be guaranteed # on the RRAM.
            # see https://github.com/lowRISC/opentitan/issues/30895
            "//hw/top_earlgrey:fpga_cw340_sival_rom_ext": "fpga_sival_skip_ci",
            "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": "fpga_sival_skip_ci",
        },
    ),
    fpga_sival_skip_ci = fpga_params(
        tags = ["skip_in_ci"],
    ),
    verilator = verilator_params(
        timeout = "long",
        tags = ["broken"],
    ),
    deps = [
        ":aes_gcm_testvectors",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl/aes_gcm",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:profile",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecc_p256_dice_functest",
    srcs = ["ecc_p256_dice_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "eternal",
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:entropy",
        "//sw/device/lib/crypto/drivers:keymgr_dpe",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_p256",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/crypto/impl/ecc:p256",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:hexstr",
        "//sw/device/lib/testing:keymgr_dpe_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib/base:util",
        "//sw/device/silicon_creator/lib/cert:dice_keys",
        "//sw/device/silicon_creator/manuf/base:perso_tlv_data",
        "//sw/device/silicon_creator/manuf/lib:nvm_info_field",
    ],
)

# Get a shifted binary blob of the cryptolib API for testing PIC-ness.
opentitan_binary_blob(
    name = "otcrypto_binary_blob_api_shifted",
    collect_code_coverage = 0,
    config = select({
        "//sw/device/lib/crypto/configs:crypto_fips_all": "//sw/device/lib/crypto/configs:crypto_fips_all.txt",
        "//sw/device/lib/crypto/configs:crypto_fips_dev": "//sw/device/lib/crypto/configs:crypto_fips_dev.txt",
        "//sw/device/lib/crypto/configs:crypto_fips_lightweight": "//sw/device/lib/crypto/configs:crypto_fips_lightweight.txt",
        "//conditions:default": None,
    }),
    deps_blob = [
        "//sw/device/lib/crypto:otcrypto_api",
        "//sw/device/lib/crypto/include:crypto_hdrs",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/runtime:log",
    ],
    rom_origin = "0x10000",
    target_compatible_with = select({
        "//sw/device/lib/crypto/configs:crypto_fips_all": [],
        "//sw/device/lib/crypto/configs:crypto_fips_dev": [],
        "//sw/device/lib/crypto/configs:crypto_fips_lightweight": [],
        "//conditions:default": ["@platforms//:incompatible"],
    }) + opentitan_require_top("earlgrey"),
    transitive_features = [
        "no_jump_tables",
        "minsize",
    ],
    deps = [
        "//hw/top:top_lib",
        "//sw/device/lib/crypto/include:crypto_hdrs",
    ],
)

filegroup(
    name = "otcrypto_elf_base",
    srcs = ["//sw/device/lib/crypto:otcrypto_binary_blob_api"],
    output_group = "elf_file",
)

filegroup(
    name = "otcrypto_dis_base",
    srcs = ["//sw/device/lib/crypto:otcrypto_binary_blob_api"],
    output_group = "dis_file",
)

filegroup(
    name = "otcrypto_elf_shifted",
    srcs = [":otcrypto_binary_blob_api_shifted"],
    output_group = "elf_file",
)

filegroup(
    name = "otcrypto_dis_shifted",
    srcs = [":otcrypto_binary_blob_api_shifted"],
    output_group = "dis_file",
)

# Internal target, to be used for otcrypto_pic_test
py_test(
    name = "internal_otcrypto_pic_test",
    srcs = ["otcrypto_pic_test.py"],
    main = "otcrypto_pic_test.py",
    tags = ["manual"],
    deps = [
        "@rules_python//python/runfiles",
    ],
)

# Verify whether the binary blob of the cryptolib API is position-independent
# by checking that the symbol addresses are appropriately shifted when
# shifting the library in memory.
# Run the test with config=crypto_fips_all
fips_transition_test(
    name = "otcrypto_pic_test",
    actual_test = ":internal_otcrypto_pic_test",
    args = [
        "--elf-base=$(location :otcrypto_elf_base)",
        "--elf-offset=$(location :otcrypto_elf_shifted)",
        "--dis-base=$(location :otcrypto_dis_base)",
        "--dis-offset=$(location :otcrypto_dis_shifted)",
        "--objcopy=$(location @lowrisc_rv32imcb_toolchain//:bin/riscv32-unknown-elf-objcopy)",
        "--objdump=$(location @lowrisc_rv32imcb_toolchain//:bin/riscv32-unknown-elf-objdump)",
        "--nm=$(location @lowrisc_rv32imcb_toolchain//:bin/riscv32-unknown-elf-nm)",
    ],
    data = [
        ":otcrypto_dis_base",
        ":otcrypto_dis_shifted",
        ":otcrypto_elf_base",
        ":otcrypto_elf_shifted",
        "@lowrisc_rv32imcb_toolchain//:bin/riscv32-unknown-elf-nm",
        "@lowrisc_rv32imcb_toolchain//:bin/riscv32-unknown-elf-objcopy",
        "@lowrisc_rv32imcb_toolchain//:bin/riscv32-unknown-elf-objdump",
    ],
)

fips_transition_test(
    name = "otcrypto_pic_test_lightweight",
    actual_test = ":internal_otcrypto_pic_test",
    args = [
        "--elf-base=$(location :otcrypto_elf_base)",
        "--elf-offset=$(location :otcrypto_elf_shifted)",
        "--dis-base=$(location :otcrypto_dis_base)",
        "--dis-offset=$(location :otcrypto_dis_shifted)",
        "--objcopy=$(location @lowrisc_rv32imcb_toolchain//:bin/riscv32-unknown-elf-objcopy)",
        "--objdump=$(location @lowrisc_rv32imcb_toolchain//:bin/riscv32-unknown-elf-objdump)",
        "--nm=$(location @lowrisc_rv32imcb_toolchain//:bin/riscv32-unknown-elf-nm)",
    ],
    data = [
        ":otcrypto_dis_base",
        ":otcrypto_dis_shifted",
        ":otcrypto_elf_base",
        ":otcrypto_elf_shifted",
        "@lowrisc_rv32imcb_toolchain//:bin/riscv32-unknown-elf-nm",
        "@lowrisc_rv32imcb_toolchain//:bin/riscv32-unknown-elf-objcopy",
        "@lowrisc_rv32imcb_toolchain//:bin/riscv32-unknown-elf-objdump",
    ],
    fips_config = "crypto_fips_lightweight",
)

opentitan_test(
    name = "config_functest",
    srcs = ["config_functest.c"],
    # This test does not work on cw310 since it does not connect the jittery clock
    exec_env = dicts.add(
        EARLGREY_SILICON_OWNER_ROM_EXT_ENVS,
        {
            "//hw/top_earlgrey:fpga_cw340_sival_rom_ext": None,
        },
    ),
    verilator = verilator_params(
        timeout = "eternal",
    ),
    deps = [
        "//hw/top:aes_c_regs",
        "//hw/top:alert_handler_c_regs",
        "//hw/top/dt:aes",
        "//hw/top/dt:alert_handler",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/crypto/include:datatypes",
        "//sw/device/lib/runtime:irq",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:randomness_quality",
        "//sw/device/lib/testing/test_framework:ottf_alerts",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "cmac_functest",
    srcs = ["cmac_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "eternal",
    ),
    deps = [
        "//sw/device/lib/crypto/impl:cmac",
        "//sw/device/lib/crypto/impl:cmac_kdf",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/tests/crypto/lib:crypto_test_lib",
    ],
)

opentitan_test(
    name = "drbg_functest",
    srcs = ["drbg_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "eternal",
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:drbg",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:randomness_quality",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecc_ed25519_point_on_curve_check_functest",
    srcs = ["ecc_ed25519_point_on_curve_check_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_curve25519",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/include:datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecc_p256_point_on_curve_check_functest",
    srcs = ["ecc_p256_point_on_curve_check_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_p256",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/include:datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecc_p256_base_point_mult_functest",
    srcs = ["ecc_p256_base_point_mult_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_p256",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/include:datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecc_p256_arith_share_private_key_functest",
    srcs = ["ecc_p256_arith_share_private_key_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:drbg",
        "//sw/device/lib/crypto/impl:ecc_p256",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/include:datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecc_p256_key_import_export_functest",
    srcs = ["ecc_p256_key_import_export_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_p256",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/impl/ecc:p256",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecc_p384_point_on_curve_check_functest",
    srcs = ["ecc_p384_point_on_curve_check_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_p384",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/include:datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecc_p384_key_import_export_functest",
    srcs = ["ecc_p384_key_import_export_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_p384",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/impl/ecc:p384",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecc_p384_base_point_mult_functest",
    srcs = ["ecc_p384_base_point_mult_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_p384",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/include:datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecc_p384_arith_share_private_key_functest",
    srcs = ["ecc_p384_arith_share_private_key_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:drbg",
        "//sw/device/lib/crypto/impl:ecc_p384",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/include:datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:entropy_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecdh_p256_functest",
    srcs = ["ecdh_p256_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "eternal",
    ),
    deps = [
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_p256",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecdh_p384_functest",
    srcs = ["ecdh_p384_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "eternal",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_p384",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "pct_functest",
    srcs = ["pct_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    fpga = fpga_params(
        timeout = "long",
        tags = ["manual"],
    ),
    verilator = verilator_params(
        timeout = "eternal",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crypto",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/include:crypto_hdrs",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

fips_wrap_opentitan_test(
    name = "pct_functest",
    exec_env = CRYPTOTEST_FIPS_EXEC_ENVS,
)

opentitan_test(
    name = "ecdh_p256_sideload_functest",
    srcs = ["ecdh_p256_sideload_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    qemu = qemu_params(
        globals = {
            # Test uses rstmgr, keep running on fatal resets:
            "ot-rstmgr.fatal_reset": 0,
        },
    ),
    verilator = verilator_params(
        timeout = "eternal",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_p256",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:keymgr_dpe_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecdh_p384_sideload_functest",
    srcs = ["ecdh_p384_sideload_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    qemu = qemu_params(
        globals = {
            # Test uses rstmgr, keep running on fatal resets:
            "ot-rstmgr.fatal_reset": 0,
        },
    ),
    verilator = verilator_params(
        timeout = "eternal",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_p384",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:keymgr_dpe_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecdsa_p256_functest",
    srcs = ["ecdsa_p256_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_p256",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/include:datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

cc_library(
    name = "mldsa87_keygen_testvectors",
    srcs = ["mldsa87_keygen_testvectors.h"],
    deps = [
        "//sw/device/lib/crypto/impl:mldsa",
    ],
)

cc_library(
    name = "mldsa87_sign_testvectors",
    srcs = ["mldsa87_sign_testvectors.h"],
    deps = [
        "//sw/device/lib/crypto/impl:mldsa",
    ],
)

cc_library(
    name = "mldsa87_verify_testvectors",
    srcs = ["mldsa87_verify_testvectors.h"],
    deps = [
        "//sw/device/lib/crypto/impl:mldsa",
    ],
)

opentitan_test(
    name = "mldsa87_keygen_functest",
    srcs = ["mldsa87_keygen_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        ":mldsa87_keygen_testvectors",
        "//sw/device/lib/crypto/drivers:kmac",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:mldsa",
        "//sw/device/lib/crypto/impl/mldsa",
        "//sw/device/lib/testing:entropy_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "mlkem1024_functest",
    srcs = ["mlkem1024_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:kmac",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:mlkem",
        "//sw/device/lib/crypto/impl/mlkem",
        "//sw/device/lib/testing:entropy_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "mldsa87_sign_functest",
    srcs = ["mldsa87_sign_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        ":mldsa87_sign_testvectors",
        "//sw/device/lib/crypto/drivers:kmac",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:mldsa",
        "//sw/device/lib/testing:entropy_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "mldsa87_verify_functest",
    srcs = ["mldsa87_verify_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        ":mldsa87_verify_testvectors",
        "//sw/device/lib/crypto/drivers:kmac",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:mldsa",
        "//sw/device/lib/testing:entropy_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecdsa_p384_functest",
    srcs = ["ecdsa_p384_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_p384",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/include:datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecdsa_p256_sideload_functest",
    srcs = ["ecdsa_p256_sideload_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    qemu = qemu_params(
        globals = {
            # Test uses rstmgr, keep running on fatal resets:
            "ot-rstmgr.fatal_reset": 0,
        },
    ),
    verilator = verilator_params(
        timeout = "eternal",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:keymgr_dpe",
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_p256",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:keymgr_dpe_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecdsa_p384_sideload_functest",
    srcs = ["ecdsa_p384_sideload_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    qemu = qemu_params(
        globals = {
            # Test uses rstmgr, keep running on fatal resets:
            "ot-rstmgr.fatal_reset": 0,
        },
    ),
    verilator = verilator_params(
        timeout = "eternal",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:keymgr_dpe",
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_p384",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:keymgr_dpe_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

autogen_cryptotest_header(
    name = "ecdsa_p256_verify_testvectors_hardcoded_header",
    hjson = "//sw/device/tests/crypto/testvectors:ecdsa_p256_verify_testvectors_hardcoded",
    template = ":ecdsa_p256_verify_testvectors.h.tpl",
    tool = "//sw/device/tests/crypto:ecdsa_p256_verify_set_testvectors",
)

opentitan_test(
    name = "ed25519_functest",
    srcs = ["ed25519_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "eternal",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_curve25519",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "x25519_functest",
    srcs = ["x25519_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "eternal",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_curve25519",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:entropy_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "x25519_sideload_functest",
    srcs = ["x25519_sideload_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "eternal",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:ecc_curve25519",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:entropy_testutils",
        "//sw/device/lib/testing:keymgr_dpe_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "entropy_src_functest",
    srcs = ["entropy_src_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

autogen_cryptotest_header(
    name = "kmac_testvectors_hardcoded_header",
    hjson = "//sw/device/tests/crypto/testvectors:kmac_testvectors_hardcoded",
    template = ":kmac_testvectors.h.tpl",
    tool = "//sw/device/tests/crypto:kmac_set_testvectors",
)

autogen_cryptotest_header(
    name = "kdf_testvectors_random_header",
    hjson = "//sw/device/tests/crypto/testvectors:kdf_testvectors_random",
    template = ":kdf_testvectors.h.tpl",
    tool = "//sw/device/tests/crypto:kdf_set_testvectors",
)

autogen_cryptotest_header(
    name = "hmac_testvectors_random_header",
    hjson = "//sw/device/tests/crypto/testvectors:hmac_testvectors_random",
    template = ":hmac_testvectors.h.tpl",
    tool = "//sw/device/tests/crypto:hmac_set_testvectors",
)

opentitan_test(
    name = "kmac_functest_hardcoded",
    srcs = ["kmac_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        ":kmac_testvectors_hardcoded_header",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crypto/drivers:kmac",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:kmac",
        "//sw/device/lib/crypto/impl:sha3",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "kdf_hmac_ctr_functest",
    srcs = ["kdf_hmac_ctr_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:kdf_ctr",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "kdf_kmac_functest",
    srcs = ["kdf_kmac_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        ":kdf_testvectors_random_header",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crypto/drivers:kmac",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/crypto/impl:kmac",
        "//sw/device/lib/crypto/impl:kmac_kdf",
        "//sw/device/lib/crypto/impl:sha3",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "hmac_functest",
    srcs = ["hmac_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        ":hmac_testvectors_random_header",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:hmac",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "hmac_multistream_functest",
    srcs = ["hmac_multistream_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        ":hmac_testvectors_random_header",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:hmac",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/testing:rand_testutils",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/tests/crypto/lib:crypto_test_lib",
    ],
)

opentitan_test(
    name = "stateful_kats_functest",
    srcs = ["stateful_kats_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    local_defines = select({
        "//sw/device/lib/crypto/configs:hashed": ["FIPS_MODE"],
        "//conditions:default": [],
    }),
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/base:csr",
        "//sw/device/lib/crypto",
        "//sw/device/lib/crypto/impl:state",
        "//sw/device/lib/crypto/include:crypto_hdrs",
        "//sw/device/lib/runtime:ibex",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

# Call the kats test with --config=crypto_fips_all
# Call for example stateful_kats_functest_fips_fpga_cw340_sival_rom_ext, i.e., append fips behind the name and before the exec_env
fips_wrap_opentitan_test(
    name = "stateful_kats_functest",
    exec_env = CRYPTOTEST_FIPS_EXEC_ENVS,
    fips_config = "crypto_fips_dev",
)

opentitan_test(
    name = "kats_functest",
    srcs = ["kats_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    local_defines = select({
        "//sw/device/lib/crypto/configs:hashed": ["FIPS_MODE"],
        "//conditions:default": [],
    }),
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/base:csr",
        "//sw/device/lib/crypto",
        "//sw/device/lib/crypto/include:crypto_hdrs",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ] + select({
        "//sw/device/lib/crypto/configs:type_binary_blob": [
            "//sw/device/lib/crypto/impl:kats",
        ],
        "//conditions:default": [
            "//sw/device/lib/crypto/impl:kats_hdrs",
        ],
    }),
)

fips_wrap_opentitan_test(
    name = "kats_functest",
    exec_env = CRYPTOTEST_FIPS_EXEC_ENVS,
    fips_config = "crypto_fips_dev",
)

opentitan_test(
    name = "kdf_kmac_sideload_functest_hardcoded",
    srcs = ["kdf_kmac_sideload_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    qemu = qemu_params(
        globals = {
            # Test uses rstmgr, keep running on fatal resets:
            "ot-rstmgr.fatal_reset": 0,
        },
    ),
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crypto/drivers:kmac",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/crypto/impl:kmac_kdf",
        "//sw/device/lib/crypto/impl:sha3",
        "//sw/device/lib/dif:keymgr_dpe",
        "//sw/device/lib/dif:kmac",
        "//sw/device/lib/testing:keymgr_dpe_testutils",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "kmac_sideload_functest_hardcoded",
    srcs = ["kmac_sideload_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    qemu = qemu_params(
        globals = {
            # Test uses rstmgr, keep running on fatal resets:
            "ot-rstmgr.fatal_reset": 0,
        },
    ),
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crypto/drivers:kmac",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/crypto/impl:kmac",
        "//sw/device/lib/crypto/impl:sha3",
        "//sw/device/lib/dif:keymgr_dpe",
        "//sw/device/lib/dif:kmac",
        "//sw/device/lib/testing:keymgr_dpe_testutils",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "ecdsa_p256_verify_functest_hardcoded",
    srcs = ["ecdsa_p256_verify_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        ":ecdsa_p256_verify_testvectors_hardcoded_header",
        "//sw/device/lib/crypto/drivers:otbn",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/impl/ecc:p256",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "rsa_2048_encryption_functest",
    srcs = ["rsa_2048_encryption_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "eternal",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:rsa",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:profile",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "rsa_3072_encryption_functest",
    srcs = ["rsa_3072_encryption_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "eternal",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:rsa",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:profile",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "rsa_4096_encryption_functest",
    srcs = ["rsa_4096_encryption_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "eternal",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:rsa",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:profile",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "rsa_2048_key_from_cofactor_functest",
    srcs = ["rsa_2048_key_from_cofactor_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:rsa",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/impl/rsa:rsa_datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:profile",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "rsa_2048_keygen_functest",
    srcs = ["rsa_2048_keygen_functest.c"],
    # This test is slow, mark as manual.
    exec_env = CRYPTOTEST_EXEC_ENVS,
    fpga = fpga_params(
        timeout = "long",
        tags = ["manual"],
    ),
    verilator = verilator_params(
        timeout = "eternal",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:rsa",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/impl/rsa:rsa_datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:profile",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "rsa_2048_signature_functest",
    srcs = ["rsa_2048_signature_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "eternal",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:rsa",
        "//sw/device/lib/crypto/impl:sha1",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/impl:sha3",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:profile",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "rsa_3072_keygen_functest",
    srcs = ["rsa_3072_keygen_functest.c"],
    # This test is slow, mark as manual.
    exec_env = CRYPTOTEST_EXEC_ENVS,
    fpga = fpga_params(
        timeout = "long",
        tags = ["manual"],
    ),
    silicon = silicon_params(
        timeout = "long",
        tags = ["manual"],
    ),
    verilator = verilator_params(
        timeout = "eternal",
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:rsa",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/impl/rsa:rsa_datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:profile",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "rsa_3072_key_from_cofactor_functest",
    srcs = ["rsa_3072_key_from_cofactor_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:rsa",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/impl/rsa:rsa_datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:profile",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "rsa_3072_signature_functest",
    srcs = ["rsa_3072_signature_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "eternal",
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:rsa",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/impl:sha3",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:profile",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "rsa_4096_keygen_functest",
    srcs = ["rsa_4096_keygen_functest.c"],
    # This test is slow, mark as manual.
    exec_env = CRYPTOTEST_EXEC_ENVS,
    fpga = fpga_params(
        timeout = "long",
        tags = ["manual"],
    ),
    silicon = silicon_params(
        timeout = "long",
        tags = ["manual"],
    ),
    verilator = verilator_params(
        timeout = "eternal",
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:rsa",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/impl/rsa:rsa_datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:profile",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "rsa_4096_signature_functest",
    srcs = ["rsa_4096_signature_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "eternal",
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:rsa",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:profile",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "rsa_4096_key_from_cofactor_functest",
    srcs = ["rsa_4096_key_from_cofactor_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
        # This test can take > 60 minutes, so mark it manual as it shouldn't
        # run in CI/nightlies.
        tags = ["manual"],
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:rsa",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/impl/rsa:rsa_datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:profile",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "sha384_functest",
    srcs = ["sha384_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:entropy",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "sha512_functest",
    srcs = ["sha512_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:entropy",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "symmetric_keygen_functest",
    srcs = ["symmetric_keygen_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:keymgr_dpe",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:drbg",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:keymgr_dpe_testutils",
        "//sw/device/lib/testing:randomness_quality",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

py_binary(
    name = "ecdsa_p256_verify_set_testvectors",
    srcs = ["ecdsa_p256_verify_set_testvectors.py"],
    imports = ["."],
    deps = [
        "//util/design/lib:common",
        requirement("hjson"),
        requirement("mako"),
    ],
)

opentitan_test(
    name = "hkdf_functest",
    srcs = ["hkdf_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:hkdf",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "hkdf_otbn_masked_functest",
    srcs = ["hkdf_otbn_masked_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl/sha2:hkdf",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "hmac_drbg_functest",
    srcs = ["hmac_drbg_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:status",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:hmac_drbg",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/crypto/include:datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "hmac_sha1_functest",
    srcs = ["hmac_sha1_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:math",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:cryptolib_build_info",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:keyblob",
        "//sw/device/lib/crypto/impl:sha1",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/crypto/include:datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "hmac_sha256_functest",
    srcs = ["hmac_sha256_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:hmac",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:hmac",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/tests/crypto/lib:crypto_test_lib",
    ],
)

opentitan_test(
    name = "hmac_sha384_functest",
    srcs = ["hmac_sha384_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:hmac",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/tests/crypto/lib:crypto_test_lib",
    ],
)

opentitan_test(
    name = "hmac_sha512_functest",
    srcs = ["hmac_sha512_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:hmac",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/tests/crypto/lib:crypto_test_lib",
    ],
)

py_binary(
    name = "kdf_set_testvectors",
    srcs = ["kdf_set_testvectors.py"],
    imports = ["."],
    deps = [
        "//util/design/lib:common",
        requirement("hjson"),
        requirement("mako"),
    ],
)

py_binary(
    name = "kmac_set_testvectors",
    srcs = ["kmac_set_testvectors.py"],
    imports = ["."],
    deps = [
        "//util/design/lib:common",
        requirement("hjson"),
        requirement("mako"),
    ],
)

py_binary(
    name = "hmac_set_testvectors",
    srcs = ["hmac_set_testvectors.py"],
    imports = ["."],
    deps = [
        "//util/design/lib:common",
        requirement("hjson"),
        requirement("mako"),
    ],
)

opentitan_test(
    name = "sha1_functest",
    srcs = ["sha1_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:sha1",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/crypto/include:datatypes",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "sha256_functest",
    srcs = ["sha256_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/drivers:hmac",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "sha2_otbn_masked_functest",
    srcs = ["sha2_otbn_masked_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    kind = "flash",
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//hw/top:entropy_src_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/crypto/drivers:entropy",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/crypto/impl/sha2:sha256",
        "//sw/device/lib/crypto/impl/sha2:sha384",
        "//sw/device/lib/crypto/impl/sha2:sha512",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "otcrypto_hash_test",
    srcs = ["otcrypto_hash_test.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    local_defines = select({
        "//sw/device/lib/crypto/configs:hashed": ["FIPS_MODE"],
        "//conditions:default": [],
    }),
    deps = [
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:status",
        "//sw/device/lib/crypto",
        "//sw/device/lib/crypto/include:crypto_hdrs",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

# Call the hash test with --config=crypto_fips_all
# Call for example otcrypto_hash_test_fips_fpga_cw340_sival_rom_ext, i.e., append fips behind the name and before the exec_env
fips_wrap_opentitan_test(
    name = "otcrypto_hash_test",
    exec_env = CRYPTOTEST_FIPS_EXEC_ENVS,
)

opentitan_test(
    name = "otcrypto_export_test",
    srcs = ["otcrypto_export_test.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    deps = [
        "//sw/device/lib/crypto:crypto_exported_for_test",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

filegroup(
    name = "template_files",
    srcs = [
        "ecdsa_p256_verify_testvectors.h.tpl",
    ],
)

opentitan_test(
    name = "status_functest",
    srcs = ["status_functest.c"],
    exec_env = CRYPTOTEST_EXEC_ENVS,
    verilator = verilator_params(
        timeout = "long",
    ),
    deps = [
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:status",
        "//sw/device/lib/runtime:ibex",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

test_suite(
    name = "cryptolib_test_suite",
    tests = [
        ":aes_functest",
        ":aes_gcm_functest",
        ":aes_gcm_timing_functest",
        ":aes_kwp_functest",
        ":aes_kwp_kat_functest",
        ":aes_kwp_sideload_functest",
        ":aes_sideload_functest",
        ":cmac_functest",
        ":config_functest",
        ":drbg_functest",
        ":ecc_ed25519_point_on_curve_check_functest",
        ":ecc_p256_arith_share_private_key_functest",
        ":ecc_p256_base_point_mult_functest",
        ":ecc_p256_dice_functest",
        ":ecc_p256_key_import_export_functest",
        ":ecc_p256_point_on_curve_check_functest",
        ":ecc_p384_arith_share_private_key_functest",
        ":ecc_p384_base_point_mult_functest",
        ":ecc_p384_key_import_export_functest",
        ":ecc_p384_point_on_curve_check_functest",
        ":ecdh_p256_functest",
        ":ecdh_p256_sideload_functest",
        ":ecdh_p384_functest",
        ":ecdh_p384_sideload_functest",
        ":ecdsa_p256_functest",
        ":ecdsa_p256_sideload_functest",
        ":ecdsa_p256_verify_functest_hardcoded",
        ":ecdsa_p384_functest",
        ":ecdsa_p384_sideload_functest",
        ":ed25519_functest",
        ":entropy_src_functest",
        ":hkdf_functest",
        ":hmac_drbg_functest",
        ":hmac_functest",
        ":hmac_multistream_functest",
        ":hmac_sha1_functest",
        ":hmac_sha256_functest",
        ":hmac_sha384_functest",
        ":hmac_sha512_functest",
        ":kats_functest",
        ":kdf_hmac_ctr_functest",
        ":kdf_kmac_functest",
        ":kdf_kmac_sideload_functest_hardcoded",
        ":kmac_functest_hardcoded",
        ":kmac_sideload_functest_hardcoded",
        ":otcrypto_export_test",
        ":otcrypto_hash_test",
        ":rsa_2048_encryption_functest",
        ":rsa_2048_key_from_cofactor_functest",
        ":rsa_2048_signature_functest",
        ":rsa_3072_encryption_functest",
        ":rsa_3072_key_from_cofactor_functest",
        ":rsa_3072_signature_functest",
        ":rsa_4096_encryption_functest",
        ":rsa_4096_key_from_cofactor_functest",
        ":rsa_4096_signature_functest",
        ":sha1_functest",
        ":sha256_functest",
        ":sha384_functest",
        ":sha512_functest",
        ":status_functest",
        ":symmetric_keygen_functest",
        ":tdes_functest",
        ":x25519_functest",
        ":x25519_sideload_functest",
    ],
)

test_suite(
    name = "cryptolib_keygen_test_suite",
    tests = [
        ":pct_functest",
        ":rsa_2048_keygen_functest",
        ":rsa_3072_keygen_functest",
        ":rsa_4096_keygen_functest",
    ],
)
