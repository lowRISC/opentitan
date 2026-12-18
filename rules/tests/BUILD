# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load(
    "@opentitan_signing_infra//signing:defs.bzl",
    "offline_fake_mldsa_sign",
    "offline_fake_spx_sign",
    "offline_signature_attach",
    "signature_test",
)
load("//hw/top:defs.bzl", "opentitan_require_top")
load("//rules:const.bzl", "CONST")
load("//rules:signing.bzl", "offline_presigning_artifacts")
load(
    "//rules/opentitan:defs.bzl",
    "CLEAR_KEY_SET",
    "fpga_cw340",
    "mldsa_key_for_lc_state",
    "opentitan_binary",
    "spx_key_for_lc_state",
)
load("//rules/opentitan:keyutils.bzl", "MLDSA_KEY_STRUCTS", "MLDSA_SPX_KEY_STRUCTS")
load("//rules/tests:const_unittest.bzl", "const_test_suite")
load("//rules/tests:otp_unittest.bzl", "otp_test_suite")

const_test_suite()

otp_test_suite()

opentitan_binary(
    name = "mldsa_signed_test_bin",
    testonly = True,
    srcs = ["//sw/device/examples/hello_world:hello_world.c"],
    copts = ["-Wno-date-time"],
    exec_env = ["//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys"],
    mldsa_key = mldsa_key_for_lc_state(
        MLDSA_KEY_STRUCTS,
        CONST.LCV.PROD,
    ),
    deps = ["//sw/device/examples/hello_world:hello_world_lib"],
)

filegroup(
    name = "signed_mldsa_binaries",
    testonly = True,
    srcs = [":mldsa_signed_test_bin"],
    output_group = "fpga_cw340_rom_with_fake_keys_signed_bin",
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "mldsa_signature_test",
    srcs = [":signed_mldsa_binaries"],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "mldsa_no_ecdsa_signature_test",
    srcs = [":signed_mldsa_binaries"],
    negative_test = True,
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "wrong_mldsa_key_test",
    srcs = [":signed_mldsa_binaries"],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "dev_key_0"},
    negative_test = True,
    target_compatible_with = opentitan_require_top("earlgrey"),
)

# Verify derived exec_env primary-key override and CLEAR_KEY_SET inheritance.
fpga_cw340(
    name = "top_earlgrey_fpga_cw340_ecdsa_base_test_env",
    testonly = True,
    base = "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys",
    ecdsa_key = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
    exec_env = "top_earlgrey_fpga_cw340_ecdsa_base_test_env",
)

fpga_cw340(
    name = "top_earlgrey_fpga_cw340_mldsa_override_test_env",
    testonly = True,
    base = ":top_earlgrey_fpga_cw340_ecdsa_base_test_env",
    exec_env = "top_earlgrey_fpga_cw340_mldsa_override_test_env",
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
)

fpga_cw340(
    name = "top_earlgrey_fpga_cw340_dual_key_test_env",
    testonly = True,
    base = "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys",
    ecdsa_key = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
    exec_env = "top_earlgrey_fpga_cw340_dual_key_test_env",
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
)

opentitan_binary(
    name = "dual_key_baseline_test_bin",
    testonly = True,
    srcs = ["//sw/device/examples/hello_world:hello_world.c"],
    copts = ["-Wno-date-time"],
    exec_env = [":top_earlgrey_fpga_cw340_dual_key_test_env"],
    deps = ["//sw/device/examples/hello_world:hello_world_lib"],
)

filegroup(
    name = "signed_dual_key_baseline_binaries",
    testonly = True,
    srcs = [":dual_key_baseline_test_bin"],
    output_group = "top_earlgrey_fpga_cw340_dual_key_test_env_signed_bin",
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "dual_key_baseline_signature_test",
    srcs = [":signed_dual_key_baseline_binaries"],
    ecdsa_key = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    target_compatible_with = opentitan_require_top("earlgrey"),
)

fpga_cw340(
    name = "top_earlgrey_fpga_cw340_clear_ecdsa_test_env",
    testonly = True,
    base = ":top_earlgrey_fpga_cw340_dual_key_test_env",
    ecdsa_key = CLEAR_KEY_SET,
    exec_env = "top_earlgrey_fpga_cw340_clear_ecdsa_test_env",
)

opentitan_binary(
    name = "mldsa_exec_env_override_test_bin",
    testonly = True,
    srcs = ["//sw/device/examples/hello_world:hello_world.c"],
    copts = ["-Wno-date-time"],
    exec_env = [":top_earlgrey_fpga_cw340_mldsa_override_test_env"],
    deps = ["//sw/device/examples/hello_world:hello_world_lib"],
)

filegroup(
    name = "signed_mldsa_exec_env_override_binaries",
    testonly = True,
    srcs = [":mldsa_exec_env_override_test_bin"],
    output_group = "top_earlgrey_fpga_cw340_mldsa_override_test_env_signed_bin",
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "mldsa_exec_env_override_signature_test",
    srcs = [":signed_mldsa_exec_env_override_binaries"],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "mldsa_exec_env_override_no_ecdsa_test",
    srcs = [":signed_mldsa_exec_env_override_binaries"],
    negative_test = True,
    target_compatible_with = opentitan_require_top("earlgrey"),
)

opentitan_binary(
    name = "mldsa_exec_env_clear_ecdsa_test_bin",
    testonly = True,
    srcs = ["//sw/device/examples/hello_world:hello_world.c"],
    copts = ["-Wno-date-time"],
    exec_env = [":top_earlgrey_fpga_cw340_clear_ecdsa_test_env"],
    deps = ["//sw/device/examples/hello_world:hello_world_lib"],
)

filegroup(
    name = "signed_mldsa_exec_env_clear_ecdsa_binaries",
    testonly = True,
    srcs = [":mldsa_exec_env_clear_ecdsa_test_bin"],
    output_group = "top_earlgrey_fpga_cw340_clear_ecdsa_test_env_signed_bin",
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "mldsa_exec_env_clear_ecdsa_signature_test",
    srcs = [":signed_mldsa_exec_env_clear_ecdsa_binaries"],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "mldsa_exec_env_clear_ecdsa_no_ecdsa_test",
    srcs = [":signed_mldsa_exec_env_clear_ecdsa_binaries"],
    negative_test = True,
    target_compatible_with = opentitan_require_top("earlgrey"),
)

opentitan_binary(
    name = "mldsa_binary_clear_ecdsa_test_bin",
    testonly = True,
    srcs = ["//sw/device/examples/hello_world:hello_world.c"],
    copts = ["-Wno-date-time"],
    ecdsa_key = CLEAR_KEY_SET,
    exec_env = [":top_earlgrey_fpga_cw340_dual_key_test_env"],
    deps = ["//sw/device/examples/hello_world:hello_world_lib"],
)

filegroup(
    name = "signed_mldsa_binary_clear_ecdsa_binaries",
    testonly = True,
    srcs = [":mldsa_binary_clear_ecdsa_test_bin"],
    output_group = "top_earlgrey_fpga_cw340_dual_key_test_env_signed_bin",
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "mldsa_binary_clear_ecdsa_signature_test",
    srcs = [":signed_mldsa_binary_clear_ecdsa_binaries"],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "mldsa_binary_clear_ecdsa_no_ecdsa_test",
    srcs = [":signed_mldsa_binary_clear_ecdsa_binaries"],
    negative_test = True,
    target_compatible_with = opentitan_require_top("earlgrey"),
)

opentitan_binary(
    name = "mldsa_spx_signed_test_bin",
    testonly = True,
    srcs = ["//sw/device/examples/hello_world:hello_world.c"],
    copts = ["-Wno-date-time"],
    exec_env = ["//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys"],
    mldsa_key = mldsa_key_for_lc_state(
        MLDSA_SPX_KEY_STRUCTS,
        CONST.LCV.PROD,
    ),
    spx_key = spx_key_for_lc_state(
        MLDSA_SPX_KEY_STRUCTS,
        CONST.LCV.PROD,
    ),
    deps = ["//sw/device/examples/hello_world:hello_world_lib"],
)

filegroup(
    name = "signed_mldsa_spx_binaries",
    testonly = True,
    srcs = [":mldsa_spx_signed_test_bin"],
    output_group = "fpga_cw340_rom_with_fake_keys_signed_bin",
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "mldsa_spx_signature_test",
    srcs = [":signed_mldsa_spx_binaries"],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_2"},
    spx_domain = "PreHashedSha384",
    spx_key = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_sha384_keyset": "prod_key_0"},
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "mldsa_spx_wrong_domain_test",
    srcs = [":signed_mldsa_spx_binaries"],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_2"},
    negative_test = True,
    spx_domain = "PreHashedSha256",
    spx_key = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_sha384_keyset": "prod_key_0"},
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "mldsa_spx_no_ecdsa_signature_test",
    srcs = [":signed_mldsa_spx_binaries"],
    negative_test = True,
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "wrong_mldsa_spx_key_test",
    srcs = [":signed_mldsa_spx_binaries"],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_2"},
    negative_test = True,
    spx_domain = "PreHashedSha384",
    spx_key = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_sha384_keyset": "dev_key_0"},
    target_compatible_with = opentitan_require_top("earlgrey"),
)

offline_presigning_artifacts(
    name = "offline_mldsa_presigning",
    testonly = True,
    srcs = ["//sw/device/examples/hello_world"],
    manifest = "//sw/device/silicon_creator/rom_ext:manifest",
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "test_key_1"},
    spx_key = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_sha384_keyset": "test_key_0"},
    target_compatible_with = opentitan_require_top("earlgrey"),
)

offline_fake_mldsa_sign(
    name = "offline_mldsa_fake_mldsa",
    testonly = True,
    srcs = [":offline_mldsa_presigning"],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "test_key_1"},
    target_compatible_with = opentitan_require_top("earlgrey"),
)

offline_fake_spx_sign(
    name = "offline_mldsa_fake_spx",
    testonly = True,
    srcs = [":offline_mldsa_presigning"],
    spx_key = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_sha384_keyset": "test_key_0"},
    target_compatible_with = opentitan_require_top("earlgrey"),
)

offline_signature_attach(
    name = "offline_mldsa_signed",
    testonly = True,
    srcs = [":offline_mldsa_presigning"],
    mldsa_signatures = [":offline_mldsa_fake_mldsa"],
    spx_signatures = [":offline_mldsa_fake_spx"],
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "offline_mldsa_signature_test",
    srcs = [":offline_mldsa_signed"],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "test_key_1"},
    spx_domain = "PreHashedSha384",
    spx_key = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_sha384_keyset": "test_key_0"},
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "offline_mldsa_no_ecdsa_signature_test",
    srcs = [":offline_mldsa_signed"],
    negative_test = True,
    target_compatible_with = opentitan_require_top("earlgrey"),
)

filegroup(
    name = "offline_mldsa_presigning_binary",
    testonly = True,
    srcs = [":offline_mldsa_presigning"],
    output_group = "binary",
    target_compatible_with = opentitan_require_top("earlgrey"),
)

signature_test(
    name = "offline_mldsa_presigning_unsigned_test",
    srcs = [":offline_mldsa_presigning_binary"],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "test_key_1"},
    negative_test = True,
    target_compatible_with = opentitan_require_top("earlgrey"),
)

# Test that external signing rules remain working with the latest OpenTitanTool

signature_test(
    name = "corrupt_signature_test",
    srcs = [
        "//sw/device/silicon_creator/rom/e2e:empty_test_slot_a_corrupted_fpga_cw340_rom_with_fake_keys.prod_key_0.signed.bin",
    ],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    negative_test = True,
)

signature_test(
    name = "wrong_rom_ext_mldsa_key_test",
    srcs = ["//sw/device/silicon_creator/rom_ext:signed_spx_binaries"],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "dev_key_0"},
    negative_test = True,
)

signature_test(
    name = "wrong_spx_key_test",
    srcs = ["//sw/device/silicon_creator/rom_ext:signed_spx_binaries"],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    negative_test = True,
    spx_key = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_keyset": "dev_key_0"},
)

signature_test(
    name = "wrong_domain_signature_test",
    srcs = [
        "//sw/device/silicon_creator/rom_ext:signed_spx_binaries",
    ],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    negative_test = True,
    spx_domain = "PrehashedSha256",  # "Pure", "PrehashedSha256"
    spx_key = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_keyset": "prod_key_0"},
)
