# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@opentitan_signing_infra//signing:defs.bzl", "signature_test")
load("@rules_pkg//pkg:mappings.bzl", "pkg_filegroup", "pkg_files")
load("//rules:files.bzl", "output_groups")
load("//rules:const.bzl", "CONST", "hex")
load("//hw/top:defs.bzl", "opentitan_require_ip", "opentitan_require_top", "opentitan_select_top")
load("//rules:cross_platform.bzl", "dual_cc_device_library_of", "dual_cc_library", "dual_inputs")
load("//rules:linker.bzl", "ld_library")
load("//rules:manifest.bzl", "manifest")
load("//rules/opentitan:defs.bzl", "OPENTITAN_CPU", "opentitan_binary")
load(
    "//sw/device/silicon_creator/rom_ext:defs.bzl",
    "ROM_EXT_VARIATIONS",
    "ROM_EXT_VERSION",
    "SLOTS",
    "TEST_OWNER_CONFIGS",
)
load("@bazel_skylib//rules:common_settings.bzl", "string_flag")
load("//rules:symbols.bzl", "check_elf_symbols_test")

package(default_visibility = ["//visibility:public"])

filegroup(
    name = "doc_files",
    srcs = glob(["**/*.md"]),
)

filegroup(
    name = "signed_spx_binaries",
    testonly = True,
    srcs = ["//sw/device/silicon_creator/rom_ext:rom_ext_dice_x509_slot_a"],
    output_group = "fpga_cw340_signed_bin",
)

signature_test(
    name = "rom_ext_signature_test",
    srcs = [
        ":signed_spx_binaries",
    ],
    ecdsa_key = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
    spx_domain = "Pure",  # "Pure", "PrehashedSha256"
    spx_key = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_keyset": "prod_key_0"},
)

string_flag(
    name = "secver_write",
    build_setting_default = "false",
    values = [
        "false",
        "true",
    ],
)

config_setting(
    name = "secver_write_true",
    flag_values = {":secver_write": "true"},
)

cc_library(
    name = "rom_ext_manifest",
    srcs = ["rom_ext_manifest.c"],
    hdrs = ["rom_ext_manifest.h"],
    target_compatible_with = [OPENTITAN_CPU],
    deps = [
        "//sw/device/lib/base:macros",
        "//sw/device/silicon_creator/lib:manifest",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
    ],
)

dual_cc_library(
    name = "rom_ext_boot_policy_ptrs",
    srcs = dual_inputs(
        host = ["mock_rom_ext_boot_policy_ptrs.cc"],
    ),
    hdrs = dual_inputs(
        host = ["mock_rom_ext_boot_policy_ptrs.h"],
        shared = ["rom_ext_boot_policy_ptrs.h"],
    ),
    deps = dual_inputs(
        device = opentitan_select_top(
            {
                "earlgrey": ["//sw/device/silicon_creator/lib:nvm_ctrl"],
                "englishbreakfast": ["//sw/device/silicon_creator/lib:nvm_ctrl"],
            },
            [],
        ),
        host = [
            "//sw/device/lib/base:global_mock",
            "//sw/device/silicon_creator/testing:rom_test",
            "@googletest//:gtest",
        ],
        shared = [
            "//sw/device/silicon_creator/lib/base:chip",
            "//sw/device/lib/base:macros",
            "//sw/device/silicon_creator/lib:manifest",
        ],
    ),
)

cc_library(
    name = "rom_ext_boot_policy",
    srcs = ["rom_ext_boot_policy.c"],
    hdrs = ["rom_ext_boot_policy.h"],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        ":rom_ext_boot_policy_ptrs",
        "//hw/top:top_lib",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/base:hardened",
        "//sw/device/silicon_creator/lib:boot_data",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib:manifest",
    ],
)

cc_test(
    name = "rom_ext_boot_policy_unittest",
    srcs = ["rom_ext_boot_policy_unittest.cc"],
    deps = [
        ":rom_ext_boot_policy",
        "//sw/device/silicon_creator/testing:rom_test",
        "@googletest//:gtest_main",
    ],
)

_ROM_EXT_BOOT_SERVICES_COMMON_DEPS = [
    ":rom_ext_boot_policy",
    "//sw/device/lib/base:hardened",
    "//sw/device/silicon_creator/lib:boot_data",
    "//sw/device/silicon_creator/lib:boot_log",
    "//sw/device/silicon_creator/lib:error",
    "//sw/device/silicon_creator/lib:manifest",
    "//sw/device/silicon_creator/lib/boot_svc:boot_svc_msg",
    "//sw/device/silicon_creator/lib/drivers:lifecycle",
    "//sw/device/silicon_creator/lib/ownership:ownership_activate",
    "//sw/device/silicon_creator/lib/ownership:ownership_unlock",
    "//sw/device/silicon_creator/lib/rescue",
    "//sw/device/silicon_creator/lib/sigverify:flash_exec",
]

cc_library(
    name = "rom_ext_boot_services",
    srcs = ["rom_ext_boot_services.c"],
    hdrs = ["rom_ext_boot_services.h"],
    deps = [
        ":rom_ext_verify",
    ] + _ROM_EXT_BOOT_SERVICES_COMMON_DEPS,
)

cc_library(
    name = "rom_ext_boot_services_disabled",
    srcs = ["rom_ext_boot_services.c"],
    hdrs = ["rom_ext_boot_services.h"],
    deps = [
        ":rom_ext_verify_disabled",
    ] + _ROM_EXT_BOOT_SERVICES_COMMON_DEPS,
)

cc_test(
    name = "rom_ext_boot_services_unittest",
    srcs = ["rom_ext_boot_services_unittest.cc"],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        ":rom_ext_boot_services",
        dual_cc_device_library_of("//sw/device/silicon_creator/lib/boot_svc:boot_svc_header"),
        "//sw/device/silicon_creator/lib:delegation",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib/rescue:rescue_null",
        "//sw/device/silicon_creator/testing:rom_test",
        "@googletest//:gtest_main",
    ],
)

cc_library(
    name = "rom_ext_nvm_exc_handler",
    srcs = opentitan_select_top(
        {
            "earlgrey": ["//sw/device/silicon_creator/lib:rram_exc_handler"],
        },
        ["//sw/device/silicon_creator/lib:flash_exc_handler"],
    ),
    defines = [
        "INTERRUPT_HANDLER=rom_ext_interrupt_handler",
    ],
    target_compatible_with = [OPENTITAN_CPU] +
                             opentitan_require_top("earlgrey"),
    deps = [
        "//hw/top:top_lib",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:macros",
    ] + opentitan_select_top(
        {
            "earlgrey": ["//hw/top:rram_ctrl_c_regs"],
        },
        ["//hw/top:flash_ctrl_c_regs"],
    ),
)

cc_library(
    name = "rom_ext_isrs",
    srcs = ["rom_ext_isrs.c"],
    hdrs = ["rom_ext_isrs.h"],
    target_compatible_with = [OPENTITAN_CPU],
    deps = [
        ":rom_ext_nvm_exc_handler",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/base:macros",
        "//sw/device/silicon_creator/lib:dbg_print",
        "//sw/device/silicon_creator/lib:error",
    ],
)

_ROM_EXT_VERIFY_DEPS = [
    ":rom_ext_boot_policy",
    "//sw/device/lib/base:hardened",
    "//sw/device/silicon_creator/lib:boot_data",
    "//sw/device/silicon_creator/lib:dbg_print",
    "//sw/device/silicon_creator/lib:delegation",
    "//sw/device/silicon_creator/lib:error",
    "//sw/device/silicon_creator/lib:keymgr_dpe_binding",
    "//sw/device/silicon_creator/lib:manifest",
    "//sw/device/silicon_creator/lib/base:boot_measurements",
    "//sw/device/silicon_creator/lib/base:chip",
    "//sw/device/silicon_creator/lib/drivers:hmac",
    "//sw/device/silicon_creator/lib/drivers:rnd",
    "//sw/device/silicon_creator/lib/ownership:datatypes",
    "//sw/device/silicon_creator/lib/ownership:isfb",
    "//sw/device/silicon_creator/lib/ownership:owner_block",
    "//sw/device/silicon_creator/lib/ownership:owner_verify",
    "//sw/device/silicon_creator/lib/sigverify:ecdsa_p256_key",
    "//sw/device/silicon_creator/lib/sigverify:flash_exec",
    "//sw/device/silicon_creator/lib/sigverify:spx_key",
    "//sw/device/silicon_creator/lib/sigverify:usage_constraints",
]

cc_library(
    name = "rom_ext_verify",
    srcs = ["rom_ext_verify.c"],
    hdrs = ["rom_ext_verify.h"],
    deps = _ROM_EXT_VERIFY_DEPS,
)

cc_library(
    name = "rom_ext_verify_disabled",
    srcs = ["rom_ext_verify.c"],
    hdrs = ["rom_ext_verify.h"],
    defines = ["OT_ROM_EXT_DELEGATION_ENABLE=0"],
    deps = _ROM_EXT_VERIFY_DEPS,
)

cc_test(
    name = "rom_ext_verify_unittest",
    srcs = ["rom_ext_verify_unittest.cc"],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        ":rom_ext_verify",
        "//hw/top:otp_ctrl_c_regs",
        "//sw/device/silicon_creator/lib:delegation",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/drivers:lifecycle",
        "//sw/device/silicon_creator/lib/drivers:otp",
        "//sw/device/silicon_creator/lib/drivers:rnd",
        "//sw/device/silicon_creator/lib/ownership:datatypes",
        "//sw/device/silicon_creator/lib/ownership:isfb",
        "//sw/device/silicon_creator/lib/ownership:owner_block",
        "//sw/device/silicon_creator/lib/ownership:owner_verify",
        "//sw/device/silicon_creator/lib/sigverify:flash_exec",
        "//sw/device/silicon_creator/testing:rom_test",
        "@googletest//:gtest_main",
    ],
)

cc_test(
    name = "rom_ext_verify_disabled_unittest",
    srcs = ["rom_ext_verify_disabled_unittest.cc"],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        ":rom_ext_verify_disabled",
        "//sw/device/silicon_creator/lib:delegation",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/drivers:lifecycle",
        "//sw/device/silicon_creator/lib/drivers:otp",
        "//sw/device/silicon_creator/lib/drivers:rnd",
        "//sw/device/silicon_creator/lib/ownership:datatypes",
        "//sw/device/silicon_creator/lib/ownership:owner_block",
        "//sw/device/silicon_creator/lib/ownership:owner_verify",
        "//sw/device/silicon_creator/lib/sigverify:flash_exec",
        "//sw/device/silicon_creator/testing:rom_test",
        "@googletest//:gtest_main",
    ],
)

ld_library(
    name = "ld_common",
    includes = ["rom_ext_common.ld"],
    deps = [
        "//sw/device:info_sections",
        "//sw/device/lib/coverage:coverage_sections",
        "//sw/device/silicon_creator/lib/base:static_critical_sections",
        "//sw/device/silicon_creator/lib/base:static_dice_sections",
    ],
)

ld_library(
    name = "ld_slot_a",
    script = "rom_ext_slot_a.ld",
    deps = [
        ":ld_common",
        "//hw/top:top_ld",
    ],
)

ld_library(
    name = "ld_slot_b",
    script = "rom_ext_slot_b.ld",
    deps = [
        ":ld_common",
        "//hw/top:top_ld",
    ],
)

ld_library(
    name = "ld_slot_virtual",
    script = "rom_ext_slot_virtual.ld",
    deps = [
        ":ld_common",
        "//hw/top:top_ld",
    ],
)

cc_library(
    name = "rom_ext_start",
    srcs = ["rom_ext_start.S"],
    target_compatible_with = [OPENTITAN_CPU] + opentitan_require_top("earlgrey"),
    deps = [
        "//hw/top:otp_ctrl_c_regs",
        "//hw/top:top_lib",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/coverage:api_asm",
    ],
)

_ROM_EXT_COMMON_DEPS = [
    ":rom_ext_boot_policy",
    ":rom_ext_boot_policy_ptrs",
    ":rom_ext_isrs",
    ":rom_ext_manifest",
    ":rom_ext_start",
    "//hw/top:rv_dm_c_regs",
    "//hw/top:sram_ctrl_c_regs",
    "//hw/top/dt",
    "//sw/device/lib/arch:device",
    "//sw/device/lib/base:csr",
    "//sw/device/lib/base:macros",
    "//sw/device/lib/base:memory",
    "//sw/device/lib/base:stdasm",
    "//sw/device/lib/coverage:api",
    "//sw/device/lib/coverage:uart_runtime",
    "//sw/device/lib/runtime:hart",
    "//sw/device/silicon_creator/lib:boot_data",
    "//sw/device/silicon_creator/lib:boot_log",
    "//sw/device/silicon_creator/lib:dbg_print",
    "//sw/device/silicon_creator/lib:delegation",
    "//sw/device/silicon_creator/lib:epmp_state",
    "//sw/device/silicon_creator/lib:manifest",
    "//sw/device/silicon_creator/lib:manifest_def",
    "//sw/device/silicon_creator/lib:nvm_ctrl",
    "//sw/device/silicon_creator/lib:shutdown",
    "//sw/device/silicon_creator/lib/base:boot_measurements",
    "//sw/device/silicon_creator/lib/base:chip",
    "//sw/device/silicon_creator/lib/base:sec_mmio",
    "//sw/device/silicon_creator/lib/base:static_critical",
    "//sw/device/silicon_creator/lib/base:static_dice",
    "//sw/device/silicon_creator/lib/boot_svc:boot_svc_msg",
    "//sw/device/silicon_creator/lib/cert:dice_chain",
    "//sw/device/silicon_creator/lib/drivers:ast",
    "//sw/device/silicon_creator/lib/drivers:epmp",
    "//sw/device/silicon_creator/lib/drivers:hmac",
    "//sw/device/silicon_creator/lib/drivers:ibex",
    "//sw/device/silicon_creator/lib/drivers:lifecycle",
    "//sw/device/silicon_creator/lib/drivers:otp",
    "//sw/device/silicon_creator/lib/drivers:pinmux",
    "//sw/device/silicon_creator/lib/drivers:retention_sram",
    "//sw/device/silicon_creator/lib/drivers:rnd",
    "//sw/device/silicon_creator/lib/drivers:rstmgr",
    "//sw/device/silicon_creator/lib/drivers:uart",
    "//sw/device/silicon_creator/lib/drivers:watchdog",
    "//sw/device/silicon_creator/lib/ownership",
    "//sw/device/silicon_creator/lib/ownership:isfb",
    "//sw/device/silicon_creator/lib/ownership:owner_block",
    "//sw/device/silicon_creator/lib/ownership:owner_verify",
    "//sw/device/silicon_creator/lib/ownership:ownership_activate",
    "//sw/device/silicon_creator/lib/ownership:ownership_unlock",
    "//sw/device/silicon_creator/lib/rescue",
    "//sw/device/silicon_creator/lib/sigverify",
    "//sw/device/silicon_creator/rom_ext/imm_section:imm_section_version",
    "//sw/otbn/crypto:boot",
]

# Decision D9: Default SPX-signed 64 KiB ROM_EXT builds compile with
# `OT_ROM_EXT_DELEGATION_ENABLE=0` (`rom_ext_verify_disabled`) so the attached
# 7.9 KiB SPX+ signature fits cleanly under Earl Grey's 64 KiB slot
# (`CHIP_ROM_EXT_SIZE_MAX = 0x10000`). Use `rom_ext_dice_x509_slot_a_delegation`
# for delegation-enabled (`OT_ROM_EXT_DELEGATION_ENABLE=1`) ROM_EXT images.
[
    cc_library(
        name = "rom_ext_{}".format(variation_name),
        srcs = ["rom_ext.c"],
        hdrs = ["rom_ext.h"],
        target_compatible_with = [OPENTITAN_CPU],
        deps = [
            ":rom_ext_boot_services_disabled",
            ":rom_ext_verify_disabled",
        ] + _ROM_EXT_COMMON_DEPS + variation_deps,
    )
    for variation_name, variation_deps in ROM_EXT_VARIATIONS.items()
]

cc_library(
    name = "rom_ext_dice_x509_delegation",
    srcs = ["rom_ext.c"],
    hdrs = ["rom_ext.h"],
    target_compatible_with = [OPENTITAN_CPU],
    deps = [
        ":rom_ext_boot_services",
        ":rom_ext_verify",
    ] + _ROM_EXT_COMMON_DEPS + ROM_EXT_VARIATIONS["dice_x509"],
)

manifest(d = {
    "name": "manifest",
    "identifier": hex(CONST.ROM_EXT),
    "visibility": ["//visibility:public"],
    "version_major": ROM_EXT_VERSION.MAJOR,
    "version_minor": ROM_EXT_VERSION.MINOR,
    "security_version": ROM_EXT_VERSION.SECURITY,
})

ROM_EXT_FEATURES = [
    "minsize",
    "use_lld",
]

[
    opentitan_binary(
        name = "rom_ext_{}_slot_{}".format(variation_name, slot),
        testonly = True,
        # TODO(#22780): Integrate real keys for A1 flows.
        ecdsa_key = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
        # "virtual" slot is only supported for FPGA targets.
        exec_env = ["//hw/top_earlgrey:fpga_cw340"] if slot == "virtual" else [
            "//hw/top_earlgrey:fpga_cw340",
            "//hw/top_earlgrey:sim_dv_base",
            "//hw/top_earlgrey:sim_verilator_base",
            "//hw/top_earlgrey:silicon_creator",
        ],
        linker_script = ":ld_slot_{}".format(slot),
        manifest = ":manifest",
        slot = slot,
        spx_key = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_keyset": "prod_key_0"},
        transitive_features = ROM_EXT_FEATURES,
        deps = [
            ":rom_ext_{}".format(variation_name),
            "//sw/device/lib/crt",
            "//sw/device/silicon_creator/lib:manifest_def",
            "//sw/device/silicon_creator/lib/ownership:test_owner",
            "//sw/device/silicon_creator/lib/ownership/keys/fake",
            "//sw/device/silicon_creator/lib/rescue:rescue_xmodem",
            "//sw/device/silicon_creator/rom_ext/imm_section:main_section_{}_slot_{}".format(variation_name, slot),
        ],
    )
    for variation_name, variation_deps in ROM_EXT_VARIATIONS.items()
    for slot in SLOTS
]

# Decision D9: Delegation-enabled (`OT_ROM_EXT_DELEGATION_ENABLE=1`),
# ECDSA-signed ROM_EXT fitting cleanly under Earl Grey's 64 KiB slot (`0x10000`)
# with headroom for Tier-2 Mask ROM delegation extensions.
opentitan_binary(
    name = "rom_ext_dice_x509_slot_a_delegation",
    testonly = True,
    ecdsa_key = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
    exec_env = ["//hw/top_earlgrey:fpga_cw340"],
    linker_script = ":ld_slot_a",
    manifest = ":manifest",
    slot = "a",
    transitive_features = ROM_EXT_FEATURES,
    visibility = ["//visibility:public"],
    deps = [
        ":rom_ext_dice_x509_delegation",
        "//sw/device/lib/crt",
        "//sw/device/silicon_creator/lib:manifest_def",
        "//sw/device/silicon_creator/lib/ownership:test_owner",
        "//sw/device/silicon_creator/lib/ownership/keys/fake",
        "//sw/device/silicon_creator/lib/rescue:rescue_xmodem",
        "//sw/device/silicon_creator/rom_ext/imm_section:main_section_dice_x509_slot_a",
    ],
)

# 64-bit division is forbidden in the ROM_EXT (or needs to use udiv64_slow)
[
    check_elf_symbols_test(
        name = "rom_ext_{}_slot_{}_symbol_check".format(variation_name, slot),
        forbidden = [
            "__udivdi3",
            "__divdi3",
        ],
        target = ":rom_ext_{}_slot_{}".format(variation_name, slot),
    )
    for variation_name, variation_deps in ROM_EXT_VARIATIONS.items()
    for slot in SLOTS
]

check_elf_symbols_test(
    name = "rom_ext_dice_x509_slot_a_delegation_symbol_check",
    forbidden = [
        "__udivdi3",
        "__divdi3",
    ],
    target = ":rom_ext_dice_x509_slot_a_delegation",
)

[
    opentitan_binary(
        name = "rom_ext_{}".format(name),
        testonly = True,
        ecdsa_key = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
        exec_env = [
            "//hw/top_earlgrey:fpga_cw340",
        ],
        linker_script = ":ld_slot_a",
        manifest = ":manifest",
        transitive_features = ROM_EXT_FEATURES,
        deps = [
            ":rom_ext_dice_x509",
            "//sw/device/lib/crt",
            "//sw/device/silicon_creator/lib:manifest_def",
            "//sw/device/silicon_creator/lib/ownership:test_owner_{}".format(name),
            "//sw/device/silicon_creator/lib/ownership/keys/fake",
            "//sw/device/silicon_creator/rom_ext/imm_section:main_section_dice_x509_slot_a",
        ] + param["rescue_module"],
    )
    for name, param in TEST_OWNER_CONFIGS.items()
]

manifest(d = {
    "name": "manifest_bad_address_translation",
    "address_translation": "0",
    "identifier": hex(CONST.ROM_EXT),
})

opentitan_binary(
    name = "rom_ext_dice_x509_slot_a_bad_address_translation",
    testonly = True,
    ecdsa_key = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "test_key_0"},
    exec_env = [
        "//hw/top_earlgrey:fpga_cw340",
        "//hw/top_earlgrey:sim_dv_base",
        "//hw/top_earlgrey:sim_verilator_base",
    ],
    linker_script = ":ld_slot_a",
    manifest = ":manifest_bad_address_translation",
    transitive_features = ROM_EXT_FEATURES,
    deps = [
        ":rom_ext_dice_x509",
        "//sw/device/lib/crt",
        "//sw/device/silicon_creator/lib:manifest_def",
        "//sw/device/silicon_creator/lib/ownership:test_owner",
        "//sw/device/silicon_creator/lib/ownership/keys/fake",
        "//sw/device/silicon_creator/lib/rescue:rescue_xmodem",
    ],
)

output_groups(
    name = "fpga_dev_binaries",
    testonly = True,
    srcs = [":rom_ext_dice_x509_slot_virtual"],
    groups = [
        "fpga_cw340_signed_bin",
    ],
)

pkg_files(
    name = "fpga_dev_files",
    testonly = True,
    srcs = [
        ":fpga_dev_binaries",
    ],
    tags = ["manual"],
)

pkg_filegroup(
    name = "fpga_dev_pkg",
    testonly = True,
    srcs = [
        ":fpga_dev_files",
    ],
    prefix = "rom_ext",
    tags = ["manual"],
)
