# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@bazel_skylib//rules:common_settings.bzl", "string_flag")
load("@rules_pkg//pkg:mappings.bzl", "pkg_filegroup", "pkg_files")
load("//rules:const.bzl", "CONST", "hex")
load("//rules:cross_platform.bzl", "dual_cc_device_library_of", "dual_cc_library", "dual_inputs")
load("//rules:files.bzl", "output_groups")
load("//rules:linker.bzl", "ld_library")
load("//rules:manifest.bzl", "manifest")
load("//rules/coverage:asm.bzl", "asm_library_with_coverage")
load("//rules:signing.bzl", "signature_test")
load("//rules/opentitan:defs.bzl", "OPENTITAN_CPU", "opentitan_binary")
load(
    "//sw/device/silicon_creator/rom_ext:defs.bzl",
    "ROM_EXT_VARIATIONS",
    "ROM_EXT_VERSION",
    "SLOTS",
    "TEST_OWNER_CONFIGS",
)
load("@bazel_skylib//rules:common_settings.bzl", "string_flag")
load("//rules:signing.bzl", "signature_test")
load("//util/design:hardened.bzl", "hardened_comparison_test")

package(default_visibility = ["//visibility:public"])

ROM_EXT_LABELS = []

filegroup(
    name = "signed_spx_binaries",
    testonly = True,
    srcs = ["//sw/device/silicon_creator/rom_ext:rom_ext_dice_x509_slot_a"],
    output_group = "fpga_cw310_signed_bin",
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
    deps = [
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:macros",
        "//sw/device/silicon_creator/lib:manifest",
    ],
)

dual_cc_library(
    name = "rom_ext_boot_policy_ptrs",
    srcs = dual_inputs(
        host = ["mock_rom_ext_boot_policy_ptrs.cc"],
        shared = ["rom_ext_boot_policy_ptrs.c"],
    ),
    hdrs = dual_inputs(
        host = ["mock_rom_ext_boot_policy_ptrs.h"],
        shared = ["rom_ext_boot_policy_ptrs.h"],
    ),
    deps = dual_inputs(
        host = [
            "//sw/device/lib/base:global_mock",
            "//sw/device/silicon_creator/testing:rom_test",
            "@googletest//:gtest",
        ],
        shared = [
            ":rom_ext_boot_policy",
            "//hw/top_earlgrey/sw/autogen:top_earlgrey",
            "//sw/device/lib/base:macros",
            "//sw/device/silicon_creator/lib:boot_data",
            "//sw/device/silicon_creator/lib:manifest",
            "//sw/device/silicon_creator/lib/base:chip",
        ],
    ),
)

cc_library(
    name = "rom_ext_boot_policy",
    srcs = ["rom_ext_boot_policy.c"],
    hdrs = ["rom_ext_boot_policy.h"],
    deps = [
        ":rom_ext_manifest",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:csr",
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
        ":rom_ext_boot_policy_ptrs",
        "//sw/device/silicon_creator/testing:rom_test",
        "@googletest//:gtest_main",
    ],
)

cc_library(
    name = "rom_ext_boot_services",
    srcs = ["rom_ext_boot_services.c"],
    hdrs = ["rom_ext_boot_services.h"],
    deps = [
        ":rom_ext_boot_policy",
        ":rom_ext_boot_policy_ptrs",
        ":rom_ext_verify",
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
    ],
)

cc_test(
    name = "rom_ext_boot_services_unittest",
    srcs = ["rom_ext_boot_services_unittest.cc"],
    deps = [
        ":rom_ext_boot_services",
        dual_cc_device_library_of("//sw/device/silicon_creator/lib/boot_svc:boot_svc_header"),
        "//sw/device/silicon_creator/lib/ownership:isfb",
        "//sw/device/silicon_creator/lib/rescue:rescue_null",
        "//sw/device/silicon_creator/testing:rom_test",
        "@googletest//:gtest_main",
    ],
)

asm_library_with_coverage(
    name = "rom_ext_flash_exc_handler",
    srcs = ["//sw/device/silicon_creator/lib:flash_exc_handler"],
    defines = [
        "INTERRUPT_HANDLER=rom_ext_interrupt_handler",
    ],
    target_compatible_with = [OPENTITAN_CPU],
    deps = [
        "//hw/top_earlgrey/ip_autogen/flash_ctrl:flash_ctrl_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/coverage:api_asm",
    ],
)

cc_library(
    name = "rom_ext_isrs",
    srcs = ["rom_ext_isrs.c"],
    hdrs = ["rom_ext_isrs.h"],
    target_compatible_with = [OPENTITAN_CPU],
    deps = [
        ":rom_ext_flash_exc_handler",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/base:macros",
        "//sw/device/silicon_creator/lib:dbg_print",
        "//sw/device/silicon_creator/lib:error",
    ],
)

cc_library(
    name = "rom_ext_verify",
    srcs = ["rom_ext_verify.c"],
    hdrs = ["rom_ext_verify.h"],
    deps = [
        ":rom_ext_boot_policy",
        "//sw/device/lib/base:hardened",
        "//sw/device/silicon_creator/lib:boot_data",
        "//sw/device/silicon_creator/lib:dbg_print",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib:manifest",
        "//sw/device/silicon_creator/lib/base:boot_measurements",
        "//sw/device/silicon_creator/lib/ownership:isfb_headers",
        "//sw/device/silicon_creator/lib/ownership:owner_block",
        "//sw/device/silicon_creator/lib/ownership:owner_verify",
        "//sw/device/silicon_creator/lib/sigverify:usage_constraints",
    ],
)

ld_library(
    name = "ld_imm_coverage",
    includes = ["imm_coverage.ld"],
)

ld_library(
    name = "ld_common",
    includes = ["rom_ext_common.ld"],
    deps = [
        ":ld_imm_coverage",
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
        "//hw/top_earlgrey/sw/autogen:top_earlgrey_memory",
    ],
)

ld_library(
    name = "ld_slot_b",
    script = "rom_ext_slot_b.ld",
    deps = [
        ":ld_common",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey_memory",
    ],
)

ld_library(
    name = "ld_slot_virtual",
    script = "rom_ext_slot_virtual.ld",
    deps = [
        ":ld_common",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey_memory",
    ],
)

asm_library_with_coverage(
    name = "rom_ext_start",
    srcs = ["rom_ext_start.S"],
    target_compatible_with = [OPENTITAN_CPU],
    deps = [
        "//hw/ip/otp_ctrl/data:otp_ctrl_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/coverage:api_asm",
    ],
)

[
    cc_library(
        name = "rom_ext_{}".format(variation_name),
        srcs = ["rom_ext.c"],
        hdrs = ["rom_ext.h"],
        target_compatible_with = [OPENTITAN_CPU],
        deps = [
            ":rom_ext_boot_policy",
            ":rom_ext_boot_policy_ptrs",
            ":rom_ext_boot_services",
            ":rom_ext_isrs",
            ":rom_ext_manifest",
            ":rom_ext_start",
            "//hw/ip/otp_ctrl/data:otp_ctrl_c_regs",
            "//hw/ip/sram_ctrl/data:sram_ctrl_c_regs",
            "//hw/top_earlgrey/ip_autogen/flash_ctrl:flash_ctrl_c_regs",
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
            "//sw/device/silicon_creator/lib:manifest",
            "//sw/device/silicon_creator/lib:manifest_def",
            "//sw/device/silicon_creator/lib:otbn_boot_services",
            "//sw/device/silicon_creator/lib:shutdown",
            "//sw/device/silicon_creator/lib/base:chip",
            "//sw/device/silicon_creator/lib/base:sec_mmio",
            "//sw/device/silicon_creator/lib/base:static_critical",
            "//sw/device/silicon_creator/lib/base:util",
            "//sw/device/silicon_creator/lib/boot_svc:boot_svc_msg",
            "//sw/device/silicon_creator/lib/cert:dice_api",
            "//sw/device/silicon_creator/lib/drivers:ast",
            "//sw/device/silicon_creator/lib/drivers:epmp",
            "//sw/device/silicon_creator/lib/drivers:flash_ctrl",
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
            "//sw/device/silicon_creator/lib/ownership:isfb_headers",
            "//sw/device/silicon_creator/lib/ownership:owner_block",
            "//sw/device/silicon_creator/lib/ownership:owner_verify",
            "//sw/device/silicon_creator/lib/ownership:ownership_activate",
            "//sw/device/silicon_creator/lib/ownership:ownership_unlock",
            "//sw/device/silicon_creator/lib/rescue",
            "//sw/device/silicon_creator/lib/sigverify",
            "//sw/device/silicon_creator/rom_ext/imm_section:imm_section_version",
            "//sw/otbn/crypto:boot",
        ] + variation.deps,
    )
    for variation_name, variation in ROM_EXT_VARIATIONS.items()
]

manifest(d = {
    "name": "manifest",
    "identifier": hex(CONST.ROM_EXT),
    "visibility": ["//visibility:public"],
    "version_major": ROM_EXT_VERSION.MAJOR,
    "version_minor": ROM_EXT_VERSION.MINOR,
    "security_version": ROM_EXT_VERSION.SECURITY,
})

manifest(d = {
    "name": "manifest_mldsa87",
    "identifier": hex(CONST.ROM_EXT),
    "visibility": ["//visibility:public"],
    "version_major": ROM_EXT_VERSION.MAJOR,
    "version_minor": ROM_EXT_VERSION.MINOR,
    "security_version": ROM_EXT_VERSION.SECURITY,
    "dice_alg": hex(CONST.DICE.ALG_P256_MLDSA87),
})

[
    opentitan_binary(
        name = "rom_ext_{}_slot_{}".format(variation_name, slot),
        testonly = True,
        # TODO(#22780): Integrate real keys for A1 flows.
        ecdsa_key = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
        exec_env = [
            "//hw/top_earlgrey:fpga_cw310",
            "//hw/top_earlgrey:fpga_cw340",
            "//hw/top_earlgrey:sim_dv_base",
            "//hw/top_earlgrey:sim_qemu_base",
            "//hw/top_earlgrey:sim_verilator_base",
            "//hw/top_earlgrey:silicon_creator",
        ],
        extra_bazel_features = [
            "conditional_uninitialized",
            "minsize",
            "use_lld",
        ],
        linker_script = ":ld_slot_{}".format(slot),
        manifest = ":manifest",
        slot_spec = variation.slot_spec,
        spx_key = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_keyset": "prod_key_0"},
        deps = [
            ":rom_ext_{}".format(variation_name),
            "//sw/device/lib/crt",
            "//sw/device/silicon_creator/lib:manifest_def",
            "//sw/device/silicon_creator/lib/ownership:isfb_null",
            "//sw/device/silicon_creator/lib/ownership:test_owner",
            "//sw/device/silicon_creator/lib/ownership/keys/fake",
            "//sw/device/silicon_creator/lib/rescue:rescue_xmodem",
            "//sw/device/silicon_creator/rom_ext/imm_section:main_section_{}_slot_{}".format(variation_name, slot),
        ],
    )
    for variation_name, variation in ROM_EXT_VARIATIONS.items()
    for slot in SLOTS
]

ROM_EXT_LABELS.extend([
    "rom_ext_{}_slot_{}".format(variation_name, slot)
    for variation_name, variation in ROM_EXT_VARIATIONS.items()
    for slot in SLOTS
])

[
    opentitan_binary(
        name = "rom_ext_{}".format(name),
        testonly = True,
        ecdsa_key = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
        exec_env = [
            "//hw/top_earlgrey:fpga_cw340",
            "//hw/top_earlgrey:fpga_cw310",
            "//hw/top_earlgrey:sim_qemu_base",
        ],
        extra_bazel_features = [
            "conditional_uninitialized",
            "minsize",
            "use_lld",
        ],
        linker_script = ":ld_slot_virtual",
        manifest = param.get("manifest", ":manifest"),
        slot_spec = ROM_EXT_VARIATIONS[param.get("dice_variation", "dice_x509")].slot_spec,
        deps = [
            ":rom_ext_{}".format(param.get("dice_variation", "dice_x509")),
            "//sw/device/lib/crt",
            "//sw/device/silicon_creator/lib:manifest_def",
            "//sw/device/silicon_creator/lib/ownership:test_owner_{}".format(name),
            "//sw/device/silicon_creator/lib/ownership/keys/fake",
            "//sw/device/silicon_creator/rom_ext/imm_section:main_section_{}_slot_virtual".format(
                param.get("dice_variation", "dice_x509"),
            ),
        ] + param.get(
            "isfb_module",
            ["//sw/device/silicon_creator/lib/ownership:isfb_null"],
        ) + param["rescue_module"],
    )
    for name, param in TEST_OWNER_CONFIGS.items()
]

ROM_EXT_LABELS.extend([
    "rom_ext_{}".format(name)
    for name, param in TEST_OWNER_CONFIGS.items()
])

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
        "//hw/top_earlgrey:fpga_cw310",
        "//hw/top_earlgrey:fpga_cw340",
        "//hw/top_earlgrey:sim_dv_base",
        "//hw/top_earlgrey:sim_qemu_base",
        "//hw/top_earlgrey:sim_verilator_base",
    ],
    extra_bazel_features = [
        "conditional_uninitialized",
        "minsize",
        "use_lld",
    ],
    linker_script = ":ld_slot_a",
    manifest = ":manifest_bad_address_translation",
    deps = [
        ":rom_ext_dice_x509",
        "//sw/device/lib/crt",
        "//sw/device/silicon_creator/lib:manifest_def",
        "//sw/device/silicon_creator/lib/ownership:isfb_null",
        "//sw/device/silicon_creator/lib/ownership:test_owner",
        "//sw/device/silicon_creator/lib/ownership/keys/fake",
        "//sw/device/silicon_creator/lib/rescue:rescue_xmodem",
        "//sw/device/silicon_creator/rom_ext/imm_section:main_section_dice_x509_slot_a",
    ],
)

hardened_comparison_test(
    name = "rom_ext_dice_x509_slot_a_bad_address_translation_hardened_comparison_test",
    srcs = [":rom_ext_dice_x509_slot_a_bad_address_translation"],
)

output_groups(
    name = "fpga_dev_binaries",
    testonly = True,
    srcs = [
        ":rom_ext_dice_x509_slot_virtual",
        ":rom_ext_usbdfu_anyversion",
    ],
    groups = [
        "fpga_cw310_signed_bin",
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

[
    hardened_comparison_test(
        name = label + "_hardened_comparison_test",
        srcs = [":" + label],
    )
    for label in ROM_EXT_LABELS
]

manifest(d = {
    "name": "manifest_on_demand",
    "identifier": hex(CONST.ROM_EXT),
    "visibility": ["//visibility:public"],
    "version_major": ROM_EXT_VERSION.MAJOR,
    "version_minor": ROM_EXT_VERSION.MINOR,
    "security_version": ROM_EXT_VERSION.SECURITY,
    "on_demand_dice": "0x739",
})

manifest(d = {
    "name": "manifest_on_demand_mldsa87",
    "identifier": hex(CONST.ROM_EXT),
    "visibility": ["//visibility:public"],
    "version_major": ROM_EXT_VERSION.MAJOR,
    "version_minor": ROM_EXT_VERSION.MINOR,
    "security_version": ROM_EXT_VERSION.SECURITY,
    "dice_alg": hex(CONST.DICE.ALG_P256_MLDSA87),
    "on_demand_dice": "0x739",
})

manifest(d = {
    "name": "manifest_mldsa_on_flash",
    "identifier": hex(CONST.ROM_EXT),
    "visibility": ["//visibility:public"],
    "version_major": ROM_EXT_VERSION.MAJOR,
    "version_minor": ROM_EXT_VERSION.MINOR,
    "security_version": ROM_EXT_VERSION.SECURITY,
    "dice_cert_storage_mode": hex(CONST.DICE.MLDSA_ON_FLASH),
})
