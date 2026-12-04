# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@bazel_skylib//rules:common_settings.bzl", "string_flag")
load("@opentitan_signing_infra//signing:defs.bzl", "signature_test")
load("@rules_pkg//pkg:mappings.bzl", "pkg_filegroup", "pkg_files")
load("//hw/top:defs.bzl", "opentitan_require_ip", "opentitan_require_top", "opentitan_select_top")
load("//rules:const.bzl", "CONST", "hex")
load("//rules:cross_platform.bzl", "dual_cc_device_library_of", "dual_cc_library", "dual_inputs")
load("//rules:files.bzl", "output_groups")
load("//rules:linker.bzl", "ld_library")
load("//rules:manifest.bzl", "manifest")
load("//rules:symbols.bzl", "check_elf_symbols_test")
load("//rules/opentitan:defs.bzl", "OPENTITAN_CPU", "fpga_params", "opentitan_binary", "opentitan_test")
load(
    "//sw/device/silicon_creator/rom_ext:defs.bzl",
    "ROM_EXT_VARIATIONS",
    "ROM_EXT_VERSION",
    "SLOTS",
    "TEST_OWNER_CONFIGS",
)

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

cc_library(
    name = "rom_ext_boot_services",
    srcs = ["rom_ext_boot_services.c"],
    hdrs = ["rom_ext_boot_services.h"],
    deps = [
        ":rom_ext_boot_policy",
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
    # Mocks flash_ctrl directly and predates RRAM support (TODO(#30967)).
    target_compatible_with = opentitan_require_ip("flash_ctrl"),
    deps = [
        ":rom_ext_boot_services",
        dual_cc_device_library_of("//sw/device/silicon_creator/lib/boot_svc:boot_svc_header"),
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

cc_library(
    name = "rom_ext_verify",
    srcs = ["rom_ext_verify.c"],
    hdrs = ["rom_ext_verify.h"],
    deps = [
        ":rom_ext_boot_policy",
        "//sw/device/silicon_creator/lib:boot_data",
        "//sw/device/silicon_creator/lib:dbg_print",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib:manifest",
        "//sw/device/silicon_creator/lib/base:boot_measurements",
        "//sw/device/silicon_creator/lib/ownership:isfb",
        "//sw/device/silicon_creator/lib/ownership:owner_block",
        "//sw/device/silicon_creator/lib/ownership:owner_verify",
        "//sw/device/silicon_creator/lib/sigverify:flash_exec",
        "//sw/device/silicon_creator/lib/sigverify:mldsa87_key",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_verify_no_app",
        "//sw/device/silicon_creator/lib/sigverify:usage_constraints",
    ],
)

ld_library(
    name = "ld_common",
    includes = ["rom_ext_common.ld"],
    deps = [
        "//sw/device:info_sections",
        "//sw/device/lib/coverage:coverage_sections",
        "//sw/device/silicon_creator/lib/base:imm_cdi0_handoff_sections",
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
        "//sw/device/silicon_creator/lib:stack_utilization",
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
            "//hw/top:keymgr_dpe_c_regs",
            "//hw/top:otp_ctrl_c_regs",
            "//hw/top:sram_ctrl_c_regs",
            "//hw/top/dt",
            "//sw/device/lib/arch:device",
            "//sw/device/lib/base:csr",
            "//sw/device/lib/base:hardened_memory",
            "//sw/device/lib/base:macros",
            "//sw/device/lib/base:memory",
            "//sw/device/lib/base:stdasm",
            "//sw/device/lib/coverage:api",
            "//sw/device/lib/coverage:uart_runtime",
            "//sw/device/lib/runtime:hart",
            "//sw/device/silicon_creator/lib:boot_data",
            "//sw/device/silicon_creator/lib:boot_log",
            "//sw/device/silicon_creator/lib:dbg_print",
            "//sw/device/silicon_creator/lib:epmp_state",
            "//sw/device/silicon_creator/lib:manifest",
            "//sw/device/silicon_creator/lib:manifest_def",
            "//sw/device/silicon_creator/lib:nvm_ctrl",
            "//sw/device/silicon_creator/lib:shutdown",
            "//sw/device/silicon_creator/lib:stack_utilization",
            "//sw/device/silicon_creator/lib/base:boot_measurements",
            "//sw/device/silicon_creator/lib/base:chip",
            "//sw/device/silicon_creator/lib/base:imm_cdi0_handoff",
            "//sw/device/silicon_creator/lib/base:sec_mmio",
            "//sw/device/silicon_creator/lib/base:static_critical",
            "//sw/device/silicon_creator/lib/base:static_dice",
            "//sw/device/silicon_creator/lib/boot_svc:boot_svc_msg",
            "//sw/device/silicon_creator/lib/cert:dice_chain_api",
            "//sw/device/silicon_creator/lib/drivers:ast",
            "//sw/device/silicon_creator/lib/drivers:epmp",
            "//sw/device/silicon_creator/lib/drivers:hmac",
            "//sw/device/silicon_creator/lib/drivers:ibex",
            "//sw/device/silicon_creator/lib/drivers:keymgr_dpe",
            "//sw/device/silicon_creator/lib/drivers:lifecycle",
            "//sw/device/silicon_creator/lib/drivers:otbn",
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
            "//sw/device/silicon_creator/rom_ext/imm_section:mldsa_verify_otbn_app_imm_desc",
            "//sw/otbn/crypto:boot",
        ] + variation_deps,
    )
    for variation_name, variation_deps in ROM_EXT_VARIATIONS.items()
]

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

# 64-bit division and duplicated run_mldsa87 OTBN binaries are forbidden in
# mutable ROM_EXT (which resolves run_mldsa87 via IMM_ROM_EXT's descriptor).
[
    check_elf_symbols_test(
        name = "rom_ext_{}_slot_{}_symbol_check".format(variation_name, slot),
        forbidden = [
            "__udivdi3",
            "__divdi3",
            "_otbn_local_app_run_mldsa87__imem_start",
        ],
        target = ":rom_ext_{}_slot_{}".format(variation_name, slot),
    )
    for variation_name, variation_deps in ROM_EXT_VARIATIONS.items()
    for slot in SLOTS
]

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

[
    opentitan_binary(
        name = "rom_ext_dice_x509_slot_{}_sb_mldsa".format(slot),
        testonly = True,
        ecdsa_key = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
        exec_env = ["//hw/top_earlgrey:fpga_cw340"],
        linker_script = ":ld_slot_{}".format(slot),
        manifest = ":manifest",
        mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
        slot = slot,
        transitive_features = ROM_EXT_FEATURES,
        deps = [
            ":rom_ext_dice_x509",
            "//sw/device/lib/crt",
            "//sw/device/silicon_creator/lib:manifest_def",
            "//sw/device/silicon_creator/lib/ownership:test_owner",
            "//sw/device/silicon_creator/lib/ownership/keys/fake",
            "//sw/device/silicon_creator/lib/rescue:rescue_xmodem",
            "//sw/device/silicon_creator/rom_ext/imm_section:main_section_dice_x509_slot_{}".format(slot),
        ],
    )
    for slot in SLOTS
]

[
    check_elf_symbols_test(
        name = "rom_ext_dice_x509_slot_{}_sb_mldsa_symbol_check".format(slot),
        forbidden = [
            "__udivdi3",
            "__divdi3",
            "_otbn_local_app_run_mldsa87__imem_start",
        ],
        target = ":rom_ext_dice_x509_slot_{}_sb_mldsa".format(slot),
    )
    for slot in SLOTS
]

opentitan_test(
    name = "stack_utilization_test",
    srcs = ["//sw/device/silicon_creator/rom_ext/e2e/verified_boot:boot_test"],
    ecdsa_key = {"//sw/device/silicon_creator/lib/ownership/keys/fake:ecdsa_keyset": "app_prod_mldsa_0"},
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
    },
    fpga = fpga_params(
        exit_failure = "((FAIL|FAULT).*\\n)|(BFV:[0-9a-f]{8})",
        exit_success = "STK:[0-9A-Fa-f/]+\\r\\n[\\s\\S]*STK:[0-9A-Fa-f/]+\\r\\n[\\s\\S]*PASS!\\r\\n",
        tags = ["manual"],
        test_cmd = """
            --exec="no-op --info '
            ###########################################################################
            # This is a manual test. Run it with:
            #     --test_output=streamed --copt=-DSTACK_UTILIZATION_CHECK
            ###########################################################################'"
            --exec="bootstrap --clear-uart=true {firmware}"
            --exec="console --non-interactive --exit-success='{exit_success}' --exit-failure='{exit_failure}'"
            no-op
        """,
        testopt_bootstrap = "False",
    ),
    mldsa_key = {"//sw/device/silicon_creator/lib/ownership/keys/fake:mldsa_keyset": "app_prod_0"},
    deps = [
        "//sw/device/lib/base:status",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib:boot_log",
        "//sw/device/silicon_creator/lib/drivers:retention_sram",
    ],
)
