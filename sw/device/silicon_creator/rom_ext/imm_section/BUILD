# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@lowrisc_opentitan//rules/opentitan:transform.bzl", "obj_transform")
load("//rules/opentitan:defs.bzl", "OPENTITAN_CPU", "opentitan_binary")
load("//hw/top:defs.bzl", "opentitan_require_top")
load("//rules:linker.bzl", "ld_library")
load(
    "//sw/device/silicon_creator/rom_ext/imm_section:defs.bzl",
    "DEFAULT_EXEC_ENV",
    "IMM_SECTION_MAJOR_VERSION",
    "IMM_SECTION_MINOR_VERSION",
)
load(
    "//sw/device/silicon_creator/rom_ext:defs.bzl",
    "ROM_EXT_VARIATIONS",
    "SLOTS",
)
load(
    "//sw/device/silicon_creator/rom_ext/imm_section:utils.bzl",
    "create_imm_section_targets",
    "imm_section_bundle",
)

package(default_visibility = ["//visibility:public"])

cc_library(
    name = "imm_section_start",
    srcs = ["imm_section_start.S"],
    target_compatible_with = [OPENTITAN_CPU] +
                             opentitan_require_top("earlgrey"),
    deps = [
        "//hw/top:top_lib",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/coverage:api_asm",
    ],
)

cc_library(
    name = "main_lib",
    srcs = ["imm_section.c"],
    hdrs = ["imm_section.h"],
    target_compatible_with = [OPENTITAN_CPU],
    deps = [
        ":imm_section_epmp",
        ":imm_section_start",
        ":imm_section_version_def",
        "//hw/top:keymgr_dpe_c_regs",
        "//hw/top:lc_ctrl_c_regs",
        "//hw/top:otbn_c_regs",
        "//hw/top:otp_ctrl_c_regs",
        "//hw/top:rstmgr_c_regs",
        "//hw/top:rv_core_ibex_c_regs",
        "//hw/top:sram_ctrl_c_regs",
        "//hw/top:uart_c_regs",
        "//hw/top/dt",
        "//sw/device/lib/arch:device",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/base:multibits",
        "//sw/device/lib/base:stdasm",
        "//sw/device/lib/coverage:api",
        "//sw/device/lib/coverage:uart_runtime",
        "//sw/device/silicon_creator/lib:epmp_defs",
        "//sw/device/silicon_creator/lib:epmp_state",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib:manifest",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib/base:boot_measurements",
        "//sw/device/silicon_creator/lib/base:imm_cdi0_handoff",
        "//sw/device/silicon_creator/lib/base:sec_mmio",
        "//sw/device/silicon_creator/lib/base:static_critical",
        "//sw/device/silicon_creator/lib/base:static_dice",
        "//sw/device/silicon_creator/lib/cert:dice_chain_api",
        "//sw/device/silicon_creator/lib/drivers:otbn",
        "//sw/device/silicon_creator/lib/drivers:otp",
        "//sw/device/silicon_creator/lib/drivers:retention_sram",
        "//sw/device/silicon_creator/lib/drivers:rnd",
        "//sw/device/silicon_creator/lib/drivers:watchdog",
        "//sw/device/silicon_creator/lib/ownership:ownership_key",
        "//sw/device/silicon_creator/rom_ext:rom_ext_manifest",
    ],
)

cc_library(
    name = "imm_section_version",
    hdrs = ["imm_section_version.h"],
    deps = [
        "//sw/device/lib/base:macros",
    ],
)

cc_library(
    name = "imm_section_version_def",
    srcs = [
        "imm_section_version_def.c",
        "//rules:autogen_stamp_include",
    ],
    local_defines = [
        "IMM_SECTION_MAJOR_VERSION={}".format(IMM_SECTION_MAJOR_VERSION),
        "IMM_SECTION_MINOR_VERSION={}".format(IMM_SECTION_MINOR_VERSION),
    ],
    target_compatible_with = [OPENTITAN_CPU],
    deps = [
        ":imm_section_version",
    ],
    alwayslink = True,
)

cc_library(
    name = "imm_mldsa87_otbn_desc_def",
    srcs = ["imm_mldsa87_otbn_desc_def.c"],
    target_compatible_with = [OPENTITAN_CPU] +
                             opentitan_require_top("earlgrey"),
    deps = [
        "//sw/device/lib/base:macros",
        "//sw/device/silicon_creator/lib/drivers:otbn",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_verify_otbn_app_api",
        "//sw/otbn/crypto/mldsa87:run_mldsa87",
    ],
    alwayslink = True,
)

cc_library(
    name = "mldsa_verify_otbn_app_imm_desc",
    srcs = ["imm_mldsa87_otbn_desc.c"],
    hdrs = ["imm_mldsa87_otbn_desc.h"],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        ":imm_section_version",
        "//hw/top:otbn_c_regs",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:macros",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib/sigverify:mldsa87_key",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_verify_otbn_app_api",
    ],
)

cc_test(
    name = "imm_mldsa87_otbn_desc_unittest",
    srcs = ["imm_mldsa87_otbn_desc_unittest.cc"],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        ":imm_section_version",
        ":mldsa_verify_otbn_app_imm_desc",
        "//hw/top:otbn_c_regs",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib/sigverify:mldsa87_key",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_verify_otbn_app_api",
        "@googletest//:gtest_main",
    ],
)

cc_library(
    name = "imm_section_epmp",
    srcs = ["imm_section_epmp.c"],
    hdrs = ["imm_section_epmp.h"],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        "//hw/top:top_lib",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/base:macros",
        "//sw/device/silicon_creator/lib:epmp_state",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib:manifest",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib/drivers:epmp",
        "//sw/device/silicon_creator/lib/drivers:lifecycle",
    ],
)

ld_library(
    name = "ld_common",
    includes = ["imm_section_common.ld"],
    deps = [
        "//hw/top:top_ld",
        "//sw/device:info_sections",
        "//sw/device/lib/coverage:coverage_sections",
        "//sw/device/silicon_creator/lib/base:imm_cdi0_handoff_sections",
        "//sw/device/silicon_creator/lib/base:static_critical_sections",
        "//sw/device/silicon_creator/lib/base:static_dice_sections",
    ],
)

[
    ld_library(
        name = "ld_slot_{}".format(slot),
        script = "imm_section_slot_{}.ld".format(slot),
        deps = [
            ":ld_common",
            "//hw/top:top_ld",
        ],
    )
    for slot in SLOTS
]

[
    opentitan_binary(
        name = "main_binaries_{}_slot_{}".format(variation_name, slot),
        exec_env = DEFAULT_EXEC_ENV,
        linker_script = ":ld_slot_{}".format(slot),
        manifest = "//hw/top_earlgrey:none_manifest",
        transitive_features = [
            "minsize",
            "use_lld",
        ],
        deps = [
            ":main_lib",
            "//sw/device/lib/crt",
        ] + ([
            ":imm_mldsa87_otbn_desc_def",
            "//sw/device/silicon_creator/lib/sigverify:mldsa_verify_otbn_app",
        ] if variation_name == "dice_x509" else []) + variation_deps,
    )
    for variation_name, variation_deps in ROM_EXT_VARIATIONS.items()
    for slot in SLOTS
]

[
    create_imm_section_targets(
        name = "main_section_{}_slot_{}".format(variation_name, slot),
        src = ":main_binaries_{}_slot_{}".format(variation_name, slot),
    )
    for variation_name, variation_deps in ROM_EXT_VARIATIONS.items()
    for slot in SLOTS
]

imm_section_bundle(
    name = "release_bundle",
    variants = {
        variation_name: ":main_binaries_{}_slot_virtual".format(variation_name)
        for variation_name, _ in ROM_EXT_VARIATIONS.items()
    },
)
