# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@rules_fuzzing//fuzzing:cc_defs.bzl", "cc_fuzz_test")
load("@rules_pkg//pkg:mappings.bzl", "pkg_files")
load("//rules:cross_platform.bzl", "dual_cc_device_library_of", "dual_cc_library", "dual_inputs")
load("//rules:files.bzl", "output_groups")
load("//rules:linker.bzl", "ld_library")
load("//hw/top:defs.bzl", "opentitan_require_ip", "opentitan_require_top", "opentitan_select_top")
load(
    "//rules/opentitan:defs.bzl",
    "OPENTITAN_CPU",
    "fpga_params",
    "opentitan_binary",
    "opentitan_manual_test",
    "opentitan_test",
)
load("//rules/opentitan:legacy.bzl", "legacy_rom_targets")
load("//rules:symbols.bzl", "check_elf_symbols_test")

package(default_visibility = ["//visibility:public"])

filegroup(
    name = "doc_files",
    srcs = glob([
        "**/*.md",
        "**/*.svg",
    ]) + [
        "//sw/device/silicon_creator/rom/data:rom_e2e_testplan.hjson",
        "//sw/device/silicon_creator/rom/data:rom_manual_testplan.hjson",
    ],
)

dual_cc_library(
    name = "boot_policy_ptrs",
    srcs = dual_inputs(
        host = ["mock_boot_policy_ptrs.cc"],
        shared = ["boot_policy_ptrs.c"],
    ),
    hdrs = dual_inputs(
        host = ["mock_boot_policy_ptrs.h"],
        shared = ["boot_policy_ptrs.h"],
    ),
    deps = dual_inputs(
        host = [
            "//sw/device/lib/base:global_mock",
            "//sw/device/silicon_creator/testing:rom_test",
            "@googletest//:gtest",
        ],
        shared = [
            "//sw/device/silicon_creator/lib:manifest",
            "//sw/device/silicon_creator/lib:nvm_ctrl",
            "//hw/top:top_lib",
        ],
    ),
)

cc_library(
    name = "boot_policy",
    srcs = ["boot_policy.c"],
    hdrs = ["boot_policy.h"],
    deps = [
        ":boot_policy_ptrs",
        "//sw/device/lib/base:hardened",
        "//sw/device/silicon_creator/lib:boot_data",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib:manifest",
        "//sw/device/silicon_creator/lib:shutdown",
        "//sw/device/silicon_creator/lib/base:chip",
    ],
)

cc_test(
    name = "boot_policy_unittest",
    srcs = ["boot_policy_unittest.cc"],
    deps = [
        ":boot_policy",
        "//sw/device/silicon_creator/testing:rom_test",
        "@googletest//:gtest_main",
    ],
)

cc_test(
    name = "fips_kat_table_unittest",
    srcs = ["fips_kat_table_unittest.cc"],
    deps = [
        ":fips_kat_data",
        ":fips_kat_table",
        "@googletest//:gtest",
        "@googletest//:gtest_main",
    ],
)

ld_library(
    name = "linker_script",
    script = "rom.ld",
    deps = [
        "//hw/top:top_ld",
        "//sw/device:info_sections",
    ],
)

cc_library(
    name = "rom_isrs",
    srcs = [
        "rom_isrs.c",
    ] + opentitan_select_top(
        {
            "earlgrey": ["//sw/device/silicon_creator/lib:rram_exc_handler"],
        },
        ["//sw/device/silicon_creator/lib:flash_exc_handler"],
    ),
    hdrs = ["rom_isrs.h"],
    defines = [
        "INTERRUPT_HANDLER=rom_interrupt_handler",
    ],
    target_compatible_with = [OPENTITAN_CPU],
    deps = [
        "//hw/top:top_lib",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/base:macros",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib:shutdown",
    ] + opentitan_select_top(
        {
            "earlgrey": ["//hw/top:rram_ctrl_c_regs"],
        },
        ["//hw/top:flash_ctrl_c_regs"],
    ),
)

cc_library(
    name = "fips_kat_table",
    hdrs = ["fips_kat_table.h"],
    visibility = ["//visibility:public"],
    deps = [
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
    ],
)

cc_library(
    name = "fips_kat_data",
    srcs = ["fips_kat_ptrs.c"],
    deps = [
        ":fips_kat_table",
        "//sw/device/lib/base:macros",
    ],
    alwayslink = True,
)

cc_library(
    name = "mask_rom_lib",
    srcs = [
        "rom_start.S",
    ],
    target_compatible_with = [OPENTITAN_CPU],
    deps = [
        ":fips_kat_data",
        ":fips_kat_table",
        ":rom_common",
        ":rom_epmp",
        "//hw/top:aon_timer_c_regs",
        "//hw/top:ast_c_regs",
        "//hw/top:clkmgr_c_regs",
        "//hw/top:csrng_c_regs",
        "//hw/top:edn_c_regs",
        "//hw/top:entropy_src_c_regs",
        "//hw/top:gpio_c_regs",
        "//hw/top:lc_ctrl_c_regs",
        "//hw/top:otp_ctrl_c_regs",
        "//hw/top:pinmux_c_regs",
        "//hw/top:pwrmgr_c_regs",
        "//hw/top:rstmgr_c_regs",
        "//hw/top:rv_core_ibex_c_regs",
        "//hw/top:sensor_ctrl_c_regs",
        "//hw/top:sram_ctrl_c_regs",
        "//hw/top:top_lib",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:multibits",
        "//sw/device/lib/crt",
        "//sw/device/silicon_creator/lib:irq_asm",
        "//sw/device/silicon_creator/lib:stack_utilization",
        "//sw/device/silicon_creator/lib/base:chip",
    ],
    alwayslink = True,
)

cc_library(
    name = "rom_common",
    hdrs = [
        "rom.h",
    ],
    deps = [
        "//sw/device/lib/base:macros",
        "//sw/device/silicon_creator/lib:error",
    ],
)

[
    # Generate targets with `sim_dv` and `sim_verilator` suffixes as expected
    # by dvsim.
    alias(
        name = "earlgrey_rom_{}".format(env),
        actual = ":earlgrey_rom",
    )
    for env in [
        "sim_dv",
        "sim_verilator",
    ]
]

# The rom entry point must be in a library so that clang-tidy and audit_sec_mmio_calls.py can lint it.
cc_library(
    name = "earlgrey_rom_lib",
    srcs = ["earlgrey_rom.c"],
    target_compatible_with = [OPENTITAN_CPU] + opentitan_require_top("earlgrey"),
    deps = [
        ":boot_policy",
        ":boot_policy_ptrs",
        ":bootstrap",
        ":rom_common",
        ":rom_epmp",
        ":rom_state",
        ":sigverify_keys_mldsa",
        ":sigverify_otp_keys",
        "//hw/top:hmac_c_regs",
        "//hw/top:otp_ctrl_c_regs",
        "//hw/top:rstmgr_c_regs",
        "//hw/top:top_lib",
        "//hw/top/dt",
        "//sw/device/lib/arch:device",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/base:stdasm",
        "//sw/device/silicon_creator/lib:boot_data",
        "//sw/device/silicon_creator/lib:boot_log",
        "//sw/device/silicon_creator/lib:build_info",
        "//sw/device/silicon_creator/lib:cfi",
        "//sw/device/silicon_creator/lib:epmp_state",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib:manifest",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib:shutdown",
        "//sw/device/silicon_creator/lib:stack_utilization",
        "//sw/device/silicon_creator/lib/base:boot_measurements",
        "//sw/device/silicon_creator/lib/base:sec_mmio",
        "//sw/device/silicon_creator/lib/base:static_critical",
        "//sw/device/silicon_creator/lib/drivers:alert",
        "//sw/device/silicon_creator/lib/drivers:ast",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/drivers:ibex",
        "//sw/device/silicon_creator/lib/drivers:keymgr_dpe",
        "//sw/device/silicon_creator/lib/drivers:kmac",
        "//sw/device/silicon_creator/lib/drivers:lifecycle",
        "//sw/device/silicon_creator/lib/drivers:otbn",
        "//sw/device/silicon_creator/lib/drivers:otp",
        "//sw/device/silicon_creator/lib/drivers:pinmux",
        "//sw/device/silicon_creator/lib/drivers:pwrmgr",
        "//sw/device/silicon_creator/lib/drivers:retention_sram",
        "//sw/device/silicon_creator/lib/drivers:rnd",
        "//sw/device/silicon_creator/lib/drivers:rstmgr",
        "//sw/device/silicon_creator/lib/drivers:sensor_ctrl",
        "//sw/device/silicon_creator/lib/drivers:uart",
        "//sw/device/silicon_creator/lib/drivers:watchdog",
        "//sw/device/silicon_creator/lib/sigverify:flash_exec",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_mu",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_verify",
        "//sw/device/silicon_creator/lib/sigverify:spx_key",
        "//sw/device/silicon_creator/lib/sigverify:spx_verify",
        "//sw/device/silicon_creator/lib/sigverify:usage_constraints",
        "@rom_hooks",
    ],
    alwayslink = True,
)

opentitan_binary(
    name = "earlgrey_rom",
    collect_code_coverage = 0,
    exec_env = [
        "//hw/top_earlgrey:fpga_cw340",
        "//hw/top_earlgrey:sim_dv_base",
        "//hw/top_earlgrey:sim_verilator_base",
        "//hw/top_earlgrey:sim_qemu_base",
        "//hw/top_earlgrey:silicon_creator",
    ],
    kind = "rom",
    linker_script = ":linker_script",
    transitive_features = [
        "use_lld",
        "lto",
        "minsize",
    ],
    deps = [
        ":mask_rom_lib",
        ":earlgrey_rom_lib",
        # We depend on rom_isrs here rather than in mask_rom_lib so that the
        # `rom_exception_handler` symbol remains unresolved and can be supplied
        # by tests such as `rom_epmp_test`.
        ":rom_isrs",
    ],
)

# 64-bit division is forbidden in the ROM (or needs to use udiv64_slow).
# Earl Grey Gen 2 Mask ROM also forbids ECDSA, legacy OTBN boot.s, and
# pure / SHA-256 prehash SPHINCS+ verification code.
check_elf_symbols_test(
    name = "rom_symbol_check",
    forbidden = [
        "__udivdi3",
        "__divdi3",
    ] + opentitan_select_top(
        {
            "earlgrey": [
                "sigverify_ecdsa_p256_verify",
                "sigverify_ecdsa_p256_start",
                "sigverify_ecdsa_p256_finish",
                "otbn_boot_app_load",
                "otbn_boot_sigverify",
                "_otbn_local_app_boot__imem_start",
                "sigverify_spx_verify",
                "kSpxVerifyPureDomainSep",
                "kSpxVerifyPrehashDomainSep",
            ],
        },
        [],
    ),
    target = "//hw/top:rom",
)

# Create the legacy ROM target names so that existing splicing rules can find
# the rom VMEM files.
legacy_rom_targets(
    suffixes = {
        "fpga_cw340": ["//hw/top_earlgrey:fpga_cw340"],
    },
    target = "//hw/top:rom",
)

[
    filegroup(
        name = "rom_{}_hashfile".format(dev),
        testonly = True,
        srcs = ["//hw/top:rom"],
        output_group = "{}_hashfile".format(dev),
    )
    for dev in [
        "fpga_cw340",
        "silicon_creator",
    ]
]

cc_library(
    name = "rom_epmp",
    srcs = [
        "rom_epmp.c",
        "rom_epmp_init.S",
    ],
    hdrs = ["rom_epmp.h"],
    target_compatible_with = [OPENTITAN_CPU],
    deps = [
        "//hw/top:top_lib",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/base:memory",
        "//sw/device/silicon_creator/lib:epmp_state",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib/drivers:lifecycle",
    ],
)

cc_library(
    name = "rom_state",
    srcs = ["rom_state.c"],
    hdrs = ["rom_state.h"],
    target_compatible_with = [OPENTITAN_CPU],
    deps = [
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:macros",
        "//sw/device/silicon_creator/lib:cfi",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib:shutdown",
    ],
    alwayslink = True,
)

opentitan_test(
    name = "rom_epmp_test",
    srcs = [
        "rom_epmp_test.c",
    ],
    # This test doesn't use the OTTF and can only run in verilator right now.
    #
    # This test is designed to run and complete entirely in the ROM boot stage.
    # Setting `kind = "rom"` makes the `opentitan_test` rule aware
    # of this, and instructs it to load the test image into ROM (rather than
    # loading the default test ROM, or any other ROM that may be specified via
    # Verilator or FPGA params).
    exec_env = {
        "//hw/top_earlgrey:sim_verilator": None,
    },
    kind = "rom",
    linker_script = ":linker_script",
    linkopts = [
        "-Wl,--defsym=rom_test=1",
    ],
    deps = [
        ":mask_rom_lib",
        "//sw/device/lib/arch:device",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:csr",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/crt",
        "//sw/device/lib/dif:pinmux",
        "//sw/device/lib/dif:sram_ctrl",
        "//sw/device/lib/runtime:hart",
        "//sw/device/lib/runtime:ibex",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/runtime:print",
        "//sw/device/lib/testing:pinmux_testutils",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:status",
        "//sw/device/silicon_creator/lib:epmp_state",
        "//sw/device/silicon_creator/lib:epmp_test_unlock",
        "//sw/device/silicon_creator/lib:irq_asm",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib/base:chip",
        "//sw/device/silicon_creator/lib/base:sec_mmio",
        "//sw/device/silicon_creator/lib/base:static_critical",
        "//sw/device/silicon_creator/lib/drivers:uart",
    ],
)

filegroup(
    name = "english_breakfast_test_rom_bootstrap_srcs",
    srcs = [
        "bootstrap.c",
        "bootstrap.h",
        "//sw/device/silicon_creator/lib:bootstrap_srcs",
    ],
)

cc_library(
    name = "bootstrap",
    srcs = ["bootstrap.c"],
    hdrs = ["bootstrap.h"],
    deps = [
        "//hw/top:gpio_c_regs",
        "//hw/top:otp_ctrl_c_regs",
        "//hw/top:top_lib",
        "//hw/top/dt",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:hardened",
        "//sw/device/silicon_creator/lib:bootstrap",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib/base:chip",
        "//sw/device/silicon_creator/lib/drivers:otp",
    ],
)

cc_test(
    name = "bootstrap_unittest",
    srcs = ["bootstrap_unittest.cc"],
    target_compatible_with = opentitan_require_ip("flash_ctrl"),
    deps = [
        ":bootstrap",
        "//hw/top:flash_ctrl_c_regs",
        "//hw/top:gpio_c_regs",
        "//hw/top:otp_ctrl_c_regs",
        "//hw/top:top_lib",
        "//sw/device/silicon_creator/lib:bootstrap_unittest_util",
        "@googletest//:gtest_main",
    ],
)

# To test this target, you must specify `--config=asan-libfuzzer`.
cc_fuzz_test(
    name = "bootstrap_fuzz_test",
    srcs = ["bootstrap_fuzz_test.cc"],
    tags = [
        "fuzzer",
        "manual",
    ],
    target_compatible_with = opentitan_require_ip("flash_ctrl"),
    deps = [
        ":bootstrap",
        "//sw/device/silicon_creator/lib:bootstrap_fuzzer_util",
        "@abseil-cpp//absl/types:span",
    ],
)

dual_cc_library(
    name = "sigverify_otp_keys",
    srcs = dual_inputs(
        device = ["sigverify_otp_keys.c"],
        host = ["mock_sigverify_otp_keys.cc"],
    ),
    hdrs = dual_inputs(
        host = ["mock_sigverify_otp_keys.h"],
        shared = ["sigverify_otp_keys.h"],
    ),
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = dual_inputs(
        device = [
            "//hw/top:otp_ctrl_c_regs",
            "//hw/top/dt",
            "//sw/device/lib/base:hardened",
            "//sw/device/lib/base:hardened_memory",
            "//sw/device/silicon_creator/lib/drivers:otp",
            "//sw/device/silicon_creator/lib/drivers:rnd",
            "//sw/device/silicon_creator/lib/sigverify:mldsa_commitment",
        ],
        host = [
            "//sw/device/lib/base:global_mock",
            "//sw/device/silicon_creator/testing:rom_test",
            "@googletest//:gtest",
        ],
        shared = [
            ":sigverify_key_types",
            "//sw/device/lib/base:macros",
            "//sw/device/silicon_creator/lib:error",
            "//sw/device/silicon_creator/lib/drivers:hmac",
            "//sw/device/silicon_creator/lib/drivers:lifecycle",
        ],
    ),
)

cc_test(
    name = "sigverify_otp_keys_unittest",
    srcs = ["sigverify_otp_keys_unittest.cc"],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        dual_cc_device_library_of(":sigverify_otp_keys"),
        ":sigverify_key_types",
        "//hw/top:otp_ctrl_c_regs",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/drivers:lifecycle",
        "//sw/device/silicon_creator/lib/drivers:otp",
        "//sw/device/silicon_creator/lib/drivers:rnd",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_commitment",
        "//sw/device/silicon_creator/testing:rom_test",
        "@googletest//:gtest_main",
    ],
)

cc_library(
    name = "sigverify_key_types",
    hdrs = ["sigverify_key_types.h"],
    deps = [
        "//sw/device/silicon_creator/lib/sigverify:ecdsa_p256_key",
        "//sw/device/silicon_creator/lib/sigverify:mldsa87_key",
        "//sw/device/silicon_creator/lib/sigverify:rsa_key",
        "//sw/device/silicon_creator/lib/sigverify:spx_key",
    ],
)

cc_library(
    name = "sigverify_keys_mldsa",
    srcs = [
        "sigverify_keys_mldsa.c",
    ],
    hdrs = [
        "sigverify_keys_mldsa.h",
    ],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        ":sigverify_key_types",
        ":sigverify_otp_keys",
        "//hw/top:otp_ctrl_c_regs",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/base:macros",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/drivers:lifecycle",
        "//sw/device/silicon_creator/lib/drivers:otp",
        "//sw/device/silicon_creator/lib/drivers:rnd",
        "//sw/device/silicon_creator/lib/sigverify:mldsa87_key",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_commitment",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_mu",
        "//sw/device/silicon_creator/lib/sigverify:spx_key",
        "//sw/device/silicon_creator/lib/sigverify:spx_verify",
    ],
)

cc_test(
    name = "sigverify_keys_mldsa_unittest",
    srcs = ["sigverify_keys_mldsa_unittest.cc"],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        ":sigverify_key_types",
        ":sigverify_keys_mldsa",
        ":sigverify_otp_keys",
        "//hw/top:kmac_c_regs",
        "//hw/top:otp_ctrl_c_regs",
        "//hw/top/dt",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/drivers:lifecycle",
        "//sw/device/silicon_creator/lib/drivers:otp",
        "//sw/device/silicon_creator/lib/sigverify:mldsa87_key",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_commitment",
        "//sw/device/silicon_creator/lib/sigverify:spx_key",
        "//sw/device/silicon_creator/lib/sigverify:spx_verify",
        "//sw/device/silicon_creator/testing:rom_test",
        "@googletest//:gtest_main",
    ],
)

output_groups(
    name = "pre_package",
    testonly = True,
    srcs = [":earlgrey_rom"],
    groups = [
        "fpga_cw340_binary",
        "fpga_cw340_elf",
        "fpga_cw340_rom",
        "fpga_cw340_mapfile",
        "sim_dv_elf",
        "sim_dv_rom",
        "sim_dv_logs",
        "sim_dv_mapfile",
        "sim_verilator_elf",
        "sim_verilator_rom",
        "sim_verilator_mapfile",
        "silicon_creator_binary",
        "silicon_creator_elf",
        "silicon_creator_rom",
        "silicon_creator_mapfile",
    ],
)

pkg_files(
    name = "package",
    testonly = True,
    srcs = [":pre_package"],
    prefix = "earlgrey/rom",
)

opentitan_manual_test(
    name = "manual_test",
    tags = [
        "manual",
        "no-cache",
    ],
    testplan = "//sw/device/silicon_creator/rom/data:rom_manual_testplan.hjson",
)

output_groups(
    name = "rom_binaries",
    srcs = [":earlgrey_rom"],
    groups = [
        "fpga_cw340_binary",
        "sim_dv_binary",
        "sim_verilator_binary",
        "silicon_creator_binary",
    ],
)

output_groups(
    name = "rom_disassembly",
    srcs = [":earlgrey_rom"],
    groups = [
        "fpga_cw340_disassembly",
        "sim_dv_disassembly",
        "sim_verilator_disassembly",
        "silicon_creator_disassembly",
    ],
)

genrule(
    name = "rom_hashes",
    testonly = True,
    srcs = [
        ":rom_binaries",
    ],
    outs = ["rom_hashes.txt"],
    cmd = """
        echo "SHA256 of rom with real keys" > $@
    for f in $(locations :rom_binaries); do
        if [[ "$$f" == *bin ]]; then
            name=$$(basename $$f)
        echo $$f >> $@
        size=$$(stat -L -c %s $$f)
        full=$$(sha256sum $$f | cut -f1 -d' ')
        without_build_info=$$(head -c -12 $$f | sha256sum | cut -f1 -d' ')
        code=$$(echo $$without_build_info | sed -E s'/(.{8})(.{8})(.{8})(.{8})(.{8})(.{8})(.{8})(.{8})/0x\\8,0x\\7,0x\\6,0x\\5,0x\\4,0x\\3,0x\\2,0x\\1,/g')

        echo "              size: $$size" >> $@
        echo "     complete hash: $$full" >> $@
        echo " without build_info: $$without_build_info" >> $@
        echo "w/o build_info le32: $$code" >> $@
        echo >> $@
        fi
    done
    """,
)

genrule(
    name = "empty_flash",
    testonly = True,
    outs = ["empty_flash.bin"],
    cmd = """
        head --bytes=65536 /dev/zero | tr '\\0' '\\377' > $@
    """,
)

STACK_UTILIZATION_FPGA_PARAMS = {
    fpga: fpga_params(
        binaries = {
            "//sw/device/silicon_creator/rom/e2e:empty_test_slot_a_prod_key_0": "good_a",
            "//sw/device/silicon_creator/rom/e2e:empty_test_slot_b_prod_key_0": "good_b",
            "//sw/device/silicon_creator/rom/e2e:empty_test_slot_a_prod_key_0_corrupted_fpga_{}_rom_with_fake_keys_signed_bin".format(fpga): "bad_a",
            ":empty_flash": "empty",
        },
        stack_usage = "STK:[0-9A-Fa-f/]+\r\n",
        tags = ["manual"],
        test_cmd = """
            --exec="no-op --info '
            ###########################################################################
            # This is a manual test.  Run it with:
            #     --test_output=streamed --copt=-DSTACK_UTILIZATION_CHECK
            ###########################################################################'"

            --exec="no-op --info '### Measuring stack utilization for bootstrap slot A'"
            --exec="bootstrap --clear-uart=true --leave-in-bootstrap {good_a}"
            --exec="console --non-interactive --exit-success='{stack_usage}' --exit-failure='{exit_failure}'"

            --exec="gpio remove ROM_BOOTSTRAP"
            --exec="gpio apply RESET"
            --exec="gpio remove RESET"
            --exec="no-op --info '### Measuring stack utilization for booting slot A'"
            --exec="console --non-interactive --exit-success='PASS.*\r\n' --exit-failure='{exit_failure}'"

            --exec="no-op --info '### Measuring stack utilization for bootstrap slot B'"
            --exec="bootstrap --mirror=false --clear-uart=true --leave-in-bootstrap {good_b}@{rom_ext_slot_b}"
            --exec="console --non-interactive --exit-success='{stack_usage}' --exit-failure='{exit_failure}'"

            --exec="gpio remove ROM_BOOTSTRAP"
            --exec="gpio apply RESET"
            --exec="gpio remove RESET"
            --exec="no-op --info '### Measuring stack utilization for booting slot A'"
            --exec="console --non-interactive --exit-success='PASS.*\r\n' --exit-failure='{exit_failure}'"

            --exec="no-op --info '### Measuring stack utilization for bootstrap slot A (corrupted image)'"
            --exec="bootstrap --clear-uart=true --leave-in-bootstrap {bad_a}"
            --exec="console --non-interactive --exit-success='{stack_usage}' --exit-failure='{exit_failure}'"

            --exec="gpio remove ROM_BOOTSTRAP"
            --exec="gpio apply RESET"
            --exec="gpio remove RESET"
            --exec="no-op --info '### Measuring stack utilization for failed boot of slot A'"
            --exec="console --non-interactive --exit-success='{stack_usage}' --exit-failure='PASS|FAIL'"

            --exec="no-op --info '### Measuring stack utilization for bootstrap slot A (empty image)'"
            --exec="bootstrap --clear-uart=true --leave-in-bootstrap {empty}"
            --exec="console --non-interactive --exit-success='{stack_usage}' --exit-failure='{exit_failure}'"

            --exec="gpio remove ROM_BOOTSTRAP"
            --exec="gpio apply RESET"
            --exec="gpio remove RESET"
            --exec="no-op --info '### Measuring stack utilization for empty flash'"
            --exec="console --non-interactive --exit-success='{stack_usage}' --exit-failure='PASS|FAIL'"
            no-op
        """,
        testopt_bootstrap = "False",
    )
    for fpga in ["cw340"]
}

opentitan_test(
    name = "stack_utilization_test",
    cw340 = STACK_UTILIZATION_FPGA_PARAMS["cw340"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": "cw340",
    },
)
