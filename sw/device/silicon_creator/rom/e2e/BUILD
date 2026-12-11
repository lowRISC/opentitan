# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@bazel_skylib//lib:dicts.bzl", "dicts")
load("//hw/top:defs.bzl", "opentitan_select_top")
load("//rules:const.bzl", "CONST", "hex_digits")
load("//rules/opentitan:legacy.bzl", "scramble_flash_vmem", "scramble_rram_vmem", "vmem_file")
load("//rules/opentitan:keyutils.bzl", "ECDSA_ONLY_KEY_STRUCTS", "MLDSA_KEY_STRUCTS")
load(
    "//rules:otp.bzl",
    "OTP_SIGVERIFY_FAKE_KEYS",
    "otp_image",
    "otp_json",
    "otp_partition",
)
load("//rules:rom_e2e.bzl", "maybe_skip_in_ci")
load(
    "//sw/device/silicon_creator/rom/e2e:defs.bzl",
    "MSG_PASS",
    "MSG_TEMPLATE_BFV",
    "SIGVERIFY_LC_KEYS",
    "SLOTS",
)
load(
    "//rules/opentitan:defs.bzl",
    "EARLGREY_SILICON_OWNER_ROM_EXT_ENVS",
    "dv_params",
    "ecdsa_key_by_name",
    "fpga_params",
    "mldsa_key_by_name",
    "opentitan_binary",
    "opentitan_test",
    "verilator_params",
)

package(default_visibility = ["//visibility:public"])

filegroup(
    name = "empty_test",
    srcs = ["empty_test.c"],
)

# Default OTP in TEST_UNLOCKED state
otp_json(
    name = "otp_json_default",
    partitions = [
        otp_partition(
            name = "CREATOR_SW_CFG",
            items = {
                "CREATOR_SW_CFG_ROM_EXEC_EN": "0xffffffff",
            },
        ),
        otp_partition(
            name = "LIFE_CYCLE",
            count = 1,
            state = "TEST_UNLOCKED0",
        ),
    ],
)

otp_image(
    name = "otp_img_default",
    src = ":otp_json_default",
    overlays = OTP_SIGVERIFY_FAKE_KEYS,
    visibility = ["//visibility:private"],
)

opentitan_test(
    name = "rom_e2e_default_otp_bootup",
    srcs = [":empty_test"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        otp = ":otp_img_default",
        tags = maybe_skip_in_ci(CONST.LCV.RMA),
    ),
    deps = [
        "//hw/top/dt",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib/drivers:otp",
        "//sw/device/silicon_creator/lib/sigverify:spx_verify",
    ],
)

[
    opentitan_binary(
        name = "empty_test_slot_{}_unsigned".format(slot),
        testonly = True,
        srcs = [":empty_test"],
        exec_env = [
            "//hw/top_earlgrey:fpga_cw340",
            "//hw/top_earlgrey:sim_dv",
            "//hw/top_earlgrey:sim_verilator",
            "//hw/top_darjeeling:sim_dv",
        ],
        linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_creator_slot_{}".format(slot),
        slot = slot,
        deps = [
            "//hw/top:otp_ctrl_c_regs",
            "//hw/top/dt",
            "//sw/device/lib/testing/test_framework:ottf_main",
            "//sw/device/silicon_creator/lib/drivers:lifecycle",
            "//sw/device/silicon_creator/lib/drivers:otp",
            "//sw/device/silicon_creator/lib/sigverify:spx_verify",
        ],
    )
    for slot in SLOTS
]

# The following filegroup is required to allow dvsim to build the
# empty_test_slot_* targets as the `sim_dv` execution environment is expected
# as a suffix in the target label. For example:
#  `//sw/device/silicon_creator/rom/e2e:empty_test_slot_a_unsigned_sim_dv`
[
    filegroup(
        name = "empty_test_slot_{}_unsigned_sim_dv".format(slot),
        testonly = True,
        srcs = [":empty_test_slot_{}_unsigned".format(slot)],
    )
    for slot in SLOTS
]

[
    # TODO(#19923): This target has been temporarily added until the original
    # target and its dependencies are migrated to the new build and test rules.
    opentitan_binary(
        name = "new_empty_test_slot_{}".format(slot),
        testonly = True,
        srcs = ["//sw/device/silicon_creator/rom/e2e:empty_test"],
        exec_env = [
            "//hw/top_earlgrey:fpga_cw340",
            "//hw/top_earlgrey:sim_dv",
            "//hw/top_earlgrey:sim_verilator",
            "//hw/top_darjeeling:sim_dv",
        ],
        linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_creator_slot_{}".format(slot),
        slot = slot,
        deps = [
            "//hw/top:otp_ctrl_c_regs",
            "//hw/top/dt",
            "//sw/device/lib/testing/test_framework:ottf_main",
            "//sw/device/silicon_creator/lib/drivers:lifecycle",
            "//sw/device/silicon_creator/lib/drivers:otp",
            "//sw/device/silicon_creator/lib/sigverify:spx_verify",
        ],
    )
    for slot in SLOTS
]

[
    opentitan_binary(
        name = "empty_test_slot_{}_{}".format(slot, key),
        testonly = True,
        srcs = [":empty_test"],
        ecdsa_key = opentitan_select_top(
            {"earlgrey": {}},
            ecdsa_key_by_name(ECDSA_ONLY_KEY_STRUCTS, key),
        ),
        exec_env = {
            "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
            "//hw/top_earlgrey:sim_dv": None,
            "//hw/top_earlgrey:sim_verilator": None,
            "//hw/top_darjeeling:sim_dv": None,
        },
        linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_creator_slot_{}".format(slot),
        # We need to specify the manifest because the simulation environments do not
        # specify one by default.
        manifest = "//sw/device/silicon_creator/rom_ext:manifest",
        mldsa_key = opentitan_select_top(
            {"earlgrey": mldsa_key_by_name(MLDSA_KEY_STRUCTS, key)},
            {},
        ),
        slot = slot,
        deps = [
            "//hw/top:otp_ctrl_c_regs",
            "//hw/top/dt",
            "//sw/device/lib/testing/test_framework:ottf_main",
            "//sw/device/silicon_creator/lib/drivers:lifecycle",
            "//sw/device/silicon_creator/lib/drivers:otp",
            "//sw/device/silicon_creator/lib/sigverify:spx_verify",
        ],
    )
    for slot in SLOTS
    for key in SIGVERIFY_LC_KEYS
]

# The following filegroup is required to allow dvsim to build the
# empty_test_slot_* targets as the `sim_dv` execution environment is expected
# as a suffix in the target label. For example:
#  `//sw/device/silicon_creator/rom/e2e:empty_test_slot_a_prod_key_0_sim_dv`
[
    filegroup(
        name = "empty_test_slot_{}_{}_sim_dv".format(slot, key),
        testonly = True,
        srcs = [":empty_test_slot_{}_{}".format(slot, key)],
    )
    for slot in SLOTS
    for key in SIGVERIFY_LC_KEYS
]

# Extract the various signed binaries for corruption
[
    filegroup(
        name = "empty_test_slot_{}_{}_{}_signed_bin".format(slot, key, group),
        testonly = True,
        srcs = [":empty_test_slot_{}_{}".format(slot, key)],
        output_group = "{}_signed_bin".format(group),
    )
    for slot in SLOTS
    for key in SIGVERIFY_LC_KEYS
    for group in [
        "fpga_cw340_rom_with_fake_keys",
        "sim_dv",
    ]
]

# Corrupt binaries
# Note: the naming of the files is important for dvsim. The code expects file to be named:
# - binary: <something>.<key_name>.signed.bin
# - vmem: <something>.<key_name>.signed.64.vmem (flash) or .128.vmem (rram)
# - scrambled vmem: <something>.<key_name>.signed.64.scr.vmem (flash) or .128.scr.vmem (rram)
[
    genrule(
        name = "empty_test_slot_{}_{}_corrupted_{}_signed_bin".format(slot, key, group),
        testonly = True,
        srcs = [":empty_test_slot_{}_{}_{}_signed_bin".format(slot, key, group)],
        outs = ["empty_test_slot_{}_corrupted_{}.{}.signed.bin".format(slot, group, key)],
        cmd_bash = "cat $(SRCS) > $(OUTS) && dd if=/dev/zero of=$(OUTS) bs=4 seek=1971 count=1 conv=notrunc status=none",
    )
    for slot in SLOTS
    for key in SIGVERIFY_LC_KEYS
    for group in [
        "fpga_cw340_rom_with_fake_keys",
        "sim_dv",
    ]
]

# The below rule sets (vmem_file, scramble_flash_vmem/scramble_rram_vmem, and
# filegroup) are needed to run `sigverify_always` tests in DV. Tops with
# rram_ctrl (e.g. top_earlgrey) need 128-bit-word rram-scrambled vmem; other
# tops keep the pre-existing 64-bit-word flash-scrambled vmem, hence
# vmem_file/scramble_*_vmem each appearing twice below, once per word size.
[
    vmem_file(
        name = "empty_test_slot_{}_{}_corrupted_sim_dv_vmem64_signed".format(slot, key),
        testonly = True,
        src = ":empty_test_slot_{}_{}_corrupted_sim_dv_signed_bin".format(slot, key),
        word_size = 64,  # Backdoor-load VMEM image uses 64-bit words
    )
    for slot in SLOTS
    for key in SIGVERIFY_LC_KEYS
]

[
    scramble_flash_vmem(
        name = "empty_test_slot_{}_{}_corrupted_sim_dv_scr_vmem64_signed".format(slot, key),
        testonly = True,
        src = ":empty_test_slot_{}_{}_corrupted_sim_dv_vmem64_signed".format(slot, key),
        # Override the name to match what the dv testbench expects.
        out = "empty_test_slot_{}_corrupted_sim_dv.{}.signed.64".format(slot, key),
    )
    for slot in SLOTS
    for key in SIGVERIFY_LC_KEYS
]

[
    vmem_file(
        name = "empty_test_slot_{}_{}_corrupted_sim_dv_vmem128_signed".format(slot, key),
        testonly = True,
        src = ":empty_test_slot_{}_{}_corrupted_sim_dv_signed_bin".format(slot, key),
        word_size = 128,  # RRAM backdoor-load VMEM image uses 128-bit words
    )
    for slot in SLOTS
    for key in SIGVERIFY_LC_KEYS
]

[
    scramble_rram_vmem(
        name = "empty_test_slot_{}_{}_corrupted_sim_dv_scr_vmem128_signed".format(slot, key),
        testonly = True,
        src = ":empty_test_slot_{}_{}_corrupted_sim_dv_vmem128_signed".format(slot, key),
        # Override the name to match what the dv testbench expects.
        out = "empty_test_slot_{}_corrupted_sim_dv.{}.signed.128".format(slot, key),
        slot = slot,
    )
    for slot in SLOTS
    for key in SIGVERIFY_LC_KEYS
]

# This file group is here to simplify the naming of the files in the hjson testplan:
# the file group contains the files for all possible keys that follow the expected
# name format specified by the tags. Both the 64-bit-word (flash) and
# 128-bit-word (rram) variants are always included unconditionally, since
# dvsim's collateral-deployment script fetches all runfiles from this label
# regardless of which top is active; the testbench only reads whichever
# variant it actually needs.
[
    filegroup(
        name = "empty_test_slot_{}_corrupted_sim_dv".format(slot),
        testonly = True,
        srcs = [
            ":empty_test_slot_{}_{}_corrupted_sim_dv_{}".format(slot, key, file_type)
            for file_type in [
                "signed_bin",
                "vmem64_signed",
                "scr_vmem64_signed",
                "vmem128_signed",
                "scr_vmem128_signed",
            ]
            for key in SIGVERIFY_LC_KEYS
        ],
    )
    for slot in SLOTS
]

opentitan_test(
    name = "rom_e2e_flash_ctrl_init",
    srcs = ["rom_e2e_flash_ctrl_init_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
        "//hw/top_earlgrey:sim_qemu_rom_with_fake_keys": None,
    },
    # No longer relevant on RRAM; exclude all FPGA variants from CI entirely.
    # https://github.com/lowRISC/opentitan/issues/30897
    fpga = fpga_params(tags = ["skip_in_ci"]),
    deps = [
        "//hw/top/dt",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib/drivers:flash_ctrl",
        "//sw/device/silicon_creator/lib/drivers:otp",
    ],
)

opentitan_test(
    name = "rom_e2e_shutdown_exception_c",
    srcs = ["rom_e2e_shutdown_exception_c_test.c"],
    dv = dv_params(
        rom = "//hw/top:rom",
    ),
    exec_env = {
        "//hw/top_earlgrey:sim_dv": None,
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
        "//hw/top_earlgrey:sim_verilator_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        # Note: This test never prints a failure message so it will fail only
        # when it times out.
        exit_failure = "NO_FAILURE_MESSAGE",
        exit_success = MSG_TEMPLATE_BFV.format(hex_digits(CONST.BFV.INTERRUPT.INSTRUCTION_ACCESS)),
    ),
    manifest = "//sw/device/silicon_creator/rom_ext:manifest",
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    verilator = verilator_params(
        timeout = "eternal",
        exit_failure = "NO_FAILURE_MESSAGE",
        exit_success = MSG_TEMPLATE_BFV.format(hex_digits(CONST.BFV.INTERRUPT.INSTRUCTION_ACCESS)),
    ),
    deps = [
        "//hw/top:top_lib",
        "//sw/device/silicon_creator/lib:manifest_def",
        "//sw/device/silicon_creator/lib/base:static_critical",
    ],
)

opentitan_test(
    name = "rom_e2e_smoke",
    srcs = [":empty_test"],
    dv = dv_params(
        rom = "//hw/top:rom",
    ),
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_sival": None,
        "//hw/top_earlgrey:silicon_creator": None,
        "//hw/top_earlgrey:sim_dv": None,
        "//hw/top_earlgrey:sim_verilator": None,
    },
    manifest = "//sw/device/silicon_creator/rom_ext:manifest",
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    verilator = verilator_params(
        timeout = "eternal",
        rom = "//hw/top:rom",
    ),
    deps = [
        "//sw/device/lib/dif:spi_device",
        "//sw/device/lib/testing/test_framework:ottf_main",
    ],
)

opentitan_test(
    name = "rom_e2e_static_critical",
    srcs = ["rom_e2e_static_critical_test.c"],
    dv = dv_params(
        rom = "//hw/top:rom",
    ),
    exec_env = {
        "//hw/top_earlgrey:sim_dv": None,
        "//hw/top_earlgrey:sim_verilator": None,
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    manifest = "//sw/device/silicon_creator/rom_ext:manifest",
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    verilator = verilator_params(
        timeout = "eternal",
        rom = "//hw/top:rom",
    ),
    deps = [
        "//sw/device/lib/dif:hmac",
        "//sw/device/lib/testing:hmac_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib/base:sec_mmio",
    ],
)

opentitan_test(
    name = "rom_e2e_c_init",
    srcs = ["rom_e2e_c_init_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        exit_failure = CONST.SHUTDOWN.PREFIX.BFV,
        exit_success = MSG_PASS,
    ),
    deps = [
        "//hw/top:pinmux_c_regs",
        "//hw/top:top_lib",
        "//hw/top:uart_c_regs",
        "//hw/top/dt",
        "//sw/device/lib/runtime:hart",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/runtime:print",
        "//sw/device/silicon_creator/lib:manifest_def",
        "//sw/device/silicon_creator/lib/base:chip",
        "//sw/device/silicon_creator/lib/base:static_critical",
        "//sw/device/silicon_creator/lib/drivers:otp",
        "//sw/device/silicon_creator/lib/drivers:pinmux",
        "//sw/device/silicon_creator/lib/drivers:uart",
    ],
)

# Test that we can successfully boot after loading the Dev OTP image onto the
# FPGA before test execution starts.
opentitan_test(
    name = "e2e_bootup_success_otp_dev",
    srcs = [":empty_test"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_sival": None,
    },
    fpga = fpga_params(
        otp = "//hw/top_earlgrey/data/otp:img_dev",
    ),
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_creator_slot_a",
    deps = [
        "//hw/top:otp_ctrl_c_regs",
        "//hw/top/dt",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib/drivers:lifecycle",
        "//sw/device/silicon_creator/lib/drivers:otp",
        "//sw/device/silicon_creator/lib/sigverify:spx_verify",
    ],
)

opentitan_test(
    name = "sigverify_key_auth",
    srcs = [":empty_test"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        exit_failure = MSG_PASS,
        exit_success = MSG_TEMPLATE_BFV.format(hex_digits(CONST.BFV.SIGVERIFY.BAD_MLDSA_KEY)),
    ),
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_creator_slot_a",
    mldsa_key = {
        "//sw/device/silicon_creator/rom/keys/unauthorized/mldsa:mldsa_keyset": "unauthorized_key_0",
    },
    deps = [
        "//hw/top:otp_ctrl_c_regs",
        "//hw/top/dt",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib/drivers:lifecycle",
        "//sw/device/silicon_creator/lib/drivers:otp",
        "//sw/device/silicon_creator/lib/sigverify:spx_verify",
    ],
)

opentitan_test(
    name = "rom_ext_upgrade",
    srcs = ["rom_ext_upgrade_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        # Fail if we see version 3, because the test has updated twice, FAIL, version 0 twice, or PASS
        exit_failure = "(min_security_version_rom_ext:[^01])|(FAIL)|((min_security_version_rom_ext:0(?s:.*)){2,})|(PASS)",
        exit_success = "min_security_version_rom_ext:0(?s:.*)min_security_version_rom_ext:1(?s:.*)" + MSG_TEMPLATE_BFV.format(hex_digits(CONST.BFV.BOOT_POLICY.ROLLBACK)),
    ),
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_creator_slot_a",
    deps = [
        "//hw/top:otp_ctrl_c_regs",
        "//hw/top/dt",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib:boot_data",
        "//sw/device/silicon_creator/lib/drivers:lifecycle",
        "//sw/device/silicon_creator/lib/drivers:otp",
        "//sw/device/silicon_creator/lib/drivers:rstmgr",
    ],
)

opentitan_test(
    name = "rom_e2e_chip_info",
    srcs = ["chip_info_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
        "//hw/top_earlgrey:fpga_cw340_test_rom": None,
    },
    deps = [
        "//sw/device/lib/testing:ret_sram_testutils",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib:build_info",
        "//sw/device/silicon_creator/lib/drivers:retention_sram",
    ],
)
