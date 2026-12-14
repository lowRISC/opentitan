# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//rules:const.bzl", "CONST", "hex")
load("//rules:manifest.bzl", "manifest")
load(
    "//rules:otp.bzl",
    "STD_OTP_OVERLAYS",
    "otp_hex",
    "otp_image",
    "otp_json",
    "otp_partition",
)
load("//rules/opentitan:cc.bzl", "opentitan_binary_assemble")
load(
    "//rules/opentitan:defs.bzl",
    "fpga_params",
    "opentitan_binary",
    "opentitan_test",
    "qemu_params",
)
load(
    "//sw/device/silicon_creator/rom/e2e:defs.bzl",
    "SLOTS",
)
load(
    "//sw/device/silicon_creator/rom_ext:defs.bzl",
    "ROM_EXT_VARIATIONS",
)
load(
    "//sw/device/silicon_creator/rom_ext/e2e:defs.bzl",
    "OWNER_SLOTS",
)

package(default_visibility = ["//visibility:public"])

_NO_REFRESH_VARIATIONS = {
    name: {
        "rom_ext": "//sw/device/silicon_creator/rom_ext:rom_ext_{}_slot_a".format(name),
        "slot_spec": variation.slot_spec,
    }
    for name, variation in ROM_EXT_VARIATIONS.items()
}

_NO_REFRESH_VARIATIONS |= {
    "on_change_dice_mldsa": {
        "rom_ext": "//sw/device/silicon_creator/rom_ext:rom_ext_on_change_dice_mldsa",
        "slot_spec": ROM_EXT_VARIATIONS["dice_mldsa"].slot_spec,
    },
}

[
    opentitan_test(
        name = "no_refresh_{}_test".format(variation_name),
        srcs = ["no_refresh_test.c"],
        exec_env = {
            "//hw/top_earlgrey:fpga_cw310_rom_ext": None,
            "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
            "//hw/top_earlgrey:sim_qemu_rom_ext": None,
        },
        fpga = fpga_params(
            exit_failure = "Rebooting[\\s\\S]*DICE cert cache miss[\\s\\S]*Rebooted",
            exit_success = "Rebooted\r\n",
            rom_ext = variation["rom_ext"],
            testopt_clear_before_test = "True",
        ),
        qemu = qemu_params(
            exit_failure = "Rebooting[\\s\\S]*DICE cert cache miss[\\s\\S]*Rebooted",
            exit_success = "Rebooted\r\n",
            rom_ext = variation["rom_ext"],
        ),
        slot_spec = variation["slot_spec"],
        deps = [
            "//sw/device/lib/base:status",
            "//sw/device/lib/runtime:log",
            "//sw/device/lib/testing/test_framework:check",
            "//sw/device/lib/testing/test_framework:ottf_main",
            "//sw/device/silicon_creator/lib/drivers:retention_sram",
            "//sw/device/silicon_creator/lib/drivers:rstmgr",
        ],
    )
    for variation_name, variation in _NO_REFRESH_VARIATIONS.items()
]

_VARIATION_INTEROP_TEST_CASES = [
    {
        "first": "x509",
        "second": "cwt",
    },
    {
        "first": "cwt",
        "second": "x509",
    },
]

[
    opentitan_binary_assemble(
        name = "dice_{}_rom_ext_owner_bundle".format(name),
        testonly = True,
        bins = {
            "//sw/device/silicon_creator/rom_ext:rom_ext_dice_{}_slot_a".format(name): SLOTS["a"],
            "//sw/device/silicon_creator/rom_ext/e2e/attestation:print_certs": OWNER_SLOTS["a"],
        },
        exec_env = [
            "//hw/top_earlgrey:fpga_cw310_rom_with_fake_keys",
            "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys",
            "//hw/top_earlgrey:sim_qemu_rom_with_fake_keys",
        ],
    )
    for name in _VARIATION_INTEROP_TEST_CASES[0].values()
]

[
    opentitan_test(
        name = "variation_interop_{}_first_test".format(tc["first"]),
        exec_env = {
            "//hw/top_earlgrey:fpga_cw310_rom_with_fake_keys": None,
            "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
            "//hw/top_earlgrey:sim_qemu_rom_with_fake_keys": None,
        },
        fpga = fpga_params(
            binaries = {
                ":dice_{}_rom_ext_owner_bundle".format(tc["second"]): "second",
                ":dice_{}_rom_ext_owner_bundle".format(tc["first"]): "firmware",
            },
            otp = "//sw/device/silicon_creator/rom_ext/e2e:otp_img_secret2_locked_rma",
            test_cmd = """
                --second-bootstrap={second}
            """,
            test_harness = "//sw/host/tests/rom_ext/e2e_variation_interop",
            testopt_clear_before_test = "True",
        ),
        qemu = qemu_params(
            binaries = {
                ":dice_{}_rom_ext_owner_bundle".format(tc["second"]): "second",
                ":dice_{}_rom_ext_owner_bundle".format(tc["first"]): "firmware",
            },
            otp = "//sw/device/silicon_creator/rom_ext/e2e:otp_img_secret2_locked_rma",
            test_cmd = """
                --bootstrap={firmware}
                --second-bootstrap={second}
            """,
            test_harness = "//sw/host/tests/rom_ext/e2e_variation_interop",
        ),
    )
    for tc in _VARIATION_INTEROP_TEST_CASES
]

test_suite(
    name = "variation_interop_tests",
    tags = ["manual"],
    tests = [
        "variation_interop_{}_first_test".format(
            tc["first"],
        )
        for tc in _VARIATION_INTEROP_TEST_CASES
    ],
)

opentitan_binary(
    name = "modify_digest",
    testonly = True,
    srcs = ["modify_digest.c"],
    exec_env = [
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys",
        "//hw/top_earlgrey:sim_qemu_rom_with_fake_keys",
    ],
    deps = [
        "//hw/top_earlgrey/ip_autogen/flash_ctrl:flash_ctrl_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:status",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_alerts",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib/drivers:flash_ctrl",
        "//sw/device/silicon_creator/lib/drivers:hmac",
    ],
)

CORRUPTED_DIGEST_TEST_CMDS = """
    --exec="no-op --info='##### Prepare CDI cert page'"
    --exec="bootstrap --clear-uart=true {firmware}"
    --exec="console --non-interactive --exit-success='{exit_success}' --exit-failure='{exit_failure}' --timeout=10s"
    --exec="no-op --info='##### Corrupt CDI cert page'"
    --exec="bootstrap --clear-uart=true {modify_digest}"
    --exec="console --non-interactive --exit-success='PASS!' --timeout=10s"
    --exec="bootstrap --clear-uart=true {firmware}"
    --exec="no-op --info='##### Corruption should be detected and reboot'"
    --exec="console --non-interactive --exit-success='BFV:03444303' --exit-failure='{exit_success}' --timeout=10s"
    --exec="no-op --info='##### Corruption fixed in the second boot'"
    --exec="console --non-interactive --exit-success='{exit_success}' --exit-failure='{exit_failure}' --timeout=10s"
    no-op
"""

opentitan_test(
    name = "corrupted_digest_test",
    srcs = ["//sw/device/silicon_creator/rom_ext/e2e/verified_boot:boot_test"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
        "//hw/top_earlgrey:sim_qemu_rom_ext": None,
    },
    fpga = fpga_params(
        binaries = {
            ":modify_digest": "modify_digest",
        },
        test_cmd = CORRUPTED_DIGEST_TEST_CMDS,
        testopt_bootstrap = "False",
        testopt_clear_before_test = "True",
    ),
    qemu = qemu_params(
        binaries = {
            ":modify_digest": "modify_digest",
        },
        test_cmd = ("""
            --exec="transport init"
        """ + CORRUPTED_DIGEST_TEST_CMDS),
    ),
    deps = [
        "//sw/device/lib/base:status",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib:boot_log",
        "//sw/device/silicon_creator/lib/drivers:retention_sram",
    ],
)

CORRUPTED_DIGEST_MLDSA_TEST_CMDS = """
    --exec="no-op --info='##### Prepare CDI cert page'"
    --exec="bootstrap --clear-uart=true {firmware}"
    --exec="console --non-interactive --exit-success='{exit_success}' --exit-failure='{exit_failure}' --timeout=10s"
    --exec="no-op --info='##### Corrupt CDI cert page'"
    --exec="bootstrap --clear-uart=true {modify_digest}"
    --exec="console --non-interactive --exit-success='PASS!' --timeout=10s"
    --exec="bootstrap --clear-uart=true {firmware}"
    --exec="no-op --info='##### Corruption should be detected and reboot'"
    --exec="console --non-interactive --exit-success='warning: corrupted DICE page; erasing' --exit-failure='{exit_success}' --timeout=10s"
    --exec="no-op --info='##### Corruption fixed in the second boot'"
    --exec="console --non-interactive --exit-success='{exit_success}' --exit-failure='{exit_failure}' --timeout=10s"
    no-op
"""

opentitan_test(
    name = "corrupted_digest_dice_mldsa_test",
    srcs = ["//sw/device/silicon_creator/rom_ext/e2e/verified_boot:boot_test"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
        "//hw/top_earlgrey:sim_qemu_rom_ext": None,
    },
    fpga = fpga_params(
        binaries = {
            ":modify_digest": "modify_digest",
        },
        rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_dice_mldsa_slot_a",
        test_cmd = CORRUPTED_DIGEST_MLDSA_TEST_CMDS,
        testopt_bootstrap = "False",
        testopt_clear_before_test = "True",
    ),
    qemu = qemu_params(
        binaries = {
            ":modify_digest": "modify_digest",
        },
        rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_dice_mldsa_slot_a",
        test_cmd = ("""
            --exec="transport init"
        """ + CORRUPTED_DIGEST_MLDSA_TEST_CMDS),
    ),
    slot_spec = ROM_EXT_VARIATIONS["dice_mldsa"].slot_spec,
    deps = [
        "//sw/device/lib/base:status",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib:boot_log",
        "//sw/device/silicon_creator/lib/drivers:retention_sram",
    ],
)

DEBUG_MODE_TESTCASES = [
    {
        "name": "off",
        "key": {"//sw/device/silicon_creator/lib/ownership/keys/fake:ecdsa_keyset": "app_prod_0"},
        "defines": ["TEST_EXPECT_DEBUG_OFF=1"],
    },
    {
        "name": "on",
        "key": {"//sw/device/silicon_creator/lib/ownership/keys/fake:ecdsa_keyset": "app_test_0"},
        "defines": ["TEST_EXPECT_DEBUG_ON=1"],
    },
]

[
    opentitan_test(
        name = "debug_mode_{}_{}_test".format(
            testcase["name"],
            variation_name,
        ),
        srcs = ["debug_mode_test.c"],
        defines = testcase["defines"],
        ecdsa_key = testcase["key"],
        exec_env = {
            "//hw/top_earlgrey:fpga_cw310_rom_ext": None,
            "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
            "//hw/top_earlgrey:sim_qemu_rom_ext": None,
        },
        fpga = fpga_params(
            rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_{}_slot_a".format(variation_name),
        ),
        qemu = qemu_params(
            rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_{}_slot_a".format(variation_name),
        ),
        slot_spec = variation.slot_spec,
        deps = [
            "//sw/device/lib/base:status",
            "//sw/device/lib/runtime:log",
            "//sw/device/lib/testing/test_framework:check",
            "//sw/device/lib/testing/test_framework:ottf_main",
            "//sw/device/silicon_creator/lib/cert:ram_msg",
            "//sw/device/silicon_creator/lib/drivers:flash_ctrl",
            "//sw/device/silicon_creator/lib/drivers:retention_sram",
            "//sw/device/silicon_creator/lib/drivers:rstmgr",
            "//sw/device/silicon_creator/manuf/base:perso_tlv_data",
        ],
    )
    for testcase in DEBUG_MODE_TESTCASES
    for variation_name, variation in ROM_EXT_VARIATIONS.items()
]

opentitan_test(
    name = "on_demand_refresh_test",
    srcs = ["on_demand_refresh_test.c"],
    defines = [
        "TEST_EXPECTED_UDS_PUB_LEN=1312",
    ],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw310_rom_ext": None,
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
        "//hw/top_earlgrey:sim_qemu_rom_ext": None,
    },
    fpga = fpga_params(
        rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_on_demand_dice_mldsa",
        testopt_clear_before_test = "True",
    ),
    qemu = qemu_params(
        rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_on_demand_dice_mldsa",
    ),
    slot_spec = ROM_EXT_VARIATIONS["dice_mldsa"].slot_spec,
    deps = [
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:crc32",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/base:status",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_alerts",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib/cert:ram_msg",
        "//sw/device/silicon_creator/lib/drivers:flash_ctrl",
        "//sw/device/silicon_creator/lib/drivers:retention_sram",
        "//sw/device/silicon_creator/lib/drivers:rstmgr",
    ],
)

opentitan_test(
    name = "mldsa87_refresh_test",
    srcs = ["on_demand_refresh_test.c"],
    defines = [
        "TEST_EXPECTED_UDS_PUB_LEN=2592",
    ],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw310_rom_ext": None,
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
        "//hw/top_earlgrey:sim_qemu_rom_ext": None,
    },
    fpga = fpga_params(
        rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_on_demand_dice_mldsa87",
        testopt_clear_before_test = "True",
    ),
    qemu = qemu_params(
        rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_on_demand_dice_mldsa87",
    ),
    slot_spec = ROM_EXT_VARIATIONS["dice_mldsa"].slot_spec,
    deps = [
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:crc32",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/base:status",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_alerts",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib/cert:ram_msg",
        "//sw/device/silicon_creator/lib/drivers:flash_ctrl",
        "//sw/device/silicon_creator/lib/drivers:retention_sram",
        "//sw/device/silicon_creator/lib/drivers:rstmgr",
    ],
)

opentitan_test(
    name = "corrupted_mldsa_digest_test",
    srcs = ["corrupted_mldsa_digest_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw310_rom_ext": None,
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
        "//hw/top_earlgrey:sim_qemu_rom_ext": None,
    },
    fpga = fpga_params(
        rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_dice_mldsa_slot_a",
        testopt_clear_before_test = "True",
    ),
    qemu = qemu_params(
        rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_dice_mldsa_slot_a",
    ),
    slot_spec = ROM_EXT_VARIATIONS["dice_mldsa"].slot_spec,
    deps = [
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/base:status",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_alerts",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib/cert:dice_storage",
        "//sw/device/silicon_creator/lib/cert:ram_msg",
        "//sw/device/silicon_creator/lib/drivers:flash_ctrl",
        "//sw/device/silicon_creator/lib/drivers:retention_sram",
        "//sw/device/silicon_creator/lib/drivers:rstmgr",
        "//sw/device/silicon_creator/manuf/base:perso_tlv_data",
    ],
)

otp_json(
    name = "otp_json_watchdog_350ms",
    partitions = [
        otp_partition(
            name = "OWNER_SW_CFG",
            items = {
                # 0.35s * 200000Hz = 70000
                "OWNER_SW_CFG_ROM_WATCHDOG_BITE_THRESHOLD_CYCLES": otp_hex(70000),
            },
        ),
    ],
)

otp_image(
    name = "otp_img_secret2_locked_watchdog_350ms_prod",
    src = "//hw/ip/otp_ctrl/data:otp_json_prod",
    overlays = STD_OTP_OVERLAYS + [
        "//sw/device/silicon_creator/rom_ext/e2e:otp_json_secret2_locked",
        ":otp_json_watchdog_350ms",
    ],
)

opentitan_test(
    name = "watchdog_mldsa_test",
    srcs = ["watchdog_mldsa_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw310_rom_ext": None,
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
        "//hw/top_earlgrey:sim_qemu_rom_ext": None,
    },
    fpga = fpga_params(
        otp = ":otp_img_secret2_locked_watchdog_350ms_prod",
        rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_dice_mldsa_slot_a",
        testopt_clear_after_test = "True",
        testopt_clear_before_test = "True",
    ),
    qemu = qemu_params(
        otp = ":otp_img_secret2_locked_watchdog_350ms_prod",
        rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_dice_mldsa_slot_a",
    ),
    slot_spec = ROM_EXT_VARIATIONS["dice_mldsa"].slot_spec,
    deps = [
        "//hw/ip/aon_timer/data:aon_timer_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib/drivers:retention_sram",
        "//sw/device/silicon_creator/lib/drivers:rstmgr",
    ],
)

opentitan_test(
    name = "watchdog_skip_cert_gen_test",
    srcs = ["watchdog_skip_cert_gen_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw310_rom_ext": None,
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
        "//hw/top_earlgrey:sim_qemu_rom_ext": None,
    },
    fpga = fpga_params(
        exit_failure = "First boot[\\s\\S]*DICE cert cache miss[\\s\\S]*Second boot",
        rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_dice_mldsa_slot_a",
        testopt_clear_before_test = "True",
    ),
    qemu = qemu_params(
        exit_failure = "First boot[\\s\\S]*DICE cert cache miss[\\s\\S]*Second boot",
        rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_dice_mldsa_slot_a",
    ),
    slot_spec = ROM_EXT_VARIATIONS["dice_mldsa"].slot_spec,
    deps = [
        "//sw/device/lib/arch:device",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:math",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib/cert:ram_msg",
        "//sw/device/silicon_creator/lib/drivers:retention_sram",
        "//sw/device/silicon_creator/lib/drivers:rstmgr",
        "//sw/device/silicon_creator/lib/drivers:watchdog",
    ],
)

opentitan_test(
    name = "watchdog_mldsa_low_power_test",
    srcs = ["watchdog_mldsa_low_power_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw310_rom_ext": None,
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
        # Not supported in QEMU whilst low power is not modelled.
    },
    fpga = fpga_params(
        otp = ":otp_img_secret2_locked_watchdog_350ms_prod",
        rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_dice_mldsa_slot_a",
        testopt_clear_after_test = "True",
        testopt_clear_before_test = "True",
    ),
    slot_spec = ROM_EXT_VARIATIONS["dice_mldsa"].slot_spec,
    deps = [
        "//hw/ip/aon_timer/data:aon_timer_c_regs",
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:mmio",
        "//sw/device/lib/dif:aon_timer",
        "//sw/device/lib/dif:pwrmgr",
        "//sw/device/lib/runtime:hart",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing:pwrmgr_testutils",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib/cert:ram_msg",
        "//sw/device/silicon_creator/lib/drivers:retention_sram",
        "//sw/device/silicon_creator/lib/drivers:rstmgr",
    ],
)
