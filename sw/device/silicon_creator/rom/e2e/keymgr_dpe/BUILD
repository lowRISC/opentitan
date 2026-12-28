# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load(
    "//rules:const.bzl",
    "CONST",
)
load(
    "//rules:otp.bzl",
    "STD_OTP_OVERLAYS",
    "otp_hex",
    "otp_image",
    "otp_json",
    "otp_partition",
)
load(
    "//rules/opentitan:defs.bzl",
    "dv_params",
    "fpga_params",
    "opentitan_test",
    "qemu_params",
    "verilator_params",
)

package(default_visibility = ["//visibility:public"])

rom_e2e_keymgr_dpe_init_configs = [
    {
        "name": "otp_meas",
        "value": CONST.HARDENED_TRUE,
        "kdf_engine": CONST.HARDENED_FALSE,
    },
    {
        "name": "otp_no_meas",
        "value": CONST.HARDENED_FALSE,
        "kdf_engine": CONST.HARDENED_FALSE,
    },
    {
        "name": "otp_invalid_meas",
        "value": 0,
        "kdf_engine": CONST.HARDENED_FALSE,
    },
    {
        "name": "otp_meas_otbn_hkdf",
        "value": CONST.HARDENED_TRUE,
        "kdf_engine": CONST.HARDENED_TRUE,
    },
    {
        "name": "otp_no_meas_otbn_hkdf",
        "value": CONST.HARDENED_FALSE,
        "kdf_engine": CONST.HARDENED_TRUE,
    },
]

[
    otp_json(
        name = "otp_json_keymgr_dpe_{}".format(config["name"]),
        partitions = [
            otp_partition(
                name = "OWNER_SW_CFG",
                items = {
                    "OWNER_SW_CFG_ROM_KEYMGR_OTP_MEAS_EN": otp_hex(config["value"]),
                    "OWNER_SW_CFG_ROM_KEYMGR_KDF_ENGINE_SELECTION": otp_hex(config["kdf_engine"]),
                },
            ),
        ],
    )
    for config in rom_e2e_keymgr_dpe_init_configs
]

[
    otp_image(
        name = "otp_img_keymgr_dpe_{}".format(config["name"]),
        src = "//hw/top_earlgrey/data/otp:otp_json_rma",
        overlays = STD_OTP_OVERLAYS + [":otp_json_keymgr_dpe_{}".format(config["name"])],
        visibility = ["//visibility:private"],
    )
    for config in rom_e2e_keymgr_dpe_init_configs
]

[
    opentitan_test(
        name = "rom_e2e_keymgr_dpe_init_{}".format(config["name"]),
        srcs = [":rom_e2e_keymgr_dpe_init_test.c"],
        dv = dv_params(
            rom = "//hw/top:rom",
        ),
        ecdsa_key = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
        exec_env = {
            "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
            "//hw/top_earlgrey:sim_dv": None,
            "//hw/top_earlgrey:sim_verilator": None,
            "//hw/top_earlgrey:sim_qemu_rom_with_fake_keys": None,
        },
        fpga = fpga_params(
            otp = ":otp_img_keymgr_dpe_{}".format(config["name"]),
        ),
        manifest = "//sw/device/silicon_creator/rom_ext:manifest",
        qemu = qemu_params(
            globals = {
                # Test uses rstmgr, keep running on fatal resets:
                "ot-rstmgr.fatal_reset": 0,
            },
            otp = ":otp_img_keymgr_dpe_{}".format(config["name"]),
        ),
        verilator = verilator_params(
            timeout = "eternal",
            otp = ":otp_img_keymgr_dpe_{}".format(config["name"]),
            rom = "//hw/top:rom",
        ),
        deps = [
            "//hw/top:keymgr_dpe_c_regs",
            "//hw/top:otbn_c_regs",
            "//hw/top/dt:otbn",
            "//sw/device/lib/base:memory",
            "//sw/device/lib/base:multibits",
            "//sw/device/lib/dif:keymgr_dpe",
            "//sw/device/lib/dif:otbn",
            "//sw/device/lib/dif:otp_ctrl",
            "//sw/device/lib/dif:rstmgr",
            "//sw/device/lib/testing:keymgr_dpe_testutils",
            "//sw/device/lib/testing:otbn_testutils",
            "//sw/device/lib/testing:otp_ctrl_testutils",
            "//sw/device/lib/testing:rstmgr_testutils",
            "//sw/device/lib/testing/test_framework:ottf_ld_silicon_creator_slot_a",
            "//sw/device/lib/testing/test_framework:ottf_main",
            "//sw/device/silicon_creator/lib/drivers:otp",
            "//sw/otbn/keymgr:keymgr_hkdf",
        ],
    )
    for config in rom_e2e_keymgr_dpe_init_configs
]

test_suite(
    name = "keymgr_dpe_init",
    tags = ["manual"],
    tests = [
        "rom_e2e_keymgr_dpe_init_{}".format(config["name"])
        for config in rom_e2e_keymgr_dpe_init_configs
    ],
)
