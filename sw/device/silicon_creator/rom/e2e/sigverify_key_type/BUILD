# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//rules:const.bzl", "CONST", "get_lc_items")
load("//rules/opentitan:keyutils.bzl", "ECDSA_SPX_KEY_STRUCTS")
load(
    "//rules/opentitan:defs.bzl",
    "fpga_params",
    "opentitan_test",
)
load(
    "//rules:otp.bzl",
    "STD_OTP_OVERLAYS",
    "otp_hex",
    "otp_image",
    "otp_json",
    "otp_partition",
)
load("//rules:rom_e2e.bzl", "maybe_skip_in_ci")
load("@bazel_skylib//lib:dicts.bzl", "dicts")
load(
    ":key_type.bzl",
    "cross_slot_exit_failure",
    "cross_slot_exit_success",
    "root_exit_failure",
    "root_exit_success",
)

package(default_visibility = ["//visibility:public"])

# Expected exit signatures for matched unified root slots across LC states.
ROOT_ALLOWED_IN_LC_STATES = {
    "exit_failure": dicts.add(
        {
            key.ecdsa.name: dicts.add(
                {
                    lc_state: root_exit_failure(lc_state_val, key)
                    for lc_state, lc_state_val in get_lc_items()
                },
            )
            for key in ECDSA_SPX_KEY_STRUCTS
        },
    ),
    "exit_success": dicts.add(
        {
            key.ecdsa.name: dicts.add(
                {
                    lc_state: root_exit_success(lc_state_val, key)
                    for lc_state, lc_state_val in get_lc_items()
                },
            )
            for key in ECDSA_SPX_KEY_STRUCTS
        },
    ),
}

# Expected exit signatures for cross-slot mixing (PROD ECDSA + non-PROD SPX).
CROSS_SLOT_LC_STATES = {
    "exit_failure": {
        lc_state: cross_slot_exit_failure(lc_state_val)
        for lc_state, lc_state_val in get_lc_items()
    },
    "exit_success": {
        lc_state: cross_slot_exit_success(lc_state_val)
        for lc_state, lc_state_val in get_lc_items()
    },
}

# Unified atomic root key-type tests: pair matched (key.ecdsa, key.spx) from the
# same 52-byte OTP root slot (Slot 0 TEST, Slot 1 DEV, Slot 2 PROD).
KEY_TYPE_ROOT_TESTS = [
    {
        "name": "root_{}".format(key.ecdsa.name),
        "exit_failure": ROOT_ALLOWED_IN_LC_STATES["exit_failure"][key.ecdsa.name],
        "exit_success": ROOT_ALLOWED_IN_LC_STATES["exit_success"][key.ecdsa.name],
        "ecdsa_key": {key.ecdsa.label: key.ecdsa.name},
        "spx_key": {key.spx.label: key.spx.name},
    }
    for key in ECDSA_SPX_KEY_STRUCTS
]

# Negative cross-slot mixing tests: pair PROD ECDSA (Slot 2) with a different
# slot's SPX key (Slot 0 TEST or Slot 1 DEV); atomic `H_root` must reject with
# `BAD_ECDSA_KEY` in every SPX-enabled lifecycle state.
KEY_TYPE_CROSS_SLOT_TESTS = [
    {
        "name": "cross_slot_prod_ecdsa_{}_spx".format(key.spx.name),
        "exit_failure": CROSS_SLOT_LC_STATES["exit_failure"],
        "exit_success": CROSS_SLOT_LC_STATES["exit_success"],
        "ecdsa_key": {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
        "spx_key": {key.spx.label: key.spx.name},
    }
    for key in ECDSA_SPX_KEY_STRUCTS
    if key.spx.name != "prod_key_0"
]

KEY_TYPE_TESTS = KEY_TYPE_ROOT_TESTS + KEY_TYPE_CROSS_SLOT_TESTS

otp_json(
    name = "otp_json_enable_spx",
    partitions = [
        otp_partition(
            name = "CREATOR_SW_CFG",
            items = {
                "CREATOR_SW_CFG_SIGVERIFY_SPX_EN": otp_hex(CONST.HARDENED_TRUE),
            },
        ),
    ],
)

[
    otp_image(
        name = "otp_img_sigverify_key_type_{}".format(lc_state),
        src = "//hw/top_earlgrey/data/otp:otp_json_{}".format(lc_state),
        overlays = STD_OTP_OVERLAYS + (
            ["//sw/device/silicon_creator/rom/keys/fake/otp:json_rot_keys_hybrid_spx"] if lc_state in [
                "dev",
                "prod",
                "prod_end",
                "rma",
            ] else []
        ) + [
            ":otp_json_enable_spx",
        ],
    )
    for lc_state, _ in get_lc_items()
]

[
    opentitan_test(
        name = "sigverify_key_type_{}_{}".format(
            lc_state,
            test["name"],
        ),
        srcs = [
            "//sw/device/silicon_creator/rom/e2e:empty_test",
        ],
        ecdsa_key = test["ecdsa_key"],
        exec_env = {
            "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
        },
        fpga = fpga_params(
            exit_failure = test["exit_failure"][lc_state],
            exit_success = test["exit_success"][lc_state],
            otp = ":otp_img_sigverify_key_type_{}".format(lc_state),
            tags = maybe_skip_in_ci(lc_state_val),
        ),
        spx_key = test["spx_key"],
        deps = [
            "//sw/device/lib/testing/test_framework:ottf_main",
            "//sw/device/silicon_creator/lib/drivers:otp",
            "//sw/device/silicon_creator/lib/sigverify:spx_verify",
        ],
    )
    for test in KEY_TYPE_TESTS
    for lc_state, lc_state_val in get_lc_items()
]

test_suite(
    name = "rom_e2e_sigverify_key_type",
    tags = ["manual"],
    tests = [
        "sigverify_key_type_{}_{}".format(
            lc_state,
            test["name"],
        )
        for test in KEY_TYPE_TESTS
        for lc_state, _ in get_lc_items()
    ],
)
