# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@bazel_skylib//lib:dicts.bzl", "dicts")
load(
    "//rules:const.bzl",
    "CONST",
    "get_lc_items",
    "hex_digits",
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
load(
    "//rules/opentitan:defs.bzl",
    "fpga_params",
    "opentitan_test",
)
load(
    "//rules/opentitan:keyutils.bzl",
    "MLDSA_KEY_STRUCTS",
    "MLDSA_SPX_KEY_STRUCTS",
    "filter_key_structs_for_lc_state",
)
load(
    "//sw/device/silicon_creator/rom/e2e:defs.bzl",
    "MSG_PASS",
    "MSG_TEMPLATE_BFV_LCV",
)

package(default_visibility = ["//visibility:public"])

KEY_VALIDITY_TESTS = [
    {
        "name": "revoked",
        "exit_failure": dicts.add(
            {
                lc_state: MSG_PASS
                for lc_state, _ in get_lc_items()
            },
        ),
        "exit_success": dicts.add(
            {
                lc_state: MSG_TEMPLATE_BFV_LCV.format(
                    hex_digits(CONST.BFV.SIGVERIFY.BAD_MLDSA_KEY),
                    hex_digits(lc_state_val),
                )
                for lc_state, lc_state_val in get_lc_items()
            },
        ),
        "state": otp_hex(CONST.SIGVERIFY.KEY_STATE.REVOKED),
    },
    {
        "name": "blank",
        "exit_failure": dicts.add(
            {
                lc_state: MSG_PASS
                for lc_state, _ in get_lc_items()
            },
        ),
        "exit_success": dicts.add(
            {
                lc_state: MSG_TEMPLATE_BFV_LCV.format(
                    hex_digits(CONST.BFV.SIGVERIFY.BAD_MLDSA_KEY),
                    hex_digits(lc_state_val),
                )
                for lc_state, lc_state_val in get_lc_items()
            },
        ),
        "state": otp_hex(CONST.SIGVERIFY.KEY_STATE.BLANK),
    },
]

[
    otp_json(
        name = "otp_json_sigverify_key_validity_{}".format(test["name"]),
        partitions = [
            otp_partition(
                name = "CREATOR_SW_CFG",
                items = {
                    "CREATOR_SW_CFG_SIGVERIFY_SPX_EN": otp_hex(CONST.MLDSA_ONLY_ALLOW_GATE),
                },
            ),
            otp_partition(
                name = "ROT_CREATOR_AUTH_STATE",
                items = {
                    "ROT_CREATOR_AUTH_STATE_KEY{}".format(i): test["state"]
                    for i in range(8)
                },
            ),
        ],
    )
    for test in KEY_VALIDITY_TESTS
]

[
    otp_image(
        name = "otp_img_sigverify_key_validity_{}_{}".format(
            test["name"],
            lc_state,
        ),
        src = "//hw/top_earlgrey/data/otp:otp_json_{}".format(lc_state),
        overlays = STD_OTP_OVERLAYS + [
            ":otp_json_sigverify_key_validity_{}".format(test["name"]),
        ],
    )
    for test in KEY_VALIDITY_TESTS
    for lc_state, _ in get_lc_items()
]

[
    opentitan_test(
        name = "sigverify_key_validity_{}_{}_{}_{}".format(
            test["name"],
            lc_state,
            key.mldsa.name,
            key.spx.name if key.spx else "mldsa_only",
        ),
        srcs = ["//sw/device/silicon_creator/rom/e2e:empty_test"],
        exec_env = {
            "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
        },
        fpga = fpga_params(
            exit_failure = test["exit_failure"][lc_state],
            exit_success = test["exit_success"][lc_state],
            otp = ":otp_img_sigverify_key_validity_{}_{}".format(
                test["name"],
                lc_state,
            ),
            tags = maybe_skip_in_ci(lc_state_val),
        ),
        mldsa_key = {key.mldsa.label: key.mldsa.name},
        spx_key = {key.spx.label: key.spx.name} if key.spx else {},
        deps = [
            "//sw/device/lib/testing/test_framework:ottf_main",
        ],
    )
    for test in KEY_VALIDITY_TESTS
    for lc_state, lc_state_val in get_lc_items()
    for key in filter_key_structs_for_lc_state(
        MLDSA_KEY_STRUCTS + MLDSA_SPX_KEY_STRUCTS,
        lc_state_val,
    )
]

test_suite(
    name = "rom_e2e_sigverify_key_validity",
    tags = ["manual"],
    tests = [
        "sigverify_key_validity_{}_{}_{}_{}".format(
            test["name"],
            lc_state,
            key.mldsa.name,
            key.spx.name if key.spx else "mldsa_only",
        )
        for test in KEY_VALIDITY_TESTS
        for lc_state, lc_state_val in get_lc_items()
        for key in filter_key_structs_for_lc_state(
            MLDSA_KEY_STRUCTS + MLDSA_SPX_KEY_STRUCTS,
            lc_state_val,
        )
    ],
)
