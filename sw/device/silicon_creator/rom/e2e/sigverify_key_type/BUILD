# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@bazel_skylib//lib:dicts.bzl", "dicts")
load("//rules:const.bzl", "CONST", "get_lc_items")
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
)
load(
    ":key_type.bzl",
    "mldsa_exit_failure",
    "mldsa_exit_success",
)

package(default_visibility = ["//visibility:public"])

# Expected exit signatures for ML-DSA-only and Hybrid keys against LC states.
MLDSA_ALLOWED_IN_LC_STATES = {
    "exit_failure": dicts.add(
        {
            key.mldsa.name: dicts.add(
                {
                    lc_state: mldsa_exit_failure(lc_state_val, key)
                    for lc_state, lc_state_val in get_lc_items()
                },
            )
            for key in MLDSA_KEY_STRUCTS + MLDSA_SPX_KEY_STRUCTS
        },
    ),
    "exit_success": dicts.add(
        {
            key.mldsa.name: dicts.add(
                {
                    lc_state: mldsa_exit_success(lc_state_val, key)
                    for lc_state, lc_state_val in get_lc_items()
                },
            )
            for key in MLDSA_KEY_STRUCTS + MLDSA_SPX_KEY_STRUCTS
        },
    ),
}

# ML-DSA-only key type tests (allow gate set so LC policy is isolated).
KEY_TYPE_MLDSA_TESTS = [
    {
        "name": "mldsa_{}".format(key.mldsa.name),
        "exit_failure": MLDSA_ALLOWED_IN_LC_STATES["exit_failure"][key.mldsa.name],
        "exit_success": MLDSA_ALLOWED_IN_LC_STATES["exit_success"][key.mldsa.name],
        "mldsa_key": {key.mldsa.label: key.mldsa.name},
        "spx_key": {},
        "otp_prefix": "otp_img_sigverify_key_type_mldsa_only",
    }
    for key in MLDSA_KEY_STRUCTS
]

# Hybrid (ML-DSA-87 + SHA-384 prehash SLH-DSA) key type tests (allow gate blank).
KEY_TYPE_HYBRID_TESTS = [
    {
        "name": "hybrid_{}".format(key.mldsa.name),
        "exit_failure": MLDSA_ALLOWED_IN_LC_STATES["exit_failure"][key.mldsa.name],
        "exit_success": MLDSA_ALLOWED_IN_LC_STATES["exit_success"][key.mldsa.name],
        "mldsa_key": {key.mldsa.label: key.mldsa.name},
        "spx_key": {key.spx.label: key.spx.name},
        "otp_prefix": "otp_img_sigverify_key_type_hybrid",
    }
    for key in MLDSA_SPX_KEY_STRUCTS
]

KEY_TYPE_TESTS = KEY_TYPE_MLDSA_TESTS + KEY_TYPE_HYBRID_TESTS

otp_json(
    name = "otp_json_allow_mldsa_only",
    partitions = [
        otp_partition(
            name = "CREATOR_SW_CFG",
            items = {
                "CREATOR_SW_CFG_SIGVERIFY_SPX_EN": otp_hex(CONST.MLDSA_ONLY_ALLOW_GATE),
            },
        ),
    ],
)

otp_json(
    name = "otp_json_hybrid_only",
    partitions = [
        otp_partition(
            name = "CREATOR_SW_CFG",
            items = {
                "CREATOR_SW_CFG_SIGVERIFY_SPX_EN": otp_hex(0x0),
            },
        ),
    ],
)

[
    otp_image(
        name = "otp_img_sigverify_key_type_mldsa_only_{}".format(lc_state),
        src = "//hw/top_earlgrey/data/otp:otp_json_{}".format(lc_state),
        overlays = STD_OTP_OVERLAYS + [
            ":otp_json_allow_mldsa_only",
        ],
    )
    for lc_state, _ in get_lc_items()
]

[
    otp_image(
        name = "otp_img_sigverify_key_type_hybrid_{}".format(lc_state),
        src = "//hw/top_earlgrey/data/otp:otp_json_{}".format(lc_state),
        overlays = STD_OTP_OVERLAYS + [
            ":otp_json_hybrid_only",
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
        exec_env = {
            "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
        },
        fpga = fpga_params(
            exit_failure = test["exit_failure"][lc_state],
            exit_success = test["exit_success"][lc_state],
            otp = ":{}_{}".format(
                test["otp_prefix"],
                lc_state,
            ),
            tags = maybe_skip_in_ci(lc_state_val),
        ),
        mldsa_key = test["mldsa_key"],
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
