# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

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
    "DEFAULT_TEST_FAILURE_MSG",
    "fpga_params",
    "opentitan_binary",
    "opentitan_test",
    "verilator_params",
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
    "SLOTS",
)

package(default_visibility = ["//visibility:public"])

MLDSA_OPERATIONAL_LC_STATES = get_lc_items(
    CONST.LCV.DEV,
    CONST.LCV.PROD,
    CONST.LCV.PROD_END,
    CONST.LCV.RMA,
)

# Blank allow gate (0x0): only Hybrid slots are allowed in Dev/Prod/RMA, and
# only TestMldsaOnly + Hybrid slots are allowed in TEST_UNLOCKED*.
otp_json(
    name = "otp_json_gate_blank",
    partitions = [
        otp_partition(
            name = "CREATOR_SW_CFG",
            items = {
                "CREATOR_SW_CFG_SIGVERIFY_SPX_EN": otp_hex(0x0),
            },
        ),
    ],
)

otp_json(
    name = "otp_json_mldsa_key4_revoked",
    partitions = [
        otp_partition(
            name = "ROT_CREATOR_AUTH_STATE",
            items = {
                # Slot 4 holds prod_key_0 (Prod ML-DSA-only) in json_rot_keys.
                "ROT_CREATOR_AUTH_STATE_KEY4": otp_hex(CONST.SIGVERIFY.KEY_STATE.REVOKED),
            },
        ),
    ],
)

[
    otp_image(
        name = "otp_img_{}_gate_blank".format(lc_state),
        src = "//hw/top_earlgrey/data/otp:otp_json_{}".format(lc_state),
        overlays = STD_OTP_OVERLAYS + [
            ":otp_json_gate_blank",
        ],
    )
    for lc_state, _ in get_lc_items(
        CONST.LCV.TEST_UNLOCKED0,
        CONST.LCV.DEV,
        CONST.LCV.PROD,
        CONST.LCV.PROD_END,
        CONST.LCV.RMA,
    )
]

otp_image(
    name = "otp_img_prod_mldsa_revoked",
    src = "//hw/top_earlgrey/data/otp:otp_json_prod",
    overlays = STD_OTP_OVERLAYS + [
        ":otp_json_mldsa_key4_revoked",
    ],
)

_TEST_DEPS = [
    "//hw/top:otp_ctrl_c_regs",
    "//sw/device/lib/runtime:log",
    "//sw/device/lib/testing/test_framework:ottf_main",
    "//sw/device/silicon_creator/lib:manifest_def",
    "//sw/device/silicon_creator/lib:nvm_ctrl",
    "//sw/device/silicon_creator/lib/drivers:lifecycle",
    "//sw/device/silicon_creator/lib/drivers:otp",
    "//sw/device/silicon_creator/lib/sigverify:spx_verify",
]

# Signed ML-DSA-only (Slot 4: prod_key_0) and Hybrid (Slot 6: prod_key_2 +
# spx_sha384 prod_key_0) binaries used for negative and fallback tests.
opentitan_binary(
    name = "mldsa_prod_bin",
    testonly = True,
    srcs = ["sigverify_mldsa_test.c"],
    exec_env = ["//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys"],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    deps = _TEST_DEPS,
)

opentitan_binary(
    name = "mldsa_prod_slot_b_bin",
    testonly = True,
    srcs = ["sigverify_mldsa_test.c"],
    exec_env = ["//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys"],
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_creator_slot_b",
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    slot = "b",
    deps = _TEST_DEPS,
)

opentitan_binary(
    name = "hybrid_prod_bin",
    testonly = True,
    srcs = ["sigverify_mldsa_test.c"],
    exec_env = ["//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys"],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_2"},
    spx_key = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_sha384_keyset": "prod_key_0"},
    deps = _TEST_DEPS,
)

filegroup(
    name = "mldsa_prod_signed_bin",
    testonly = True,
    srcs = [":mldsa_prod_bin"],
    output_group = "fpga_cw340_rom_with_fake_keys_signed_bin",
)

filegroup(
    name = "hybrid_prod_signed_bin",
    testonly = True,
    srcs = [":hybrid_prod_bin"],
    output_group = "fpga_cw340_rom_with_fake_keys_signed_bin",
)

# Corrupt bit 0 or trailing pad byte 4627 of the ML-DSA signature.
[
    genrule(
        name = "mldsa_prod_{}_bin".format(name),
        testonly = True,
        srcs = [":mldsa_prod_signed_bin"],
        outs = ["mldsa_prod_{}.bin".format(name)],
        cmd = "$(location //sw/device/silicon_creator/lib/sigverify:mldsa_manifest_corrupt) --mode={} $< $@".format(mode),
        tools = ["//sw/device/silicon_creator/lib/sigverify:mldsa_manifest_corrupt"],
    )
    for name, mode in [
        ("bad_sig", "bad-sig"),
        ("bad_padding", "bad-padding"),
        ("strip_sig", "strip-sig"),
    ]
]

genrule(
    name = "hybrid_prod_bad_sig_bin",
    testonly = True,
    srcs = [":hybrid_prod_signed_bin"],
    outs = ["hybrid_prod_bad_sig.bin"],
    cmd = "$(location //sw/device/silicon_creator/lib/sigverify:mldsa_manifest_corrupt) --mode=bad-sig $< $@",
    tools = ["//sw/device/silicon_creator/lib/sigverify:mldsa_manifest_corrupt"],
)

# Positive ML-DSA-only boot tests (allow gate 0x8d6c8c17 set in img_{lc_state}).
[
    opentitan_test(
        name = "sigverify_mldsa_{}_{}".format(
            lc_state,
            key.mldsa.name,
        ),
        srcs = ["sigverify_mldsa_test.c"],
        exec_env = {
            "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
        },
        fpga = fpga_params(
            exit_failure = DEFAULT_TEST_FAILURE_MSG,
            exit_success = "spx_en=0x8d6c8c17, spx_en_otp=0x8d6c8c17[\\s\\S]*" + MSG_PASS,
            otp = "//hw/top_earlgrey/data/otp:img_{}".format(lc_state),
            tags = maybe_skip_in_ci(lc_state_val),
        ),
        mldsa_key = {key.mldsa.label: key.mldsa.name},
        deps = _TEST_DEPS,
    )
    for lc_state, lc_state_val in MLDSA_OPERATIONAL_LC_STATES
    for key in filter_key_structs_for_lc_state(MLDSA_KEY_STRUCTS, lc_state_val)
]

# Positive Hybrid ML-DSA-87 + SHA-384 prehash SLH-DSA boot tests (allow gate
# blank, proving Hybrid slots boot without the ML-DSA-only allow gate).
[
    opentitan_test(
        name = "sigverify_mldsa_hybrid_{}_{}".format(
            lc_state,
            key.mldsa.name,
        ),
        srcs = ["sigverify_mldsa_test.c"],
        exec_env = {
            "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
        },
        fpga = fpga_params(
            exit_failure = DEFAULT_TEST_FAILURE_MSG,
            exit_success = "spx_en=0x00000000, spx_en_otp=0x00000000[\\s\\S]*" + MSG_PASS,
            otp = ":otp_img_{}_gate_blank".format(lc_state),
            tags = maybe_skip_in_ci(lc_state_val),
        ),
        mldsa_key = {key.mldsa.label: key.mldsa.name},
        spx_key = {key.spx.label: key.spx.name},
        deps = _TEST_DEPS,
    )
    for lc_state, lc_state_val in MLDSA_OPERATIONAL_LC_STATES
    for key in filter_key_structs_for_lc_state(MLDSA_SPX_KEY_STRUCTS, lc_state_val)
]

# TEST_UNLOCKED0 with blank allow gate accepts TestMldsaOnly (Slot 0) and
# Hybrid slots (Slot 1), while rejecting DevMldsaOnly (Slot 2) and
# ProdMldsaOnly (Slot 4).
opentitan_test(
    name = "sigverify_mldsa_test_unlocked0_only",
    srcs = ["sigverify_mldsa_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        exit_failure = DEFAULT_TEST_FAILURE_MSG,
        exit_success = "spx_en=0x8d6c8c17, spx_en_otp=0x00000000[\\s\\S]*" + MSG_PASS,
        otp = ":otp_img_test_unlocked0_gate_blank",
    ),
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "test_key_0"},
    deps = _TEST_DEPS,
)

opentitan_test(
    name = "sigverify_mldsa_test_unlocked0_hybrid",
    srcs = ["sigverify_mldsa_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        exit_failure = DEFAULT_TEST_FAILURE_MSG,
        exit_success = "spx_en=0x8d6c8c17, spx_en_otp=0x00000000[\\s\\S]*" + MSG_PASS,
        otp = ":otp_img_test_unlocked0_gate_blank",
    ),
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "test_key_1"},
    spx_key = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_sha384_keyset": "test_key_0"},
    deps = _TEST_DEPS,
)

opentitan_test(
    name = "sigverify_mldsa_test_unlocked0_dev_gate_blank_rejected",
    srcs = ["sigverify_mldsa_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        exit_failure = MSG_PASS,
        exit_success = MSG_TEMPLATE_BFV_LCV.format(
            hex_digits(CONST.BFV.SIGVERIFY.BAD_MLDSA_KEY),
            hex_digits(CONST.LCV.TEST_UNLOCKED0),
        ),
        otp = ":otp_img_test_unlocked0_gate_blank",
    ),
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "dev_key_0"},
    deps = _TEST_DEPS,
)

opentitan_test(
    name = "sigverify_mldsa_test_unlocked0_prod_gate_blank_rejected",
    srcs = ["sigverify_mldsa_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        exit_failure = MSG_PASS,
        exit_success = MSG_TEMPLATE_BFV_LCV.format(
            hex_digits(CONST.BFV.SIGVERIFY.BAD_MLDSA_KEY),
            hex_digits(CONST.LCV.TEST_UNLOCKED0),
        ),
        otp = ":otp_img_test_unlocked0_gate_blank",
    ),
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    deps = _TEST_DEPS,
)

# Negative allow-gate tests: ML-DSA-only slots rejected in PROD and RMA when
# CREATOR_SW_CFG_SIGVERIFY_SPX_EN != 0x8d6c8c17.
opentitan_test(
    name = "sigverify_mldsa_prod_gate_blank_rejected",
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        binaries = {":mldsa_prod_signed_bin": "firmware"},
        exit_failure = MSG_PASS,
        exit_success = MSG_TEMPLATE_BFV_LCV.format(
            hex_digits(CONST.BFV.SIGVERIFY.BAD_MLDSA_KEY),
            hex_digits(CONST.LCV.PROD),
        ),
        otp = ":otp_img_prod_gate_blank",
    ),
    manifest = None,
)

opentitan_test(
    name = "sigverify_mldsa_rma_test_gate_blank_rejected",
    srcs = ["sigverify_mldsa_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        exit_failure = MSG_PASS,
        exit_success = MSG_TEMPLATE_BFV_LCV.format(
            hex_digits(CONST.BFV.SIGVERIFY.BAD_MLDSA_KEY),
            hex_digits(CONST.LCV.RMA),
        ),
        otp = ":otp_img_rma_gate_blank",
    ),
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "test_key_0"},
    deps = _TEST_DEPS,
)

# Negative ROM verification tests under ML-DSA-only (Prod, allow gate set).
opentitan_test(
    name = "sigverify_mldsa_bad_sig",
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        binaries = {":mldsa_prod_bad_sig_bin": "firmware"},
        exit_failure = MSG_PASS,
        exit_success = MSG_TEMPLATE_BFV_LCV.format(
            hex_digits(CONST.BFV.SIGVERIFY.BAD_MLDSA_SIGNATURE),
            hex_digits(CONST.LCV.PROD),
        ),
        otp = "//hw/top_earlgrey/data/otp:img_prod",
    ),
    manifest = None,
)

opentitan_test(
    name = "sigverify_mldsa_bad_padding",
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        binaries = {":mldsa_prod_bad_padding_bin": "firmware"},
        exit_failure = MSG_PASS,
        exit_success = MSG_TEMPLATE_BFV_LCV.format(
            hex_digits(CONST.BFV.SIGVERIFY.BAD_MLDSA_SIGNATURE),
            hex_digits(CONST.LCV.PROD),
        ),
        otp = "//hw/top_earlgrey/data/otp:img_prod",
    ),
    manifest = None,
)

opentitan_test(
    name = "sigverify_mldsa_missing_ext",
    srcs = ["sigverify_mldsa_test.c"],
    ecdsa_key = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        exit_failure = MSG_PASS,
        exit_success = MSG_TEMPLATE_BFV_LCV.format(
            hex_digits(CONST.BFV.MANIFEST.BAD_EXTENSION),
            hex_digits(CONST.LCV.PROD),
        ),
        otp = "//hw/top_earlgrey/data/otp:img_prod",
    ),
    deps = _TEST_DEPS,
)

opentitan_test(
    name = "sigverify_mldsa_unauthorized_key",
    srcs = ["sigverify_mldsa_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        exit_failure = MSG_PASS,
        exit_success = MSG_TEMPLATE_BFV_LCV.format(
            hex_digits(CONST.BFV.SIGVERIFY.BAD_MLDSA_KEY),
            hex_digits(CONST.LCV.PROD),
        ),
        otp = "//hw/top_earlgrey/data/otp:img_prod",
    ),
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/unauthorized/mldsa:mldsa_keyset": "unauthorized_key_0"},
    deps = _TEST_DEPS,
)

opentitan_test(
    name = "sigverify_mldsa_revoked_key",
    srcs = ["sigverify_mldsa_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        exit_failure = MSG_PASS,
        exit_success = MSG_TEMPLATE_BFV_LCV.format(
            hex_digits(CONST.BFV.SIGVERIFY.BAD_MLDSA_KEY),
            hex_digits(CONST.LCV.PROD),
        ),
        otp = ":otp_img_prod_mldsa_revoked",
    ),
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    deps = _TEST_DEPS,
)

# Negative ROM verification test (ML-DSA key present, signature extension stripped).
opentitan_test(
    name = "sigverify_mldsa_strip_sig",
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        binaries = {":mldsa_prod_strip_sig_bin": "firmware"},
        exit_failure = MSG_PASS,
        exit_success = MSG_TEMPLATE_BFV_LCV.format(
            hex_digits(CONST.BFV.MANIFEST.BAD_EXTENSION),
            hex_digits(CONST.LCV.PROD),
        ),
        otp = "//hw/top_earlgrey/data/otp:img_prod",
    ),
    manifest = None,
)

# Downgrade prevention: Hybrid slot key (prod_key_2, Slot 6) signed without
# SLH-DSA extensions fails OT-ROOT-v1 commitment lookup even when the allow
# gate is set.
opentitan_test(
    name = "sigverify_mldsa_hybrid_missing_spx",
    srcs = ["sigverify_mldsa_test.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        exit_failure = MSG_PASS,
        exit_success = MSG_TEMPLATE_BFV_LCV.format(
            hex_digits(CONST.BFV.SIGVERIFY.BAD_MLDSA_KEY),
            hex_digits(CONST.LCV.PROD),
        ),
        otp = "//hw/top_earlgrey/data/otp:img_prod",
    ),
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_2"},
    deps = _TEST_DEPS,
)

# Negative Hybrid ROM verification test (valid SLH-DSA, corrupted ML-DSA).
opentitan_test(
    name = "sigverify_mldsa_hybrid_bad_sig",
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        binaries = {":hybrid_prod_bad_sig_bin": "firmware"},
        exit_failure = MSG_PASS,
        exit_success = MSG_TEMPLATE_BFV_LCV.format(
            hex_digits(CONST.BFV.SIGVERIFY.BAD_MLDSA_SIGNATURE),
            hex_digits(CONST.LCV.PROD),
        ),
        otp = ":otp_img_prod_gate_blank",
    ),
    manifest = None,
)

# Slot A bad ML-DSA signature triggers RFC §5.7.2 cleanup and falls back to
# valid ML-DSA image in Slot B.
opentitan_test(
    name = "sigverify_mldsa_slot_a_bad_sig_slot_b_fallback",
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        assemble = "{{bad_a}}@{} {{good_b}}@{}".format(
            SLOTS["a"],
            SLOTS["b"],
        ),
        binaries = {
            ":mldsa_prod_bad_sig_bin": "bad_a",
            ":mldsa_prod_slot_b_bin": "good_b",
        },
        exit_failure = DEFAULT_TEST_FAILURE_MSG,
        exit_success = "rom_ext_slot=B[\\s\\S]*" + MSG_PASS,
        otp = "//hw/top_earlgrey/data/otp:img_prod",
    ),
    manifest = None,
)

# ROM verification Verilator smoke test (Prod, ML-DSA-only).
opentitan_test(
    name = "sigverify_mldsa_prod_verilator_smoke",
    srcs = ["sigverify_mldsa_test.c"],
    exec_env = {
        "//hw/top_earlgrey:sim_verilator_rom_with_fake_keys": None,
    },
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    verilator = verilator_params(
        timeout = "eternal",
        otp = "//hw/top_earlgrey/data/otp:img_prod",
        tags = ["manual"],
    ),
    deps = _TEST_DEPS,
)

test_suite(
    name = "rom_e2e_sigverify_mldsa",
    tags = ["manual"],
    tests = [
        "sigverify_mldsa_{}_{}".format(
            lc_state,
            key.mldsa.name,
        )
        for lc_state, lc_state_val in MLDSA_OPERATIONAL_LC_STATES
        for key in filter_key_structs_for_lc_state(MLDSA_KEY_STRUCTS, lc_state_val)
    ] + [
        "sigverify_mldsa_hybrid_{}_{}".format(
            lc_state,
            key.mldsa.name,
        )
        for lc_state, lc_state_val in MLDSA_OPERATIONAL_LC_STATES
        for key in filter_key_structs_for_lc_state(MLDSA_SPX_KEY_STRUCTS, lc_state_val)
    ] + [
        "sigverify_mldsa_bad_padding",
        "sigverify_mldsa_bad_sig",
        "sigverify_mldsa_hybrid_bad_sig",
        "sigverify_mldsa_hybrid_missing_spx",
        "sigverify_mldsa_missing_ext",
        "sigverify_mldsa_prod_gate_blank_rejected",
        "sigverify_mldsa_revoked_key",
        "sigverify_mldsa_rma_test_gate_blank_rejected",
        "sigverify_mldsa_slot_a_bad_sig_slot_b_fallback",
        "sigverify_mldsa_strip_sig",
        "sigverify_mldsa_test_unlocked0_dev_gate_blank_rejected",
        "sigverify_mldsa_test_unlocked0_hybrid",
        "sigverify_mldsa_test_unlocked0_only",
        "sigverify_mldsa_test_unlocked0_prod_gate_blank_rejected",
        "sigverify_mldsa_unauthorized_key",
    ],
)
