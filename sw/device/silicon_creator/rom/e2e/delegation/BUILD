# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@rules_python//python:defs.bzl", "py_binary")
load("//rules:const.bzl", "CONST", "hex", "hex_digits")
load(
    "//rules:manifest.bzl",
    "delegation_cert",
    "delegation_chain",
    "manifest",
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
    "DEFAULT_TEST_FAILURE_MSG",
    "fpga_params",
    "opentitan_binary",
    "opentitan_test",
)
load(
    "//sw/device/silicon_creator/rom/e2e:defs.bzl",
    "MSG_PASS",
    "MSG_TEMPLATE_BFV",
    "SLOTS",
)
load(":mutate.bzl", "mutate_delegated_image")

package(default_visibility = ["//visibility:public"])

# Strictly distinct ECDSA P-256 keypairs across every tier:
# - Tier-0 Root (`prod_key_0`): provisioned in unified 52 B OTP Slot 2 (PROD).
# - Tier-1 Intermediate (`app_dev_0`): NOT present in ROM OTP.
# - Tier-1 / Tier-2 Leaf (`app_prod_0`): NOT present in ROM OTP.
# Because neither delegate key exists in OTP, any accidental Direct Boot
# fallback would immediately fail with `kErrorSigverifyBadEcdsaKey` (0x09535603).
_ROOT_KEY = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"}

_INTERM_KEY = {"//sw/device/silicon_creator/lib/ownership/keys/fake:ecdsa_keyset": "app_dev_0"}

_LEAF_KEY = {"//sw/device/silicon_creator/lib/ownership/keys/fake:ecdsa_keyset": "app_prod_0"}

_SHARED_BINDING_VALUE = [
    "0x11111111",
    "0x22222222",
    "0x33333333",
    "0x44444444",
    "0x55555555",
    "0x66666666",
    "0x77777777",
    "0x88888888",
]

_COMMON_DEPS = [
    "//hw/top:keymgr_dpe_c_regs",
    "//hw/top:top_lib",
    "//sw/device/lib/base:hardened",
    "//sw/device/lib/base:mmio",
    "//sw/device/lib/dif:keymgr_dpe",
    "//sw/device/lib/runtime:log",
    "//sw/device/lib/testing:keymgr_dpe_testutils",
    "//sw/device/lib/testing/test_framework:check",
    "//sw/device/lib/testing/test_framework:ottf_alerts",
    "//sw/device/lib/testing/test_framework:ottf_main",
    "//sw/device/silicon_creator/lib:boot_data",
    "//sw/device/silicon_creator/lib:boot_log",
    "//sw/device/silicon_creator/lib:error",
    "//sw/device/silicon_creator/lib:manifest",
    "//sw/device/silicon_creator/lib:manifest_def",
    "//sw/device/silicon_creator/lib/drivers:keymgr_dpe",
    "//sw/device/silicon_creator/lib/drivers:retention_sram",
    "//sw/device/silicon_creator/lib/ownership:datatypes",
]

py_binary(
    name = "mutate_delegated_image_tool",
    testonly = True,
    srcs = ["mutate_delegated_image.py"],
    main = "mutate_delegated_image.py",
)

# ---------------------------------------------------------------------------
# OTP Images
# ---------------------------------------------------------------------------

otp_json(
    name = "otp_json_keymgr_otp_meas_en",
    testonly = True,
    partitions = [
        otp_partition(
            name = "OWNER_SW_CFG",
            items = {
                "OWNER_SW_CFG_ROM_KEYMGR_OTP_MEAS_EN": otp_hex(CONST.HARDENED_TRUE),
                "OWNER_SW_CFG_ROM_KEYMGR_LOAD_ROOT_KEY_LOCK_EN": otp_hex(CONST.HARDENED_TRUE),
            },
        ),
    ],
)

# RMA OTP with SECRET2 locked (reproducible UDS seeds) + unified 52 B ECDSA
# root slots + OTP measurement enabled for distinct Slot 0 / Slot 1 contexts.
otp_image(
    name = "otp_img_delegation_rma",
    testonly = True,
    src = "//hw/top_earlgrey/data/otp:otp_json_rma",
    overlays = STD_OTP_OVERLAYS + [
        "//sw/device/silicon_creator/rom_ext/e2e:otp_json_secret2_locked",
        ":otp_json_keymgr_otp_meas_en",
    ],
)

otp_json(
    name = "otp_json_spx_enabled",
    testonly = True,
    partitions = [
        otp_partition(
            name = "CREATOR_SW_CFG",
            items = {
                "CREATOR_SW_CFG_SIGVERIFY_SPX_EN": otp_hex(CONST.HARDENED_TRUE),
            },
        ),
    ],
)

# RMA OTP with SPHINCS+ enabled + unified 52 B hybrid SPX root commitments.
otp_image(
    name = "otp_img_delegation_hybrid_spx_rma",
    testonly = True,
    src = "//hw/top_earlgrey/data/otp:otp_json_rma",
    overlays = STD_OTP_OVERLAYS + [
        "//sw/device/silicon_creator/rom/keys/fake/otp:json_rot_keys_hybrid_spx",
        ":otp_json_spx_enabled",
    ],
)

# ---------------------------------------------------------------------------
# Positive Manifests
# ---------------------------------------------------------------------------

# Direct Boot baseline sharing exact binding_value / max_key_version with
# Tier-1 Prod pass-through so KeyMgr Slot 0 & Slot 1 outputs can be compared
# bit-for-bit on physical CW340 silicon.
manifest(d = {
    "name": "manifest_direct_baseline",
    "identifier": hex(CONST.ROM_EXT),
    "version_major": "1",
    "version_minor": "0",
    "security_version": "1",
    "max_key_version": "1",
    "binding_value": _SHARED_BINDING_VALUE,
})

# Tier-1 LEAF ECDSA Prod pass-through:
# key_domain == Prod, allow_production_attestation == 1, key_diversifier == {0},
# allow_secver_ratchet == 1 (`usage_constraint = 0x7800`).
manifest(d = {
    "name": "manifest_tier1_prod",
    "identifier": hex(CONST.ROM_EXT),
    "version_major": "1",
    "version_minor": "0",
    "security_version": "1",
    "max_key_version": "1",
    "binding_value": _SHARED_BINDING_VALUE,
    "root_ecdsa_key": _ROOT_KEY,
    "delegate_ecdsa_keys": [_LEAF_KEY],
    "issuer_ecdsa_keys": [_ROOT_KEY],
    "delegation_chain": delegation_chain([
        delegation_cert(
            allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_BOTH,
            cert_type = "LEAF",
            key_diversifier = [0] * 7,
            key_domain = "Prod",
            max_security_version = 5,
            min_security_version = 1,
            target_identifier = "OTRE",
            usage_constraint = CONST.DELEGATION.USAGE_CONSTRAINT_CAPABILITY_MASK,
        ),
    ]),
})

# Tier-2 INTR -> LEAF ECDSA Dev isolated:
# Root (`prod_key_0`) -> Interm (`app_dev_0`, Prod, max=10)
# -> Leaf (`app_prod_0`, Dev, max=5, allow_production_attestation=0,
#          allow_secver_ratchet=0, non-zero key_diversifier).
manifest(d = {
    "name": "manifest_tier2_dev",
    "identifier": hex(CONST.ROM_EXT),
    "version_major": "1",
    "version_minor": "0",
    "security_version": "1",
    "max_key_version": "1",
    "binding_value": _SHARED_BINDING_VALUE,
    "root_ecdsa_key": _ROOT_KEY,
    "delegate_ecdsa_keys": [
        _INTERM_KEY,
        _LEAF_KEY,
    ],
    "issuer_ecdsa_keys": [
        _ROOT_KEY,
        _INTERM_KEY,
    ],
    "delegation_chain": delegation_chain([
        delegation_cert(
            allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_BOTH,
            cert_type = "INTR",
            key_diversifier = [0] * 7,
            key_domain = "Prod",
            max_security_version = 10,
            min_security_version = 1,
            target_identifier = "OTRE",
            usage_constraint = CONST.DELEGATION.USAGE_CONSTRAINT_CAPABILITY_MASK,
        ),
        delegation_cert(
            allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_A,
            cert_type = "LEAF",
            key_diversifier = [
                0xdead0001,
                0xdead0002,
                0xdead0003,
                0xdead0004,
                0xdead0005,
                0xdead0006,
                0xdead0007,
            ],
            key_domain = "Dev",
            max_security_version = 5,
            min_security_version = 1,
            target_identifier = "OTRE",
            # Bits 11..12 = 1; Bit 13 (allow_production_attestation) = 0;
            # Bit 14 (allow_secver_ratchet) = 0 -> 0x1800.
            usage_constraint = 0x1800,
        ),
    ]),
})

# Slot-B-only valid Tier-1 manifest with higher version_major (2) for Slot A
# soft-fallback triggering (`boot_policy_manifests_get` selects Slot A first).
manifest(d = {
    "name": "manifest_tier1_slot_b_only_v2",
    "identifier": hex(CONST.ROM_EXT),
    "version_major": "2",
    "version_minor": "0",
    "security_version": "1",
    "max_key_version": "1",
    "binding_value": _SHARED_BINDING_VALUE,
    "root_ecdsa_key": _ROOT_KEY,
    "delegate_ecdsa_keys": [_LEAF_KEY],
    "issuer_ecdsa_keys": [_ROOT_KEY],
    "delegation_chain": delegation_chain([
        delegation_cert(
            allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_B,
            cert_type = "LEAF",
            key_diversifier = [0] * 7,
            key_domain = "Prod",
            max_security_version = 5,
            min_security_version = 1,
            target_identifier = "OTRE",
            usage_constraint = CONST.DELEGATION.USAGE_CONSTRAINT_CAPABILITY_MASK,
        ),
    ]),
})

# Slot-B-only valid Tier-1 manifest with lower version_major (1) placed in
# Slot B as the valid fallback target.
manifest(d = {
    "name": "manifest_tier1_slot_b_only_v1",
    "identifier": hex(CONST.ROM_EXT),
    "version_major": "1",
    "version_minor": "0",
    "security_version": "1",
    "max_key_version": "1",
    "binding_value": _SHARED_BINDING_VALUE,
    "root_ecdsa_key": _ROOT_KEY,
    "delegate_ecdsa_keys": [_LEAF_KEY],
    "issuer_ecdsa_keys": [_ROOT_KEY],
    "delegation_chain": delegation_chain([
        delegation_cert(
            allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_B,
            cert_type = "LEAF",
            key_diversifier = [0] * 7,
            key_domain = "Prod",
            max_security_version = 5,
            min_security_version = 1,
            target_identifier = "OTRE",
            usage_constraint = CONST.DELEGATION.USAGE_CONSTRAINT_CAPABILITY_MASK,
        ),
    ]),
})

# ---------------------------------------------------------------------------
# Positive CW340 FPGA Tests
# ---------------------------------------------------------------------------

opentitan_test(
    name = "direct_boot_baseline",
    srcs = ["rom_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_TIER0_SLOT=2u",
        "EXPECTED_DEPTH=0u",
        "EXPECTED_KEY_DOMAIN=kOwnerAppDomainProd",
        "EXPECTED_ALLOW_SECVER_RATCHET=kHardenedBoolTrue",
        "CHECK_KEYMGR_DPE=1",
    ],
    ecdsa_key = _ROOT_KEY,
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        otp = ":otp_img_delegation_rma",
        testopt_clear_before_test = "True",
    ),
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_creator_slot_a",
    manifest = ":manifest_direct_baseline",
    deps = _COMMON_DEPS,
)

opentitan_test(
    name = "tier1_ecdsa_prod_boot",
    srcs = ["rom_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_TIER0_SLOT=2u",
        "EXPECTED_DEPTH=1u",
        "EXPECTED_KEY_DOMAIN=kOwnerAppDomainProd",
        "EXPECTED_ALLOW_SECVER_RATCHET=kHardenedBoolTrue",
        "CHECK_KEYMGR_DPE=1",
    ],
    ecdsa_key = _LEAF_KEY,
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        otp = ":otp_img_delegation_rma",
        testopt_clear_before_test = "True",
    ),
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_creator_slot_a",
    manifest = ":manifest_tier1_prod",
    deps = _COMMON_DEPS,
)

opentitan_test(
    name = "tier2_ecdsa_dev_boot",
    srcs = ["rom_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_TIER0_SLOT=2u",
        "EXPECTED_DEPTH=2u",
        "EXPECTED_KEY_DOMAIN=kOwnerAppDomainDev",
        "EXPECTED_ALLOW_SECVER_RATCHET=kHardenedBoolFalse",
        "CHECK_KEYMGR_DPE=1",
    ],
    ecdsa_key = _LEAF_KEY,
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        otp = ":otp_img_delegation_rma",
        testopt_clear_before_test = "True",
    ),
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_creator_slot_a",
    manifest = ":manifest_tier2_dev",
    deps = _COMMON_DEPS,
)

# Signed binaries used for dual-slot and negative test mutations.
opentitan_binary(
    name = "bin_tier1_prod_slot_a",
    testonly = True,
    srcs = ["rom_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_TIER0_SLOT=2u",
        "EXPECTED_DEPTH=1u",
        "EXPECTED_KEY_DOMAIN=kOwnerAppDomainProd",
        "EXPECTED_ALLOW_SECVER_RATCHET=kHardenedBoolTrue",
        "CHECK_KEYMGR_DPE=0",
    ],
    ecdsa_key = _LEAF_KEY,
    exec_env = [
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys",
    ],
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_creator_slot_a",
    manifest = ":manifest_tier1_prod",
    deps = _COMMON_DEPS,
)

filegroup(
    name = "bin_tier1_prod_slot_a_signed_bin",
    testonly = True,
    srcs = [":bin_tier1_prod_slot_a"],
    output_group = "fpga_cw340_rom_with_fake_keys_signed_bin",
)

opentitan_binary(
    name = "bin_tier2_dev_slot_a",
    testonly = True,
    srcs = ["rom_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_TIER0_SLOT=2u",
        "EXPECTED_DEPTH=2u",
        "EXPECTED_KEY_DOMAIN=kOwnerAppDomainDev",
        "EXPECTED_ALLOW_SECVER_RATCHET=kHardenedBoolFalse",
        "CHECK_KEYMGR_DPE=0",
    ],
    ecdsa_key = _LEAF_KEY,
    exec_env = [
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys",
    ],
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_creator_slot_a",
    manifest = ":manifest_tier2_dev",
    deps = _COMMON_DEPS,
)

filegroup(
    name = "bin_tier2_dev_slot_a_signed_bin",
    testonly = True,
    srcs = [":bin_tier2_dev_slot_a"],
    output_group = "fpga_cw340_rom_with_fake_keys_signed_bin",
)

opentitan_binary(
    name = "bin_tier1_slot_b_only_for_slot_a",
    testonly = True,
    srcs = ["rom_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_TIER0_SLOT=2u",
        "EXPECTED_DEPTH=1u",
        "EXPECTED_KEY_DOMAIN=kOwnerAppDomainProd",
        "EXPECTED_ALLOW_SECVER_RATCHET=kHardenedBoolTrue",
        "CHECK_KEYMGR_DPE=0",
    ],
    ecdsa_key = _LEAF_KEY,
    exec_env = [
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys",
    ],
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_creator_slot_a",
    manifest = ":manifest_tier1_slot_b_only_v2",
    deps = _COMMON_DEPS,
)

opentitan_binary(
    name = "bin_tier1_slot_b_valid",
    testonly = True,
    srcs = ["rom_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotB",
        "EXPECTED_TIER0_SLOT=2u",
        "EXPECTED_DEPTH=1u",
        "EXPECTED_KEY_DOMAIN=kOwnerAppDomainProd",
        "EXPECTED_ALLOW_SECVER_RATCHET=kHardenedBoolTrue",
        "CHECK_KEYMGR_DPE=1",
    ],
    ecdsa_key = _LEAF_KEY,
    exec_env = [
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys",
    ],
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_creator_slot_b",
    manifest = ":manifest_tier1_slot_b_only_v1",
    deps = _COMMON_DEPS,
)

# Soft-error fallback test: Slot A (version_major=2) is selected first by
# `boot_policy_manifests_get()`, fails with SOFT `kErrorDelegationBadSlot`
# (`allowed_slots == 0x2`), and Mask ROM cleanly falls back to Slot B (`PASS!`).
opentitan_test(
    name = "tier1_slot_b_soft_fallback",
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        assemble = "{{slot_a}}@{} {{slot_b}}@{}".format(
            SLOTS["a"],
            SLOTS["b"],
        ),
        binaries = {
            ":bin_tier1_slot_b_only_for_slot_a": "slot_a",
            ":bin_tier1_slot_b_valid": "slot_b",
        },
        exit_failure = DEFAULT_TEST_FAILURE_MSG,
        exit_success = MSG_PASS,
        otp = ":otp_img_delegation_rma",
        testopt_clear_before_test = "True",
    ),
)

# ---------------------------------------------------------------------------
# Negative Exact-BFV Artifacts & CW340 FPGA Tests
# ---------------------------------------------------------------------------

mutate_delegated_image(
    name = "img_neg_bad_cert_type",
    src = ":bin_tier1_prod_slot_a_signed_bin",
    issuer0_key = _ROOT_KEY,
    leaf_key = _LEAF_KEY,
    set_cert_type = ["0:{}".format(hex(CONST.DELEGATION.CERT_TYPE_INTERMEDIATE))],
)

mutate_delegated_image(
    name = "img_neg_bad_policy_subsetting",
    src = ":bin_tier2_dev_slot_a_signed_bin",
    issuer0_key = _ROOT_KEY,
    issuer1_key = _INTERM_KEY,
    leaf_key = _LEAF_KEY,
    # Tier-1 parent has max_security_version=10; widen Tier-2 child to 20.
    # Also bump version_major to 2 so when paired with Slot B (version_major=1)
    # in `neg_hard_fail_no_fallback`, Slot A is unambiguously tried first.
    set_manifest_version_major = "2",
    set_max_secver = ["1:20"],
)

mutate_delegated_image(
    name = "img_neg_bad_identifier",
    src = ":bin_tier1_prod_slot_a_signed_bin",
    issuer0_key = _ROOT_KEY,
    leaf_key = _LEAF_KEY,
    set_target_id = ["0:{}".format(hex(CONST.OWNER))],
)

mutate_delegated_image(
    name = "img_neg_bad_version",
    src = ":bin_tier1_prod_slot_a_signed_bin",
    issuer0_key = _ROOT_KEY,
    leaf_key = _LEAF_KEY,
    # Leaf cert ceiling is 5; set manifest.security_version to 6.
    set_manifest_secver = "6",
)

mutate_delegated_image(
    name = "img_neg_bad_constraint_unrevocable",
    src = ":bin_tier1_prod_slot_a_signed_bin",
    issuer0_key = _ROOT_KEY,
    leaf_key = _LEAF_KEY,
    set_max_secver = ["0:0xffffffff"],
)

mutate_delegated_image(
    name = "img_neg_bad_constraint_wildcard_domain",
    src = ":bin_tier1_prod_slot_a_signed_bin",
    issuer0_key = _ROOT_KEY,
    leaf_key = _LEAF_KEY,
    set_key_domain = ["0:0"],
)

mutate_delegated_image(
    name = "img_neg_bad_cert_signature",
    src = ":bin_tier1_prod_slot_a_signed_bin",
    corrupt_cert_sig = 0,
    issuer0_key = _ROOT_KEY,
    leaf_key = _LEAF_KEY,
)

_SINGLE_SLOT_NEG_TESTS = [
    {
        "name": "neg_bad_cert_type",
        "bin": ":img_neg_bad_cert_type",
        "otp": ":otp_img_delegation_rma",
        "bfv": CONST.BFV.DELEGATION.BAD_CERT_TYPE,
    },
    {
        "name": "neg_bad_policy_subsetting",
        "bin": ":img_neg_bad_policy_subsetting",
        "otp": ":otp_img_delegation_rma",
        "bfv": CONST.BFV.DELEGATION.BAD_POLICY_SUBSETTING,
    },
    {
        "name": "neg_bad_identifier",
        "bin": ":img_neg_bad_identifier",
        "otp": ":otp_img_delegation_rma",
        "bfv": CONST.BFV.DELEGATION.BAD_IDENTIFIER,
    },
    {
        "name": "neg_bad_version",
        "bin": ":img_neg_bad_version",
        "otp": ":otp_img_delegation_rma",
        "bfv": CONST.BFV.DELEGATION.BAD_VERSION,
    },
    {
        "name": "neg_bad_slot",
        "bin": ":bin_tier1_slot_b_only_for_slot_a",
        "otp": ":otp_img_delegation_rma",
        "bfv": CONST.BFV.DELEGATION.BAD_SLOT,
    },
    {
        "name": "neg_bad_constraint_unrevocable",
        "bin": ":img_neg_bad_constraint_unrevocable",
        "otp": ":otp_img_delegation_rma",
        "bfv": CONST.BFV.DELEGATION.BAD_CONSTRAINT,
    },
    {
        "name": "neg_bad_constraint_wildcard_domain",
        "bin": ":img_neg_bad_constraint_wildcard_domain",
        "otp": ":otp_img_delegation_rma",
        "bfv": CONST.BFV.DELEGATION.BAD_CONSTRAINT,
    },
    {
        "name": "neg_spx_delegation_rejected",
        "bin": ":bin_tier1_prod_slot_a",
        "otp": ":otp_img_delegation_hybrid_spx_rma",
        "bfv": CONST.BFV.DELEGATION.BAD_ALGORITHM,
    },
    {
        "name": "neg_bad_cert_signature",
        "bin": ":img_neg_bad_cert_signature",
        "otp": ":otp_img_delegation_rma",
        "bfv": CONST.BFV.DELEGATION.BAD_SIGNATURE,
    },
]

[
    opentitan_test(
        name = t["name"],
        exec_env = {
            "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
        },
        fpga = fpga_params(
            assemble = "{{slot_a}}@{}".format(SLOTS["a"]),
            binaries = {
                t["bin"]: "slot_a",
            },
            exit_failure = MSG_PASS,
            exit_success = MSG_TEMPLATE_BFV.format(hex_digits(t["bfv"])),
            otp = t["otp"],
            testopt_clear_before_test = "True",
        ),
    )
    for t in _SINGLE_SLOT_NEG_TESTS
]

# Hard-error no-fallback test (Base RFC Section 4.3.5): Slot A (version_major=2) has
# Tier-2 `BadPolicySubsetting` (HARD error `BFV:03444c03`) and Slot B has a
# valid signed delegated ROM_EXT (version_major=1). Mask ROM MUST halt
# immediately with `BFV:03444c03` without ever attempting Slot B.
opentitan_test(
    name = "neg_hard_fail_no_fallback",
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        assemble = "{{slot_a}}@{} {{slot_b}}@{}".format(
            SLOTS["a"],
            SLOTS["b"],
        ),
        binaries = {
            ":img_neg_bad_policy_subsetting": "slot_a",
            ":bin_tier1_slot_b_valid": "slot_b",
        },
        exit_failure = MSG_PASS,
        exit_success = MSG_TEMPLATE_BFV.format(
            hex_digits(CONST.BFV.DELEGATION.BAD_POLICY_SUBSETTING),
        ),
        otp = ":otp_img_delegation_rma",
        testopt_clear_before_test = "True",
    ),
)

test_suite(
    name = "rom_delegation_e2e_suite",
    tests = [
        ":direct_boot_baseline",
        ":neg_hard_fail_no_fallback",
        ":tier1_ecdsa_prod_boot",
        ":tier1_slot_b_soft_fallback",
        ":tier2_ecdsa_dev_boot",
    ] + [":" + t["name"] for t in _SINGLE_SLOT_NEG_TESTS],
)
