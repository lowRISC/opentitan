# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@rules_python//python:defs.bzl", "py_binary")
load("//rules:const.bzl", "CONST", "hex", "hex_digits")
load(
    "//rules:manifest.bzl",
    "delegation_cert",
    "delegation_chain",
    "delegation_chain_spx",
    "delegation_spx_entry",
    "manifest",
)
load("//rules:signing.bzl", "sign_bin")
load(
    "//rules/opentitan:defs.bzl",
    "DEFAULT_TEST_FAILURE_MSG",
    "DEFAULT_TEST_SUCCESS_MSG",
    "fpga_params",
    "opentitan_binary",
    "opentitan_test",
)
load("//sw/device/silicon_creator/rom_ext:defs.bzl", "ROM_EXT_VERSION")
load(":mutate.bzl", "mutate_bl0_delegated_image")

package(default_visibility = ["//visibility:public"])

# ---------------------------------------------------------------------------
# Strictly Distinct Keypairs Across Every Tier
# ---------------------------------------------------------------------------
# BL0 Delegation Keys (ROM_EXT -> BL0):
# - Tier-0 Roots exist in `test_owner.c`'s APPK keyring:
#   * Key 2 (`ECDS`, Prod): `ownership/app_prod_0`
#   * Key 3 (`H+Pu`, Prod): `ownership/app_prod_0` (ECDSA + SPX Pure)
#   * Key 4 (`H+S2`, Dev):  `ownership/app_dev_0`  (ECDSA + SPX Prehash)
# - Tier-1 Intermediates & Tier-2 Leaves come from `rom/keys/fake/...` and are
#   ABSENT from `test_owner.c`'s APPK keyring (zero accidental Direct Boot).
_OWNER_ROOT_PROD_ECDSA = {"//sw/device/silicon_creator/lib/ownership/keys/fake:ecdsa_keyset": "app_prod_0"}

_OWNER_ROOT_PROD_SPX = {"//sw/device/silicon_creator/lib/ownership/keys/fake:spx_keyset": "app_prod_0"}

_OWNER_ROOT_DEV_ECDSA = {"//sw/device/silicon_creator/lib/ownership/keys/fake:ecdsa_keyset": "app_dev_0"}

_OWNER_ROOT_DEV_SPX = {"//sw/device/silicon_creator/lib/ownership/keys/fake:spx_keyset": "app_dev_0"}

_BL0_INTERM_ECDSA = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_1"}

_BL0_LEAF_ECDSA = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "dev_key_0"}

_BL0_LEAF_SPX_PURE = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_keyset": "dev_key_0"}

# Hybrid SPX Prehash distinct chain (`app_dev_0 -> rom/prod_key_0 -> rom/prod_key_1`).
# Note `rom/keys/fake/spx:spx_keyset` configures `prod_key_1` with `:domain=PreHashedSha256`.
_BL0_PREHASH_INTERM_ECDSA = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"}

_BL0_PREHASH_INTERM_SPX = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_keyset": "prod_key_0"}

_BL0_PREHASH_LEAF_ECDSA = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_1"}

_BL0_PREHASH_LEAF_SPX = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_keyset": "prod_key_1"}

# Mask ROM Delegation Keys (ROM -> ROM_EXT) for the 2-stage showstopper test:
# - Tier-0 Root (`rom/prod_key_0`): provisioned in unified 52 B OTP Slot 2.
# - Tier-1 Intermediate (`ownership/app_dev_0`): ABSENT from Mask ROM OTP.
# - Tier-2 Leaf (`ownership/app_prod_0`): ABSENT from Mask ROM OTP.
_ROM_ROOT_ECDSA = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"}

_ROM_INTERM_ECDSA = {"//sw/device/silicon_creator/lib/ownership/keys/fake:ecdsa_keyset": "app_dev_0"}

_ROM_LEAF_ECDSA = {"//sw/device/silicon_creator/lib/ownership/keys/fake:ecdsa_keyset": "app_prod_0"}

# Decision D9 delegation-enabled ROM_EXT (`OT_ROM_EXT_DELEGATION_ENABLE=1`).
_ROM_EXT_DELEGATION = "//sw/device/silicon_creator/rom_ext:rom_ext_dice_x509_slot_a_delegation"

# RMA OTP with SECRET2 locked and UDS root key load lock enabled.
_OTP_DELEGATION = "//sw/device/silicon_creator/rom/e2e/delegation:otp_img_delegation_rma"

# Default ROM_EXT (`OT_ROM_EXT_DELEGATION_ENABLE=0`) for fail-closed negative test.
_ROM_EXT_DISABLED = "//sw/device/silicon_creator/rom_ext:rom_ext_dice_x509_slot_a"

_SHARED_BINDING_VALUE = [
    "0x21212121",
    "0x32323232",
    "0x43434343",
    "0x54545454",
    "0x65656565",
    "0x76767676",
    "0x87878787",
    "0x98989898",
]

_COMMON_DEPS = [
    "//hw/top:keymgr_dpe_c_regs",
    "//hw/top:rv_dm_c_regs",
    "//hw/top:top_lib",
    "//sw/device/lib/base:abs_mmio",
    "//sw/device/lib/base:bitfield",
    "//sw/device/lib/base:csr",
    "//sw/device/lib/base:hardened",
    "//sw/device/lib/base:mmio",
    "//sw/device/lib/base:multibits",
    "//sw/device/lib/dif:keymgr_dpe",
    "//sw/device/lib/runtime:log",
    "//sw/device/lib/testing:keymgr_dpe_testutils",
    "//sw/device/lib/testing/test_framework:check",
    "//sw/device/lib/testing/test_framework:ottf_main",
    "//sw/device/silicon_creator/lib:boot_data",
    "//sw/device/silicon_creator/lib:boot_log",
    "//sw/device/silicon_creator/lib:error",
    "//sw/device/silicon_creator/lib:manifest",
    "//sw/device/silicon_creator/lib:manifest_def",
    "//sw/device/silicon_creator/lib/boot_svc:boot_svc_header",
    "//sw/device/silicon_creator/lib/boot_svc:boot_svc_min_bl0_sec_ver",
    "//sw/device/silicon_creator/lib/boot_svc:boot_svc_msg",
    "//sw/device/silicon_creator/lib/boot_svc:boot_svc_ownership_activate",
    "//sw/device/silicon_creator/lib/boot_svc:boot_svc_ownership_unlock",
    "//sw/device/silicon_creator/lib/drivers:keymgr_dpe",
    "//sw/device/silicon_creator/lib/drivers:retention_sram",
    "//sw/device/silicon_creator/lib/drivers:rstmgr",
    "//sw/device/silicon_creator/lib/ownership:datatypes",
]

py_binary(
    name = "mutate_bl0_delegated_image_tool",
    testonly = True,
    srcs = ["mutate_bl0_delegated_image.py"],
    main = "mutate_bl0_delegated_image.py",
)

# ---------------------------------------------------------------------------
# BL0 Manifests (Direct, Tier-1, Tier-2, Hybrid SPX, Bits 11..14, Slot B)
# ---------------------------------------------------------------------------

manifest(d = {
    "name": "manifest_bl0_direct_baseline",
    "identifier": hex(CONST.OWNER),
    "version_major": "1",
    "version_minor": "0",
    "security_version": "1",
    "max_key_version": "1",
    "binding_value": _SHARED_BINDING_VALUE,
})

# Tier-1 LEAF ECDSA Prod pass-through (`usage_constraint = 0x7800`,
# `key_domain = Prod`, `key_diversifier = {0}`).
manifest(d = {
    "name": "manifest_bl0_tier1_prod",
    "identifier": hex(CONST.OWNER),
    "version_major": "1",
    "version_minor": "0",
    "security_version": "1",
    "max_key_version": "1",
    "binding_value": _SHARED_BINDING_VALUE,
    "root_ecdsa_key": _OWNER_ROOT_PROD_ECDSA,
    "delegate_ecdsa_keys": [_BL0_LEAF_ECDSA],
    "issuer_ecdsa_keys": [_OWNER_ROOT_PROD_ECDSA],
    "delegation_chain": delegation_chain([
        delegation_cert(
            allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_BOTH,
            cert_type = "LEAF",
            key_diversifier = [0] * 7,
            key_domain = "Prod",
            max_security_version = 5,
            min_security_version = 1,
            target_identifier = "OTB0",
            usage_constraint = CONST.DELEGATION.USAGE_CONSTRAINT_CAPABILITY_MASK,
        ),
    ]),
})

# Tier-2 INTR -> LEAF ECDSA Dev with Bit 12 (`allow_debug = 0`) and
# Bit 13 (`allow_production_attestation = 0`), plus custom `key_diversifier`.
# Bits 11 (0x0800) + 14 (0x4000) = 0x4800.
manifest(d = {
    "name": "manifest_bl0_tier2_dev_no_debug_no_attest",
    "identifier": hex(CONST.OWNER),
    "version_major": "1",
    "version_minor": "0",
    "security_version": "1",
    "max_key_version": "1",
    "binding_value": _SHARED_BINDING_VALUE,
    "root_ecdsa_key": _OWNER_ROOT_PROD_ECDSA,
    "delegate_ecdsa_keys": [
        _BL0_INTERM_ECDSA,
        _BL0_LEAF_ECDSA,
    ],
    "issuer_ecdsa_keys": [
        _OWNER_ROOT_PROD_ECDSA,
        _BL0_INTERM_ECDSA,
    ],
    "delegation_chain": delegation_chain([
        delegation_cert(
            allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_BOTH,
            cert_type = "INTR",
            key_diversifier = [0] * 7,
            key_domain = "Prod",
            max_security_version = 10,
            min_security_version = 1,
            target_identifier = "OTB0",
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
            target_identifier = "OTB0",
            usage_constraint = 0x4800,
        ),
    ]),
})

# Tier-1 LEAF Hybrid SPX Pure (`H+Pu`, `DLGC` + `DLGS`).
manifest(d = {
    "name": "manifest_bl0_tier1_hybrid_spx_pure",
    "identifier": hex(CONST.OWNER),
    "version_major": "1",
    "version_minor": "0",
    "security_version": "1",
    "max_key_version": "1",
    "binding_value": _SHARED_BINDING_VALUE,
    "root_ecdsa_key": _OWNER_ROOT_PROD_ECDSA,
    "root_spx_key": _OWNER_ROOT_PROD_SPX,
    "delegate_ecdsa_keys": [_BL0_LEAF_ECDSA],
    "delegate_spx_keys": [_BL0_LEAF_SPX_PURE],
    "issuer_ecdsa_keys": [_OWNER_ROOT_PROD_ECDSA],
    "issuer_spx_keys": [_OWNER_ROOT_PROD_SPX],
    "delegation_chain": delegation_chain([
        delegation_cert(
            allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_BOTH,
            cert_type = "LEAF",
            delegate_key_alg = "HybridSpxPure",
            key_diversifier = [0] * 7,
            key_domain = "Prod",
            max_security_version = 5,
            min_security_version = 1,
            target_identifier = "OTB0",
            usage_constraint = CONST.DELEGATION.USAGE_CONSTRAINT_CAPABILITY_MASK,
        ),
    ]),
    "delegation_chain_spx": delegation_chain_spx([
        delegation_spx_entry(),
    ]),
})

# Tier-2 INTR -> LEAF Hybrid SPX Prehash (`H+S2`, `DLGC` + `DLGS`).
# Tier-0 Root is `test_owner` Key 4 (`app_dev_0`, `Dev`), so domain stays `Dev`.
manifest(d = {
    "name": "manifest_bl0_tier2_hybrid_spx_prehash",
    "identifier": hex(CONST.OWNER),
    "version_major": "1",
    "version_minor": "0",
    "security_version": "1",
    "max_key_version": "1",
    "binding_value": _SHARED_BINDING_VALUE,
    "root_ecdsa_key": _OWNER_ROOT_DEV_ECDSA,
    "root_spx_key": _OWNER_ROOT_DEV_SPX,
    "delegate_ecdsa_keys": [
        _BL0_PREHASH_INTERM_ECDSA,
        _BL0_PREHASH_LEAF_ECDSA,
    ],
    "delegate_spx_keys": [
        _BL0_PREHASH_INTERM_SPX,
        _BL0_PREHASH_LEAF_SPX,
    ],
    "issuer_ecdsa_keys": [
        _OWNER_ROOT_DEV_ECDSA,
        _BL0_PREHASH_INTERM_ECDSA,
    ],
    "issuer_spx_keys": [
        _OWNER_ROOT_DEV_SPX,
        _BL0_PREHASH_INTERM_SPX,
    ],
    "delegation_chain": delegation_chain([
        delegation_cert(
            allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_BOTH,
            cert_type = "INTR",
            delegate_key_alg = "HybridSpxPrehash",
            key_diversifier = [0] * 7,
            key_domain = "Dev",
            max_security_version = 10,
            min_security_version = 1,
            target_identifier = "OTB0",
            usage_constraint = CONST.DELEGATION.USAGE_CONSTRAINT_CAPABILITY_MASK,
        ),
        delegation_cert(
            allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_A,
            cert_type = "LEAF",
            delegate_key_alg = "HybridSpxPrehash",
            key_diversifier = [0] * 7,
            key_domain = "Dev",
            max_security_version = 5,
            min_security_version = 1,
            target_identifier = "OTB0",
            usage_constraint = CONST.DELEGATION.USAGE_CONSTRAINT_CAPABILITY_MASK,
        ),
    ]),
    "delegation_chain_spx": delegation_chain_spx([
        delegation_spx_entry(),
        delegation_spx_entry(),
    ]),
})

# Slot-B-only valid Tier-1 delegated manifest (for soft-fallback & neg_bad_slot).
manifest(d = {
    "name": "manifest_bl0_tier1_slot_b_only",
    "identifier": hex(CONST.OWNER),
    "version_major": "1",
    "version_minor": "0",
    "security_version": "1",
    "max_key_version": "1",
    "binding_value": _SHARED_BINDING_VALUE,
    "root_ecdsa_key": _OWNER_ROOT_PROD_ECDSA,
    "delegate_ecdsa_keys": [_BL0_LEAF_ECDSA],
    "issuer_ecdsa_keys": [_OWNER_ROOT_PROD_ECDSA],
    "delegation_chain": delegation_chain([
        delegation_cert(
            allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_B,
            cert_type = "LEAF",
            key_diversifier = [0] * 7,
            key_domain = "Prod",
            max_security_version = 5,
            min_security_version = 1,
            target_identifier = "OTB0",
            usage_constraint = CONST.DELEGATION.USAGE_CONSTRAINT_CAPABILITY_MASK,
        ),
    ]),
})

# Bit 11 (`allow_ownership_transfer = 0`): bits 12..14 = 1 -> 0x7000.
manifest(d = {
    "name": "manifest_bl0_tier1_bit11_denied",
    "identifier": hex(CONST.OWNER),
    "version_major": "1",
    "version_minor": "0",
    "security_version": "1",
    "max_key_version": "1",
    "binding_value": _SHARED_BINDING_VALUE,
    "root_ecdsa_key": _OWNER_ROOT_PROD_ECDSA,
    "delegate_ecdsa_keys": [_BL0_LEAF_ECDSA],
    "issuer_ecdsa_keys": [_OWNER_ROOT_PROD_ECDSA],
    "delegation_chain": delegation_chain([
        delegation_cert(
            allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_BOTH,
            cert_type = "LEAF",
            key_diversifier = [0] * 7,
            key_domain = "Prod",
            max_security_version = 5,
            min_security_version = 1,
            target_identifier = "OTB0",
            usage_constraint = 0x7000,
        ),
    ]),
})

# Bit 14 (`allow_secver_ratchet = 0`): bits 11..13 = 1 -> 0x3800; manifest
# security_version = 4 so requesting min_bl0_sec_ver = 2 would succeed if
# Bit 14 were allowed.
manifest(d = {
    "name": "manifest_bl0_tier1_bit14_denied",
    "identifier": hex(CONST.OWNER),
    "version_major": "1",
    "version_minor": "0",
    "security_version": "4",
    "max_key_version": "1",
    "binding_value": _SHARED_BINDING_VALUE,
    "root_ecdsa_key": _OWNER_ROOT_PROD_ECDSA,
    "delegate_ecdsa_keys": [_BL0_LEAF_ECDSA],
    "issuer_ecdsa_keys": [_OWNER_ROOT_PROD_ECDSA],
    "delegation_chain": delegation_chain([
        delegation_cert(
            allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_BOTH,
            cert_type = "LEAF",
            key_diversifier = [0] * 7,
            key_domain = "Prod",
            max_security_version = 5,
            min_security_version = 1,
            target_identifier = "OTB0",
            usage_constraint = 0x3800,
        ),
    ]),
})

# ---------------------------------------------------------------------------
# Showstopper: Mask ROM Tier-2 Delegated ROM_EXT (`ROM -> ROM_EXT -> BL0`)
# ---------------------------------------------------------------------------

filegroup(
    name = "rom_ext_delegation_unsigned_bin",
    testonly = True,
    srcs = [_ROM_EXT_DELEGATION],
    output_group = "fpga_cw340_binary",
)

manifest(d = {
    "name": "manifest_rom_ext_tier2_delegated",
    "identifier": hex(CONST.ROM_EXT),
    "version_major": ROM_EXT_VERSION.MAJOR,
    "version_minor": ROM_EXT_VERSION.MINOR,
    "security_version": ROM_EXT_VERSION.SECURITY,
    "root_ecdsa_key": _ROM_ROOT_ECDSA,
    "delegate_ecdsa_keys": [
        _ROM_INTERM_ECDSA,
        _ROM_LEAF_ECDSA,
    ],
    "issuer_ecdsa_keys": [
        _ROM_ROOT_ECDSA,
        _ROM_INTERM_ECDSA,
    ],
    "delegation_chain": delegation_chain([
        delegation_cert(
            allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_BOTH,
            cert_type = "INTR",
            key_diversifier = [0] * 7,
            key_domain = "Prod",
            max_security_version = 10,
            min_security_version = 0,
            target_identifier = "OTRE",
            usage_constraint = CONST.DELEGATION.USAGE_CONSTRAINT_CAPABILITY_MASK,
        ),
        delegation_cert(
            allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_A,
            cert_type = "LEAF",
            key_diversifier = [0] * 7,
            key_domain = "Prod",
            max_security_version = 5,
            min_security_version = 0,
            target_identifier = "OTRE",
            usage_constraint = CONST.DELEGATION.USAGE_CONSTRAINT_CAPABILITY_MASK,
        ),
    ]),
})

sign_bin(
    name = "rom_ext_tier2_delegated_signed_bin",
    testonly = True,
    bin = ":rom_ext_delegation_unsigned_bin",
    ecdsa_key = _ROM_LEAF_ECDSA,
    issuer_ecdsa_keys = [
        _ROM_ROOT_ECDSA,
        _ROM_INTERM_ECDSA,
    ],
    manifest = ":manifest_rom_ext_tier2_delegated",
    root_ecdsa_key = _ROM_ROOT_ECDSA,
)

# ---------------------------------------------------------------------------
# Positive CW340 FPGA E2E Tests (9 Tests)
# ---------------------------------------------------------------------------

opentitan_test(
    name = "bl0_direct_boot_baseline",
    srcs = ["rom_ext_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_ROM_DELEGATION_DEPTH=0u",
        "EXPECTED_BL0_SLOT=kBootSlotA",
        "CHECK_KEYMGR_CDI1=1",
        "CHECK_DEBUG_LOCKED=0",
        "BOOT_SVC_DENIAL_MODE=0",
    ],
    ecdsa_key = _OWNER_ROOT_PROD_ECDSA,
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
    },
    fpga = fpga_params(
        otp = _OTP_DELEGATION,
        rom_ext = _ROM_EXT_DELEGATION,
        testopt_clear_before_test = "True",
    ),
    manifest = ":manifest_bl0_direct_baseline",
    deps = _COMMON_DEPS,
)

opentitan_test(
    name = "bl0_tier1_ecdsa_prod",
    srcs = ["rom_ext_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_ROM_DELEGATION_DEPTH=0u",
        "EXPECTED_BL0_SLOT=kBootSlotA",
        "CHECK_KEYMGR_CDI1=1",
        "CHECK_DEBUG_LOCKED=0",
        "BOOT_SVC_DENIAL_MODE=0",
    ],
    ecdsa_key = _BL0_LEAF_ECDSA,
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
    },
    fpga = fpga_params(
        otp = _OTP_DELEGATION,
        rom_ext = _ROM_EXT_DELEGATION,
        testopt_clear_before_test = "True",
    ),
    manifest = ":manifest_bl0_tier1_prod",
    deps = _COMMON_DEPS,
)

opentitan_test(
    name = "bl0_tier2_ecdsa_dev",
    srcs = ["rom_ext_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_ROM_DELEGATION_DEPTH=0u",
        "EXPECTED_BL0_SLOT=kBootSlotA",
        "CHECK_KEYMGR_CDI1=1",
        "CHECK_DEBUG_LOCKED=1",
        "BOOT_SVC_DENIAL_MODE=0",
    ],
    ecdsa_key = _BL0_LEAF_ECDSA,
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
    },
    fpga = fpga_params(
        otp = _OTP_DELEGATION,
        rom_ext = _ROM_EXT_DELEGATION,
        testopt_clear_before_test = "True",
    ),
    manifest = ":manifest_bl0_tier2_dev_no_debug_no_attest",
    deps = _COMMON_DEPS,
)

opentitan_test(
    name = "bl0_tier1_hybrid_spx_pure",
    srcs = ["rom_ext_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_ROM_DELEGATION_DEPTH=0u",
        "EXPECTED_BL0_SLOT=kBootSlotA",
        "CHECK_KEYMGR_CDI1=1",
        "CHECK_DEBUG_LOCKED=0",
        "BOOT_SVC_DENIAL_MODE=0",
    ],
    ecdsa_key = _BL0_LEAF_ECDSA,
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
    },
    fpga = fpga_params(
        otp = _OTP_DELEGATION,
        rom_ext = _ROM_EXT_DELEGATION,
        testopt_clear_before_test = "True",
    ),
    manifest = ":manifest_bl0_tier1_hybrid_spx_pure",
    spx_key = _BL0_LEAF_SPX_PURE,
    deps = _COMMON_DEPS,
)

opentitan_test(
    name = "bl0_tier2_hybrid_spx_prehash",
    srcs = ["rom_ext_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_ROM_DELEGATION_DEPTH=0u",
        "EXPECTED_BL0_SLOT=kBootSlotA",
        "CHECK_KEYMGR_CDI1=1",
        "CHECK_DEBUG_LOCKED=0",
        "BOOT_SVC_DENIAL_MODE=0",
    ],
    ecdsa_key = _BL0_PREHASH_LEAF_ECDSA,
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
    },
    fpga = fpga_params(
        otp = _OTP_DELEGATION,
        rom_ext = _ROM_EXT_DELEGATION,
        testopt_clear_before_test = "True",
    ),
    manifest = ":manifest_bl0_tier2_hybrid_spx_prehash",
    spx_key = _BL0_PREHASH_LEAF_SPX,
    deps = _COMMON_DEPS,
)

opentitan_test(
    name = "bl0_bit11_ownership_transfer_denied",
    srcs = ["rom_ext_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_ROM_DELEGATION_DEPTH=0u",
        "EXPECTED_BL0_SLOT=kBootSlotA",
        "CHECK_KEYMGR_CDI1=1",
        "CHECK_DEBUG_LOCKED=0",
        "BOOT_SVC_DENIAL_MODE=1",
    ],
    ecdsa_key = _BL0_LEAF_ECDSA,
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
    },
    fpga = fpga_params(
        otp = _OTP_DELEGATION,
        rom_ext = _ROM_EXT_DELEGATION,
        testopt_clear_before_test = "True",
    ),
    manifest = ":manifest_bl0_tier1_bit11_denied",
    deps = _COMMON_DEPS,
)

opentitan_test(
    name = "bl0_bit14_secver_ratchet_denied",
    srcs = ["rom_ext_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_ROM_DELEGATION_DEPTH=0u",
        "EXPECTED_BL0_SLOT=kBootSlotA",
        "CHECK_KEYMGR_CDI1=1",
        "CHECK_DEBUG_LOCKED=0",
        "BOOT_SVC_DENIAL_MODE=2",
    ],
    ecdsa_key = _BL0_LEAF_ECDSA,
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
    },
    fpga = fpga_params(
        otp = _OTP_DELEGATION,
        rom_ext = _ROM_EXT_DELEGATION,
        testopt_clear_before_test = "True",
    ),
    manifest = ":manifest_bl0_tier1_bit14_denied",
    deps = _COMMON_DEPS,
)

# Showstopper full 2-stage test:
# Mask ROM verifies Tier-2 delegated ROM_EXT (`rom_ext_tier2_delegated_signed_bin`,
# `~62.2 KiB < 64 KiB`), which then verifies Tier-2 delegated BL0 (with Bit 12
# RV_DM lock & Bit 13 KeyMgr isolation).
opentitan_test(
    name = "full_two_stage_rom_and_rom_ext_delegation",
    srcs = ["rom_ext_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_ROM_DELEGATION_DEPTH=2u",
        "EXPECTED_BL0_SLOT=kBootSlotA",
        "CHECK_KEYMGR_CDI1=1",
        "CHECK_DEBUG_LOCKED=1",
        "BOOT_SVC_DENIAL_MODE=0",
    ],
    ecdsa_key = _BL0_LEAF_ECDSA,
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
    },
    fpga = fpga_params(
        assemble = "{romext_tier2}@{rom_ext_slot_a} {firmware}@{owner_slot_a}",
        binaries = {
            ":rom_ext_tier2_delegated_signed_bin": "romext_tier2",
        },
        testopt_clear_before_test = "True",
    ),
    manifest = ":manifest_bl0_tier2_dev_no_debug_no_attest",
    deps = _COMMON_DEPS,
)

# ---------------------------------------------------------------------------
# Signed BL0 Binaries Used for Dual-Slot & Negative Mutation Tests
# ---------------------------------------------------------------------------

opentitan_binary(
    name = "bin_bl0_tier1_prod_slot_a",
    testonly = True,
    srcs = ["rom_ext_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_ROM_DELEGATION_DEPTH=0u",
        "EXPECTED_BL0_SLOT=kBootSlotA",
        "CHECK_KEYMGR_CDI1=0",
        "CHECK_DEBUG_LOCKED=0",
        "BOOT_SVC_DENIAL_MODE=0",
    ],
    ecdsa_key = _BL0_LEAF_ECDSA,
    exec_env = [
        "//hw/top_earlgrey:fpga_cw340_rom_ext",
    ],
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_owner_slot_a",
    manifest = ":manifest_bl0_tier1_prod",
    deps = _COMMON_DEPS,
)

filegroup(
    name = "bin_bl0_tier1_prod_slot_a_signed_bin",
    testonly = True,
    srcs = [":bin_bl0_tier1_prod_slot_a"],
    output_group = "fpga_cw340_rom_ext_signed_bin",
)

opentitan_binary(
    name = "bin_bl0_tier2_dev_slot_a",
    testonly = True,
    srcs = ["rom_ext_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_ROM_DELEGATION_DEPTH=0u",
        "EXPECTED_BL0_SLOT=kBootSlotA",
        "CHECK_KEYMGR_CDI1=0",
        "CHECK_DEBUG_LOCKED=0",
        "BOOT_SVC_DENIAL_MODE=0",
    ],
    ecdsa_key = _BL0_LEAF_ECDSA,
    exec_env = [
        "//hw/top_earlgrey:fpga_cw340_rom_ext",
    ],
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_owner_slot_a",
    manifest = ":manifest_bl0_tier2_dev_no_debug_no_attest",
    deps = _COMMON_DEPS,
)

filegroup(
    name = "bin_bl0_tier2_dev_slot_a_signed_bin",
    testonly = True,
    srcs = [":bin_bl0_tier2_dev_slot_a"],
    output_group = "fpga_cw340_rom_ext_signed_bin",
)

opentitan_binary(
    name = "bin_bl0_tier1_slot_b_only_for_slot_a",
    testonly = True,
    srcs = ["rom_ext_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_ROM_DELEGATION_DEPTH=0u",
        "EXPECTED_BL0_SLOT=kBootSlotA",
        "CHECK_KEYMGR_CDI1=0",
        "CHECK_DEBUG_LOCKED=0",
        "BOOT_SVC_DENIAL_MODE=0",
    ],
    ecdsa_key = _BL0_LEAF_ECDSA,
    exec_env = [
        "//hw/top_earlgrey:fpga_cw340_rom_ext",
    ],
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_owner_slot_a",
    manifest = ":manifest_bl0_tier1_slot_b_only",
    deps = _COMMON_DEPS,
)

opentitan_binary(
    name = "bin_bl0_tier1_slot_b_valid",
    testonly = True,
    srcs = ["rom_ext_delegation_e2e_test.c"],
    defines = [
        "EXPECTED_ROM_EXT_SLOT=kBootSlotA",
        "EXPECTED_ROM_DELEGATION_DEPTH=0u",
        "EXPECTED_BL0_SLOT=kBootSlotB",
        "CHECK_KEYMGR_CDI1=1",
        "CHECK_DEBUG_LOCKED=0",
        "BOOT_SVC_DENIAL_MODE=0",
    ],
    ecdsa_key = _BL0_LEAF_ECDSA,
    exec_env = [
        "//hw/top_earlgrey:fpga_cw340_rom_ext",
    ],
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_owner_slot_b",
    manifest = ":manifest_bl0_tier1_slot_b_only",
    deps = _COMMON_DEPS,
)

# Soft-error fallback test: Slot A (primary) fails with SOFT
# `kErrorDelegationBadSlot` (`allowed_slots == 0x2`), and ROM_EXT cleanly
# falls back to Slot B (`PASS!`).
opentitan_test(
    name = "bl0_slot_b_soft_fallback",
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
    },
    fpga = fpga_params(
        assemble = "{rom_ext}@{rom_ext_slot_a} {slot_a}@{owner_slot_a} {slot_b}@{owner_slot_b}",
        binaries = {
            ":bin_bl0_tier1_slot_b_only_for_slot_a": "slot_a",
            ":bin_bl0_tier1_slot_b_valid": "slot_b",
        },
        exit_failure = DEFAULT_TEST_FAILURE_MSG,
        exit_success = DEFAULT_TEST_SUCCESS_MSG,
        otp = _OTP_DELEGATION,
        rom_ext = _ROM_EXT_DELEGATION,
        testopt_clear_before_test = "True",
    ),
)

# ---------------------------------------------------------------------------
# Negative Exact-BFV Mutated Artifacts & CW340 FPGA E2E Tests (10 Tests)
# ---------------------------------------------------------------------------

mutate_bl0_delegated_image(
    name = "img_neg_bl0_bad_cert_type",
    src = ":bin_bl0_tier1_prod_slot_a_signed_bin",
    issuer0_key = _OWNER_ROOT_PROD_ECDSA,
    leaf_key = _BL0_LEAF_ECDSA,
    set_cert_type = ["0:{}".format(hex(CONST.DELEGATION.CERT_TYPE_INTERMEDIATE))],
)

mutate_bl0_delegated_image(
    name = "img_neg_bl0_bad_policy_subsetting",
    src = ":bin_bl0_tier2_dev_slot_a_signed_bin",
    issuer0_key = _OWNER_ROOT_PROD_ECDSA,
    issuer1_key = _BL0_INTERM_ECDSA,
    leaf_key = _BL0_LEAF_ECDSA,
    # Tier-1 parent has max_security_version=10; widen Tier-2 child to 20.
    set_max_secver = ["1:20"],
)

mutate_bl0_delegated_image(
    name = "img_neg_bl0_bad_identifier",
    src = ":bin_bl0_tier1_prod_slot_a_signed_bin",
    issuer0_key = _OWNER_ROOT_PROD_ECDSA,
    leaf_key = _BL0_LEAF_ECDSA,
    # Wrong stage target_identifier ('OTRE' instead of 'OTB0').
    set_target_id = ["0:{}".format(hex(CONST.ROM_EXT))],
)

mutate_bl0_delegated_image(
    name = "img_neg_bl0_bad_version",
    src = ":bin_bl0_tier1_prod_slot_a_signed_bin",
    issuer0_key = _OWNER_ROOT_PROD_ECDSA,
    leaf_key = _BL0_LEAF_ECDSA,
    # Leaf cert ceiling is 5; set manifest.security_version to 6.
    set_manifest_secver = "6",
)

mutate_bl0_delegated_image(
    name = "img_neg_bl0_bad_constraint_unrevocable",
    src = ":bin_bl0_tier1_prod_slot_a_signed_bin",
    issuer0_key = _OWNER_ROOT_PROD_ECDSA,
    leaf_key = _BL0_LEAF_ECDSA,
    set_max_secver = ["0:0xffffffff"],
)

mutate_bl0_delegated_image(
    name = "img_neg_bl0_bad_cert_signature",
    src = ":bin_bl0_tier1_prod_slot_a_signed_bin",
    corrupt_cert_sig = 0,
    issuer0_key = _OWNER_ROOT_PROD_ECDSA,
    leaf_key = _BL0_LEAF_ECDSA,
)

mutate_bl0_delegated_image(
    name = "img_neg_bl0_empty_cert_signature",
    src = ":bin_bl0_tier1_prod_slot_a_signed_bin",
    issuer0_key = _OWNER_ROOT_PROD_ECDSA,
    leaf_key = _BL0_LEAF_ECDSA,
    zero_cert_sig = 0,
)

_SINGLE_SLOT_NEG_TESTS = [
    {
        "name": "neg_bl0_bad_cert_type",
        "bin": ":img_neg_bl0_bad_cert_type",
        "rom_ext": _ROM_EXT_DELEGATION,
        "bfv": CONST.BFV.DELEGATION.BAD_CERT_TYPE,
    },
    {
        "name": "neg_bl0_bad_policy_subsetting",
        "bin": ":img_neg_bl0_bad_policy_subsetting",
        "rom_ext": _ROM_EXT_DELEGATION,
        "bfv": CONST.BFV.DELEGATION.BAD_POLICY_SUBSETTING,
    },
    {
        "name": "neg_bl0_bad_identifier",
        "bin": ":img_neg_bl0_bad_identifier",
        "rom_ext": _ROM_EXT_DELEGATION,
        "bfv": CONST.BFV.DELEGATION.BAD_IDENTIFIER,
    },
    {
        "name": "neg_bl0_bad_version",
        "bin": ":img_neg_bl0_bad_version",
        "rom_ext": _ROM_EXT_DELEGATION,
        "bfv": CONST.BFV.DELEGATION.BAD_VERSION,
    },
    {
        "name": "neg_bl0_bad_slot",
        "bin": ":bin_bl0_tier1_slot_b_only_for_slot_a",
        "rom_ext": _ROM_EXT_DELEGATION,
        "bfv": CONST.BFV.DELEGATION.BAD_SLOT,
    },
    {
        "name": "neg_bl0_bad_constraint_unrevocable",
        "bin": ":img_neg_bl0_bad_constraint_unrevocable",
        "rom_ext": _ROM_EXT_DELEGATION,
        "bfv": CONST.BFV.DELEGATION.BAD_CONSTRAINT,
    },
    {
        "name": "neg_bl0_bad_cert_signature",
        "bin": ":img_neg_bl0_bad_cert_signature",
        "rom_ext": _ROM_EXT_DELEGATION,
        "bfv": CONST.BFV.DELEGATION.BAD_SIGNATURE,
    },
    {
        "name": "neg_bl0_empty_cert_signature_rejected",
        "bin": ":img_neg_bl0_empty_cert_signature",
        "rom_ext": _ROM_EXT_DELEGATION,
        "bfv": CONST.BFV.DELEGATION.BAD_SIGNATURE,
    },
    {
        "name": "neg_bl0_disabled_rom_ext_rejects_delegated",
        "bin": ":bin_bl0_tier1_prod_slot_a",
        "rom_ext": _ROM_EXT_DISABLED,
        # With OT_ROM_EXT_DELEGATION_ENABLE=0, DLGC is ignored; manifest.pub_key
        # holds Tier-0 Root (`app_prod_0`) while manifest.ecdsa_signature is
        # signed by Leaf (`rom/dev_key_0`), failing Direct Boot signature check.
        "bfv": CONST.BFV.SIGVERIFY.BAD_ECDSA_SIGNATURE,
    },
]

[
    opentitan_test(
        name = t["name"],
        exec_env = {
            "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
        },
        fpga = fpga_params(
            assemble = "{rom_ext}@{rom_ext_slot_a} {slot_a}@{owner_slot_a}",
            binaries = {
                t["bin"]: "slot_a",
            },
            exit_failure = "PASS|FAIL|FAULT|BFV:.{8}",
            exit_success = "BFV:{}".format(hex_digits(t["bfv"])),
            rom_ext = t["rom_ext"],
            testopt_clear_before_test = "True",
        ),
    )
    for t in _SINGLE_SLOT_NEG_TESTS
]

# Hard-error no-fallback test (Base RFC Section 4.3.5): Slot A has Tier-2
# `BadPolicySubsetting` (HARD error `BFV:03444c03`) and Slot B has a valid
# signed delegated BL0. ROM_EXT MUST halt immediately with `BFV:03444c03`
# without ever attempting Slot B.
opentitan_test(
    name = "neg_bl0_hard_fail_no_fallback",
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
    },
    fpga = fpga_params(
        assemble = "{rom_ext}@{rom_ext_slot_a} {slot_a}@{owner_slot_a} {slot_b}@{owner_slot_b}",
        binaries = {
            ":img_neg_bl0_bad_policy_subsetting": "slot_a",
            ":bin_bl0_tier1_slot_b_valid": "slot_b",
        },
        exit_failure = "PASS|FAIL|FAULT|BFV:.{8}",
        exit_success = "BFV:{}".format(
            hex_digits(CONST.BFV.DELEGATION.BAD_POLICY_SUBSETTING),
        ),
        rom_ext = _ROM_EXT_DELEGATION,
        testopt_clear_before_test = "True",
    ),
)

test_suite(
    name = "rom_ext_delegation_e2e_suite",
    tests = [
        ":bl0_bit11_ownership_transfer_denied",
        ":bl0_bit14_secver_ratchet_denied",
        ":bl0_direct_boot_baseline",
        ":bl0_slot_b_soft_fallback",
        ":bl0_tier1_ecdsa_prod",
        ":bl0_tier1_hybrid_spx_pure",
        ":bl0_tier2_ecdsa_dev",
        ":bl0_tier2_hybrid_spx_prehash",
        ":full_two_stage_rom_and_rom_ext_delegation",
        ":neg_bl0_hard_fail_no_fallback",
    ] + [":" + t["name"] for t in _SINGLE_SLOT_NEG_TESTS],
)
