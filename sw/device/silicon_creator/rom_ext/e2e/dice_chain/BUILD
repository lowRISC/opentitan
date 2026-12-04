# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//rules:const.bzl", "CONST", "hex")
load("//rules:manifest.bzl", "manifest")
load("//rules/opentitan:cc.bzl", "opentitan_binary_assemble")
load(
    "//rules/opentitan:defs.bzl",
    "fpga_params",
    "opentitan_binary",
    "opentitan_test",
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

[
    opentitan_test(
        name = "no_refresh_{}_test".format(variation),
        srcs = ["no_refresh_test.c"],
        exec_env = {
            "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
        },
        fpga = fpga_params(
            exit_failure = "Rebooting[\\s\\S]*CDI_1 certificate not valid[\\s\\S]*Rebooted",
            exit_success = "Rebooted\r\n",
            rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_{}_slot_a".format(variation),
        ),
        deps = [
            "//sw/device/lib/base:status",
            "//sw/device/lib/runtime:log",
            "//sw/device/lib/testing/test_framework:check",
            "//sw/device/lib/testing/test_framework:ottf_main",
            "//sw/device/silicon_creator/lib/drivers:retention_sram",
            "//sw/device/silicon_creator/lib/drivers:rstmgr",
        ],
    )
    for variation in ROM_EXT_VARIATIONS.keys()
]

manifest({
    "name": "owner_manifest",
    "identifier": hex(CONST.OWNER),
    "visibility": ["//visibility:private"],
})

opentitan_binary(
    name = "mldsa_uds_shim",
    testonly = True,
    srcs = ["mldsa_uds_shim.c"],
    ecdsa_key = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
    exec_env = [
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys",
    ],
    mldsa_key = {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0"},
    deps = [
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:status",
        "//sw/device/lib/crypto/drivers:entropy",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/runtime:print",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_console",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib:attestation",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib/base:sec_mmio",
        "//sw/device/silicon_creator/lib/cert",
        "//sw/device/silicon_creator/lib/cert:dice_keys",
        "//sw/device/silicon_creator/lib/cert:otbn_mldsa_attest",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/drivers:keymgr_dpe",
        "//sw/device/silicon_creator/lib/drivers:watchdog",
        "//sw/device/silicon_creator/lib/sigverify:mldsa87_key",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_verify_otbn_app",
        "//sw/device/silicon_creator/manuf/lib:nvm_info_field",
    ],
)

opentitan_binary(
    name = "print_certs_sb_mldsa",
    testonly = True,
    srcs = ["//sw/device/silicon_creator/rom_ext/e2e/attestation:print_certs.c"],
    ecdsa_key = {"//sw/device/silicon_creator/lib/ownership/keys/fake:ecdsa_keyset": "app_prod_mldsa_0"},
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
    },
    linker_script = "//sw/device/lib/testing/test_framework:ottf_ld_silicon_owner_slot_a",
    manifest = ":owner_manifest",
    mldsa_key = {"//sw/device/silicon_creator/lib/ownership/keys/fake:mldsa_keyset": "app_prod_0"},
    deps = [
        "//sw/device/lib/base:status",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/runtime:print",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib/cert",
    ],
)

opentitan_binary_assemble(
    name = "mldsa_stage2_bundle",
    testonly = True,
    bins = {
        "//sw/device/silicon_creator/rom_ext:rom_ext_dice_x509_slot_a_sb_mldsa": SLOTS["a"],
        ":print_certs_sb_mldsa": OWNER_SLOTS["a"],
    },
    exec_env = [
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys",
    ],
)

opentitan_test(
    name = "mldsa_dice_full_chain_test",
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys": None,
    },
    fpga = fpga_params(
        timeout = "moderate",
        binaries = {
            ":mldsa_uds_shim": "firmware",
            ":mldsa_stage2_bundle": "stage2",
        },
        otp = "//sw/device/silicon_creator/rom_ext/e2e/verified_boot:otp_img_secret2_locked_mldsa_prod",
        test_cmd = """
            --stage2-firmware={stage2}
            --timeout=30s
        """,
        test_harness = "//sw/host/tests/attestation:attestation_test",
    ),
)

opentitan_binary(
    name = "modify_digest",
    testonly = True,
    srcs = ["modify_digest.c"],
    exec_env = [
        "//hw/top_earlgrey:fpga_cw340_rom_with_fake_keys",
    ],
    deps = [
        "//hw/top/dt",
        "//sw/device/lib/base:status",
        "//sw/device/lib/runtime:log",
        "//sw/device/lib/testing/test_framework:ottf_alerts",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib/drivers:hmac",
    ],
)

opentitan_test(
    name = "corrupted_digest_test",
    srcs = ["//sw/device/silicon_creator/rom_ext/e2e/verified_boot:boot_test"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
    },
    fpga = fpga_params(
        binaries = {
            ":modify_digest": "modify_digest",
        },
        # Deferred: targets legacy Perso-TLV kNvmInfoPageDiceCerts
        # rather than EmulRegionA raw-DER ML-DSA-87 DICE storage.
        tags = ["manual"],
        test_cmd = """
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
        """,
        testopt_bootstrap = "False",
    ),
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
            variation,
        ),
        srcs = ["debug_mode_test.c"],
        defines = testcase["defines"],
        ecdsa_key = testcase["key"],
        exec_env = {
            "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
        },
        fpga = fpga_params(
            rom_ext = "//sw/device/silicon_creator/rom_ext:rom_ext_{}_slot_a".format(variation),
            # Deferred: reads legacy Perso-TLV kNvmInfoPageDiceCerts
            # and hardcoded ECDSA X.509 offset instead of EmulRegionA ML-DSA-87 DER.
            tags = ["manual"],
        ),
        deps = [
            "//sw/device/lib/base:status",
            "//sw/device/lib/runtime:log",
            "//sw/device/lib/testing/test_framework:check",
            "//sw/device/lib/testing/test_framework:ottf_main",
            "//sw/device/silicon_creator/lib:nvm_ctrl",
            "//sw/device/silicon_creator/manuf/base:perso_tlv_data",
        ],
    )
    for testcase in DEBUG_MODE_TESTCASES
    for variation in ROM_EXT_VARIATIONS.keys()
]
