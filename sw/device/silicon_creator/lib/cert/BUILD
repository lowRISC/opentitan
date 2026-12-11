# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load(
    "@bazel_skylib//lib:dicts.bzl",
    "dicts",
)
load("//hw/top:defs.bzl", "opentitan_require_top")
load(
    "//rules:certificates.bzl",
    "certificate_template",
)
load(
    "//rules/opentitan:defs.bzl",
    "EARLGREY_TEST_ENVS",
    "fpga_params",
    "opentitan_test",
    "verilator_params",
)

package(default_visibility = ["//visibility:public"])

certificate_template(
    name = "generic_template",
    template = "//sw/host/ot_certs:generic_cert",
)

certificate_template(
    name = "example_template",
    template = "//sw/host/ot_certs:example_cert",
)

certificate_template(
    name = "uds_template",
    template = "uds.hjson",
)

certificate_template(
    name = "cdi_0_template",
    template = "cdi_0.hjson",
)

certificate_template(
    name = "cdi_0_mldsa87_template",
    template = "cdi_0_mldsa87.hjson",
)

certificate_template(
    name = "cdi_1_template",
    template = "cdi_1.hjson",
)

certificate_template(
    name = "cdi_1_mldsa87_template",
    template = "cdi_1_mldsa87.hjson",
)

certificate_template(
    name = "cwt_cose_key_template",
    cert_format = "cwt",
    template = "cwt_cose_key.hjson",
)

certificate_template(
    name = "cwt_dice_chain_entry_payload_template",
    cert_format = "cwt",
    template = "cwt_dice_chain_entry_payload.hjson",
)

certificate_template(
    name = "cwt_dice_chain_entry_input_template",
    cert_format = "cwt",
    template = "cwt_dice_chain_entry_input.hjson",
)

certificate_template(
    name = "cwt_dice_chain_entry_template",
    cert_format = "cwt",
    template = "cwt_dice_chain_entry.hjson",
)

certificate_template(
    name = "tpm_ek_template",
    template = "tpm_ek.hjson",
)

cc_library(
    name = "asn1",
    srcs = ["asn1.c"],
    hdrs = ["asn1.h"],
    deps = [
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/base:status",
    ],
)

cc_test(
    name = "asn1_unittest",
    srcs = ["asn1_unittest.cc"],
    deps = [
        ":asn1",
        "@googletest//:gtest_main",
    ],
)

cc_library(
    name = "template",
    srcs = ["template.c"],
    hdrs = ["template.h"],
    deps = [
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/base:status",
    ],
)

cc_library(
    name = "cert",
    srcs = ["cert.c"],
    hdrs = ["cert.h"],
    deps = [
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:memory",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib/drivers:hmac",
    ],
)

cc_test(
    name = "cert_unittest",
    srcs = ["cert_unittest.cc"],
    deps = [
        ":cert",
        "//sw/device/lib/base:hardened",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/testing:rom_test",
        "@googletest//:gtest_main",
    ],
)

cc_library(
    name = "dice_api",
    hdrs = ["dice.h"],
    deps = [
        ":cert",
        "//sw/device/silicon_creator/lib:attestation",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/drivers:keymgr_dpe",
        "//sw/device/silicon_creator/lib/sigverify:ecdsa_p256_key",
        "//sw/device/silicon_creator/manuf/base:perso_tlv_data",
    ],
)

cc_library(
    name = "dice",
    srcs = ["dice.c"],
    deps = [
        ":cert",
        ":dice_api",
        ":template",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/base:status",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/silicon_creator/lib:attestation",
        "//sw/device/silicon_creator/lib:otbn_boot_services",
        "//sw/device/silicon_creator/lib/base:util",
        "//sw/device/silicon_creator/lib/cert:cdi_0_template_library",
        "//sw/device/silicon_creator/lib/cert:cdi_1_template_library",
        "//sw/device/silicon_creator/lib/cert:dice_keys",
        "//sw/device/silicon_creator/lib/cert:uds_template_library",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/drivers:keymgr_dpe",
        "//sw/device/silicon_creator/lib/drivers:lifecycle",
        "//sw/device/silicon_creator/lib/ownership:datatypes",
        "//sw/device/silicon_creator/lib/sigverify:ecdsa_p256_key",
        "//sw/device/silicon_creator/manuf/base:perso_tlv_data",
        "//sw/device/silicon_creator/manuf/lib:nvm_info_field",
    ],
)

cc_library(
    name = "cbor",
    srcs = ["cbor.c"],
    hdrs = ["cbor.h"],
    deps = [
        "//sw/device/lib/base:status",
    ],
)

cc_library(
    name = "cwt_template",
    deps = [
        ":cbor",
        ":cwt_cose_key_template_library",
        ":cwt_dice_chain_entry_input_template_library",
        ":cwt_dice_chain_entry_payload_template_library",
        ":cwt_dice_chain_entry_template_library",
        "//sw/device/lib/base:status",
    ],
)

cc_library(
    name = "dice_cwt",
    srcs = ["dice_cwt.c"],
    deps = [
        ":cbor",
        ":cert",
        ":cwt_template",
        ":dice_api",
        "//hw/top:otp_ctrl_c_regs",
        "//hw/top/dt",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:status",
        "//sw/device/silicon_creator/lib:attestation",
        "//sw/device/silicon_creator/lib:otbn_boot_services",
        "//sw/device/silicon_creator/lib/base:util",
        "//sw/device/silicon_creator/lib/cert:dice_keys",
        "//sw/device/silicon_creator/lib/drivers:keymgr_dpe",
        "//sw/device/silicon_creator/lib/drivers:lifecycle",
        "//sw/device/silicon_creator/lib/ownership:datatypes",
        "//sw/device/silicon_creator/manuf/base:perso_tlv_data",
        "@open-dice//:cbor_reader_writer",
    ],
)

opentitan_test(
    name = "dice_cwt_functest",
    srcs = ["dice_cwt_functest.c"],
    exec_env = {
        "//hw/top_earlgrey:fpga_cw340_rom_ext": None,
    },
    deps = [
        ":dice_cwt",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/sigverify:ecdsa_p256_key",
        "//sw/device/silicon_creator/manuf/base:perso_tlv_data",
    ],
)

cc_library(
    name = "dice_mldsa87_keys",
    srcs = ["dice_mldsa87_keys.c"],
    hdrs = ["dice_keys.h"],
    deps = [
        "//sw/device/silicon_creator/lib/drivers:keymgr_dpe",
    ],
)

cc_library(
    name = "dice_keys",
    srcs = ["dice_keys.c"],
    hdrs = ["dice_keys.h"],
    deps = [
        ":dice_mldsa87_keys",
        "//hw/top:keymgr_dpe_c_regs",
        "//sw/device/lib/base:hardened",
        "//sw/device/silicon_creator/lib/drivers:keymgr_dpe",
        "//sw/device/silicon_creator/manuf/lib:nvm_info_field",
    ],
)

cc_library(
    name = "tpm",
    srcs = ["tpm.c"],
    hdrs = ["tpm.h"],
    deps = [
        ":cert",
        ":template",
        "//sw/device/lib/base:status",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/silicon_creator/lib/cert:tpm_ek_template_library",
        "//sw/device/silicon_creator/lib/drivers:keymgr_dpe",
        "//sw/device/silicon_creator/lib/sigverify:ecdsa_p256_key",
        "//sw/device/silicon_creator/manuf/lib:nvm_info_field",
    ],
)

cc_library(
    name = "dice_chain_api",
    hdrs = ["dice_chain.h"],
    deps = [
        "//sw/device/lib/base:macros",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib:keymgr_dpe_binding",
        "//sw/device/silicon_creator/lib:manifest",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/ownership:datatypes",
    ],
)

cc_library(
    name = "dice_chain",
    srcs = ["dice_chain.c"],
    deps = [
        ":dice_chain_api",
        "//hw/top:keymgr_dpe_c_regs",
        "//hw/top:otp_ctrl_c_regs",
        "//hw/top/dt",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/crypto/drivers:entropy",
        "//sw/device/silicon_creator/lib:dbg_print",
        "//sw/device/silicon_creator/lib:keymgr_dpe_binding",
        "//sw/device/silicon_creator/lib:manifest",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib:otbn_boot_services",
        "//sw/device/silicon_creator/lib/base:boot_measurements",
        "//sw/device/silicon_creator/lib/base:sec_mmio",
        "//sw/device/silicon_creator/lib/base:static_dice_cdi_0",
        "//sw/device/silicon_creator/lib/base:util",
        "//sw/device/silicon_creator/lib/cert:dice_api",
        "//sw/device/silicon_creator/lib/cert:dice_keys",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/drivers:keymgr_dpe",
        "//sw/device/silicon_creator/lib/drivers:kmac",
        "//sw/device/silicon_creator/lib/ownership:datatypes",
        "//sw/device/silicon_creator/manuf/base:perso_tlv_data",
    ],
)

cc_library(
    name = "dice_storage_rram",
    srcs = ["dice_storage_rram.c"],
    hdrs = ["dice_storage_rram.h"],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        ":cert",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib/drivers:hmac",
    ],
)

cc_test(
    name = "dice_storage_rram_unittest",
    srcs = ["dice_storage_rram_unittest.cc"],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        ":dice_storage_rram",
        "//sw/device/lib/base:hardened",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/drivers:rram_ctrl",
        "//sw/device/silicon_creator/testing:rom_test",
        "@googletest//:gtest_main",
    ],
)

cc_library(
    name = "dice_mldsa87_x509",
    srcs = [
        "dice_chain_mldsa87.c",
        "dice_mldsa87_x509.c",
    ],
    hdrs = ["dice_mldsa87_x509.h"],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        ":cdi_0_mldsa87_template_library",
        ":cdi_1_mldsa87_template_library",
        ":cert",
        ":dice_chain_api",
        ":dice_mldsa87_keys",
        ":dice_storage_rram",
        ":otbn_mldsa_attest",
        ":template",
        "//hw/top:keymgr_dpe_c_regs",
        "//hw/top:otp_ctrl_c_regs",
        "//hw/top/dt",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/base:macros",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/crypto/drivers:entropy",
        "//sw/device/silicon_creator/lib:dbg_print",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib:keymgr_dpe_binding",
        "//sw/device/silicon_creator/lib:manifest",
        "//sw/device/silicon_creator/lib/base:imm_cdi0_handoff",
        "//sw/device/silicon_creator/lib/base:sec_mmio",
        "//sw/device/silicon_creator/lib/base:util",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/drivers:keymgr_dpe",
        "//sw/device/silicon_creator/lib/drivers:kmac",
        "//sw/device/silicon_creator/lib/drivers:lifecycle",
        "//sw/device/silicon_creator/lib/drivers:otbn",
        "//sw/device/silicon_creator/lib/drivers:watchdog",
        "//sw/device/silicon_creator/lib/ownership:datatypes",
        "//sw/device/silicon_creator/lib/sigverify:mldsa87_key",
    ],
)

cc_test(
    name = "dice_mldsa87_x509_unittest",
    srcs = ["dice_mldsa87_x509_unittest.cc"],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        ":dice_chain_api",
        ":dice_mldsa87_x509",
        "//hw/top:keymgr_dpe_c_regs",
        "//hw/top:otbn_c_regs",
        "//hw/top:otp_ctrl_c_regs",
        "//hw/top/dt",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/base:macros",
        "//sw/device/silicon_creator/lib:attestation_seed",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib/base:imm_cdi0_handoff",
        "//sw/device/silicon_creator/lib/base:sec_mmio",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/drivers:keymgr_dpe",
        "//sw/device/silicon_creator/lib/drivers:otbn",
        "//sw/device/silicon_creator/lib/drivers:rnd",
        "//sw/device/silicon_creator/lib/drivers:rram_ctrl",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_verify_otbn_app",
        "//sw/device/silicon_creator/testing:rom_test",
        "@googletest//:gtest_main",
    ],
)

cc_library(
    name = "otbn_mldsa_attest",
    srcs = ["otbn_mldsa_attest.c"],
    hdrs = ["otbn_mldsa_attest.h"],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        ":cert",
        "//hw/top:keymgr_dpe_c_regs",
        "//hw/top:otbn_c_regs",
        "//hw/top/dt",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/base:macros",
        "//sw/device/silicon_creator/lib:attestation",
        "//sw/device/silicon_creator/lib:attestation_seed",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib/base:sec_mmio",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/drivers:keymgr_dpe",
        "//sw/device/silicon_creator/lib/drivers:kmac",
        "//sw/device/silicon_creator/lib/drivers:otbn",
        "//sw/device/silicon_creator/lib/drivers:watchdog",
        "//sw/device/silicon_creator/lib/sigverify:mldsa87_key",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_mu",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_verify_otbn_app_api",
    ],
)

cc_test(
    name = "otbn_mldsa_attest_unittest",
    srcs = ["otbn_mldsa_attest_unittest.cc"],
    target_compatible_with = opentitan_require_top("earlgrey"),
    deps = [
        ":otbn_mldsa_attest",
        "//hw/top:aon_timer_c_regs",
        "//hw/top:keymgr_dpe_c_regs",
        "//hw/top:kmac_c_regs",
        "//hw/top:otbn_c_regs",
        "//hw/top/dt",
        "//sw/device/lib/base:abs_mmio",
        "//sw/device/lib/base:bitfield",
        "//sw/device/lib/base:crc32",
        "//sw/device/lib/base:hardened_memory",
        "//sw/device/lib/base:macros",
        "//sw/device/silicon_creator/lib:attestation",
        "//sw/device/silicon_creator/lib:attestation_seed",
        "//sw/device/silicon_creator/lib:error",
        "//sw/device/silicon_creator/lib/base:sec_mmio",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/drivers:rnd",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_verify_otbn_app",
        "//sw/device/silicon_creator/testing:rom_test",
        "@googletest//:gtest_main",
    ],
)

opentitan_test(
    name = "otbn_mldsa_attest_functest",
    srcs = ["otbn_mldsa_attest_functest.c"],
    broken = fpga_params(tags = ["broken"]),
    exec_env = dicts.add(
        EARLGREY_TEST_ENVS,
        {
            "//hw/top_earlgrey:fpga_cw340_sival": None,
            # Expects pre-ROM_EXT keymgr_dpe and unlocked AttestationKeySeeds.
            "//hw/top_earlgrey:fpga_cw340_sival_rom_ext": "broken",
        },
    ),
    verilator = verilator_params(tags = ["manual"]),
    deps = [
        ":otbn_mldsa_attest",
        "//hw/top:keymgr_dpe_c_regs",
        "//sw/device/lib/base:hardened",
        "//sw/device/lib/crypto/drivers:entropy",
        "//sw/device/lib/dif:keymgr_dpe",
        "//sw/device/lib/dif:kmac",
        "//sw/device/lib/testing:keymgr_dpe_testutils",
        "//sw/device/lib/testing:nvm_testutils",
        "//sw/device/lib/testing/test_framework:check",
        "//sw/device/lib/testing/test_framework:ottf_main",
        "//sw/device/silicon_creator/lib:attestation",
        "//sw/device/silicon_creator/lib/base:sec_mmio",
        "//sw/device/silicon_creator/lib/drivers:hmac",
        "//sw/device/silicon_creator/lib/sigverify:flash_exec",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_mu",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_verify_no_app",
        "//sw/device/silicon_creator/lib/sigverify:mldsa_verify_otbn_app",
        "//sw/device/silicon_creator/lib/sigverify:spx_verify_headers",
        "//sw/device/silicon_creator/manuf/lib:nvm_info_field",
    ],
)
