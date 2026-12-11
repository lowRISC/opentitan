# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@opentitan_signing_infra//signing:defs.bzl", "offline_signature_attach")
load("@rules_pkg//pkg:tar.bzl", "pkg_tar")
load("//rules:const.bzl", "CONST", "hex")
load("//rules:manifest.bzl", "manifest")
load("//rules:signing.bzl", "offline_presigning_artifacts")
load("//rules/opentitan:defs.bzl", "opentitan_binary")
load(
    "//sw/device/silicon_creator/rom_ext:defs.bzl",
    "ROM_EXT_VARIATIONS",
    "ROM_EXT_VERSION",
    "SLOTS",
    "secver_write_selection",
)

package(default_visibility = ["//visibility:public"])

manifest(d = {
    "name": "manifest_sival",
    "identifier": hex(CONST.ROM_EXT),
    "version_major": ROM_EXT_VERSION.MAJOR,
    "version_minor": ROM_EXT_VERSION.MINOR,
    "security_version": ROM_EXT_VERSION.SECURITY,
    "secver_write": secver_write_selection(),
    "visibility": ["//visibility:private"],
})

ROM_EXT_FEATURES = [
    "minsize",
    "use_lld",
]

# To test that the prod-signed SiVAL ROM_EXT boots on the FPGA, you need your FPGA
# to have the sival keys pre-programmed into OTP.
# You can manually program the FPGA in this way using OpenTitanTool:
#
# bazel build //third_party/openocd:openocd_bin //hw/top_earlgrey/data/otp/sival_skus:otp_img_prod_manuf_personalized
# bazel run //sw/host/opentitantool -- --interface=hyper340 fpga backdoor enter
# bazel run //sw/host/opentitantool -- --interface=hyper340 fpga backdoor \
#   --openocd=$(ci/scripts/target-location.sh //third_party/openocd:openocd_bin) batch \
#   --write ROM=$(ci/scripts/target-location.sh //sw/device/silicon_creator/rom:rom_fpga_cw340) \
#   --write OTP=$(ci/scripts/target-location.sh //hw/top_earlgrey/data/otp/sival_skus:otp_img_prod_manuf_personalized) \
#   --start
[
    opentitan_binary(
        name = "rom_ext_{}_fake_slot_{}".format(variation, slot),
        ecdsa_key = select({
            "//signing:test_keys": {},
            # TODO: Replace temporary ECDSA placeholder once sival ML-DSA-87
            # root keysets exist (Earl Grey ROM rejects ECDSA-only images).
            "//conditions:default": {"//hw/ip/otp_ctrl/data/earlgrey_skus/sival/keys:keyset": "sv00-earlgrey-a1-root-ecdsa-test-0"},
        }),
        exec_env = [
            "//hw/top_earlgrey:silicon_creator",
            "//hw/top_earlgrey:fpga_cw340",
        ],
        linker_script = "//sw/device/silicon_creator/rom_ext:ld_slot_{}".format(slot),
        # In order to prevent the linker from prematurely discarding symbols, we
        # need to give the CRT library last.
        linkopts = [
            "$(location //sw/device/silicon_creator/rom_ext:rom_ext_{})".format(variation),
            "$(location //sw/device/lib/crt)",
        ],
        manifest = ":manifest_sival",
        mldsa_key = select({
            "//signing:test_keys": {"//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_2"},
            "//conditions:default": {},
        }),
        spx_key = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_sha384_keyset": "prod_key_0"},
        transitive_features = ROM_EXT_FEATURES,
        deps = [
            # The sival_owner C library is included only in the "fake" ROM_EXT,
            # as it is typically used to test FPGA flows and the FPGA doesn't
            # retain ownership information across test runs.
            ":sival_owner",
            "//sw/device/lib/crt",
            "//sw/device/silicon_creator/lib:manifest_def",
            "//sw/device/silicon_creator/lib/rescue:rescue_xmodem",
            "//sw/device/silicon_creator/rom_ext:rom_ext_{}".format(variation),
            "//sw/device/silicon_creator/rom_ext/imm_section:main_section_{}_slot_{}".format(variation, slot),
        ],
    )
    for variation in ROM_EXT_VARIATIONS.keys()
    for slot in SLOTS
]

[
    opentitan_binary(
        name = "rom_ext_{}_prod_slot_{}".format(variation, slot),
        exec_env = [
            "//hw/top_earlgrey:silicon_creator",
            "//hw/top_earlgrey:fpga_cw340",
        ],
        linker_script = "//sw/device/silicon_creator/rom_ext:ld_slot_{}".format(slot),
        linkopts = [
            "$(location //sw/device/silicon_creator/rom_ext:rom_ext_{})".format(variation),
            "$(location //sw/device/lib/crt)",
        ],
        transitive_features = ROM_EXT_FEATURES,
        deps = [
            ":sival_owner",
            "//sw/device/lib/crt",
            "//sw/device/silicon_creator/lib:manifest_def",
            "//sw/device/silicon_creator/lib/rescue:rescue_xmodem",
            "//sw/device/silicon_creator/rom_ext:rom_ext_{}".format(variation),
            "//sw/device/silicon_creator/rom_ext/imm_section:main_section_{}_slot_{}".format(variation, slot),
        ],
    )
    for variation in ROM_EXT_VARIATIONS.keys()
    for slot in SLOTS
]

offline_presigning_artifacts(
    name = "presigning",
    testonly = True,
    srcs = [
        ":rom_ext_{}_prod_slot_{}".format(variation, slot)
        for variation in ROM_EXT_VARIATIONS.keys()
        for slot in SLOTS
    ],
    manifest = ":manifest_sival",
    mldsa_key = {
        "//sw/device/silicon_creator/rom/keys/fake/mldsa:mldsa_keyset": "prod_key_0",
    },
    tags = ["manual"],
)

pkg_tar(
    name = "digests",
    testonly = True,
    srcs = [":presigning"],
    mode = "0644",
    tags = ["manual"],
)

offline_signature_attach(
    name = "signed",
    testonly = True,
    srcs = [
        ":presigning",
    ],
    mldsa_signatures = [
        "//sw/device/silicon_creator/rom_ext/sival/signatures:mldsa_signatures",
    ],
    spx_signatures = [
        "//sw/device/silicon_creator/rom_ext/sival/signatures:spx_signatures",
    ],
    tags = [
        "manual",
        # This requires some signatures to be manually provided, so it should not be built in CI.
        "skip_build_in_ci",
    ],
)

cc_library(
    name = "sival_owner",
    srcs = ["sival_owner.c"],
    deps = [
        "//sw/device/silicon_creator/lib:boot_data",
        "//sw/device/silicon_creator/lib:nvm_ctrl",
        "//sw/device/silicon_creator/lib/ownership",
        "//sw/device/silicon_creator/lib/ownership:datatypes",
        "//sw/device/silicon_creator/lib/ownership:owner_block",
        "//sw/device/silicon_creator/rom_ext/sival/keys:includes",
    ],
    alwayslink = True,
)
