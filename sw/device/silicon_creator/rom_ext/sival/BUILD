# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@opentitan_signing_infra//signing:defs.bzl", "offline_signature_attach")
load("@rules_pkg//pkg:tar.bzl", "pkg_tar")
load("//rules:const.bzl", "CONST", "hex")
load("//rules:manifest.bzl", "manifest")
load("//rules:signing.bzl", "offline_presigning_artifacts")
load("//rules/coverage:view.bzl", "coverage_view_test")
load("//rules/opentitan:defs.bzl", "opentitan_binary")
load(
    "//sw/device/silicon_creator/rom_ext:defs.bzl",
    "ROM_EXT_VARIATIONS",
    "ROM_EXT_VERSION",
    "SLOTS",
    "secver_write_selection",
)
load("//rules:ownership.bzl", "bin2c", "owner_block_binary")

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

# To test that the prod-signed SiVAL ROM_EXT boots on the FPGA, you need a bitstream
# with the sival keys pre-programmed into OTP.
# You can manually create such a bitstream with:
#
# bazel build //hw/bitstream/universal:splice \
#   --//hw/bitstream/universal:env=//hw/top_earlgrey:fpga_hyper310_rom_ext \
#   --//hw/bitstream/universal:otp=//hw/ip/otp_ctrl/data/earlgrey_skus/sival:otp_img_prod_manuf_personalized
[
    opentitan_binary(
        name = "rom_ext_{}_fake_slot_{}".format(variation_name, slot),
        ecdsa_key = select({
            "//signing:test_keys": {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
            "//conditions:default": {"//hw/ip/otp_ctrl/data/earlgrey_skus/sival/keys:keyset": "sv00-earlgrey-a1-root-ecdsa-test-0"},
        }),
        exec_env = [
            "//hw/top_earlgrey:silicon_creator",
            "//hw/top_earlgrey:fpga_cw310",
            "//hw/top_earlgrey:fpga_cw340",
        ],
        extra_bazel_features = [
            "minsize",
            "use_lld",
        ],
        linker_script = "//sw/device/silicon_creator/rom_ext:ld_slot_{}".format(slot),
        # In order to prevent the linker from prematurely discarding symbols, we
        # need to give the CRT library last.
        linkopts = [
            "$(location //sw/device/silicon_creator/rom_ext:rom_ext_{})".format(variation_name),
            "$(location //sw/device/lib/crt)",
        ],
        manifest = ":manifest_sival",
        slot_spec = variation.slot_spec,
        deps = [
            # The sival_owner C library is included only in the "fake" ROM_EXT,
            # as it is typically used to test FPGA flows and the FPGA doesn't
            # retain ownership information across bitstream reloads.
            ":sival_owner",
            "//sw/device/lib/crt",
            "//sw/device/silicon_creator/lib:manifest_def",
            "//sw/device/silicon_creator/lib/ownership:isfb_null",
            "//sw/device/silicon_creator/lib/rescue:rescue_xmodem",
            "//sw/device/silicon_creator/rom_ext:rom_ext_{}".format(variation_name),
            "//sw/device/silicon_creator/rom_ext/imm_section:main_section_{}_slot_{}".format(variation_name, slot),
        ],
    )
    for variation_name, variation in ROM_EXT_VARIATIONS.items()
    for slot in SLOTS
]

[
    opentitan_binary(
        name = "rom_ext_{}_prod_slot_{}".format(variation_name, slot),
        exec_env = [
            "//hw/top_earlgrey:silicon_creator",
            "//hw/top_earlgrey:fpga_cw310",
            "//hw/top_earlgrey:fpga_cw340",
        ],
        extra_bazel_features = [
            "minsize",
            "use_lld",
        ],
        linker_script = "//sw/device/silicon_creator/rom_ext:ld_slot_{}".format(slot),
        linkopts = [
            "$(location //sw/device/silicon_creator/rom_ext:rom_ext_{})".format(variation_name),
            "$(location //sw/device/lib/crt)",
        ],
        slot_spec = variation.slot_spec,
        deps = [
            # The sival_owner C library is excluded from the real ROM_EXT,
            # as chips maintain their ownership configuration in flash.
            "//sw/device/lib/crt",
            "//sw/device/silicon_creator/lib:manifest_def",
            "//sw/device/silicon_creator/lib/ownership:isfb_null",
            "//sw/device/silicon_creator/lib/rescue:rescue_xmodem",
            "//sw/device/silicon_creator/rom_ext:rom_ext_{}".format(variation_name),
            "//sw/device/silicon_creator/rom_ext/imm_section:main_section_{}_slot_{}".format(variation_name, slot),
        ],
    )
    for variation_name, variation in ROM_EXT_VARIATIONS.items()
    for slot in SLOTS
]

ROM_EXT_CONFIGS = {
    "dice_x509_xmodem": {
        "dice": "dice_x509",
        "deps": ["//sw/device/silicon_creator/lib/rescue:rescue_xmodem"],
    },
    "dice_cwt_spidfu": {
        "dice": "dice_cwt",
        "deps": ["//sw/device/silicon_creator/lib/rescue:rescue_spidfu"],
    },
    "dice_x509_usbdfu": {
        "dice": "dice_x509",
        "deps": ["//sw/device/silicon_creator/lib/rescue:rescue_usbdfu"],
    },
    "dice_mldsa_usbdfu": {
        "dice": "dice_mldsa",
        "deps": ["//sw/device/silicon_creator/lib/rescue:rescue_usbdfu"],
    },
}

[
    opentitan_binary(
        name = "rom_ext_prod_{}".format(name),
        ecdsa_key = {"//sw/device/silicon_creator/rom/keys/fake/ecdsa:ecdsa_keyset": "prod_key_0"},
        exec_env = [
            "//hw/top_earlgrey:silicon_creator",
        ],
        extra_bazel_features = [
            "minsize",
            "use_lld",
        ],
        linker_script = "//sw/device/silicon_creator/rom_ext:ld_slot_virtual",
        linkopts = [
            "$(location //sw/device/silicon_creator/rom_ext:rom_ext_{})".format(config["dice"]),
            "$(location //sw/device/lib/crt)",
        ],
        slot_spec = ROM_EXT_VARIATIONS[config["dice"]].slot_spec,
        spx_key = {"//sw/device/silicon_creator/rom/keys/fake/spx:spx_keyset": "prod_key_0"},
        deps = [
            # The sival_owner C library is excluded from the real ROM_EXT,
            # as chips maintain their ownership configuration in flash.
            "//sw/device/lib/crt",
            "//sw/device/silicon_creator/lib:manifest_def",
            "//sw/device/silicon_creator/lib/ownership:isfb_null",
            "//sw/device/silicon_creator/rom_ext:rom_ext_{}".format(config["dice"]),
            "//sw/device/silicon_creator/rom_ext/imm_section:main_section_{}_slot_virtual".format(config["dice"]),
        ] + config["deps"],
    )
    for name, config in ROM_EXT_CONFIGS.items()
]

[
    coverage_view_test(
        name = "rom_ext_prod_{}_coverage_view".format(name),
        elf = "rom_ext_prod_{}".format(name),
    )
    for name in ROM_EXT_CONFIGS.keys()
]

offline_presigning_artifacts(
    name = "presigning",
    testonly = True,
    srcs = [
        ":rom_ext_{}_prod_slot_{}".format(variation_name, slot)
        for variation_name in ROM_EXT_VARIATIONS.keys()
        for slot in SLOTS
    ],
    ecdsa_key = {
        "//hw/ip/otp_ctrl/data/earlgrey_skus/sival/keys:keyset": "sv00-earlgrey-a1-root-ecdsa-prod-0",
    },
    manifest = ":manifest_sival",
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
    ecdsa_signatures = [
        "//sw/device/silicon_creator/rom_ext/sival/signatures:ecdsa_signatures",
    ],
    spx_signatures = [
        "//sw/device/silicon_creator/rom_ext/sival/signatures:spx_signatures",
    ],
    # If new SKUs are added, the binaries and signatures may not be immediately added to the repository
    # so avoid failing if that's the case.
    strict = False,
    tags = ["manual"],
)

owner_block_binary(
    name = "sival_owner_config_bin",
    src = "sival_owner.json5",
    keys = [
        "//sw/device/silicon_creator/rom_ext/sival/keys:sv00-ownership-owner-0.pub.der",
        "//sw/device/silicon_creator/rom_ext/sival/keys:sv00-ownership-activate-0.pub.der",
        "//sw/device/silicon_creator/rom_ext/sival/keys:sv00-ownership-unlock-0.pub.der",
        "//sw/device/silicon_creator/rom_ext/sival/keys:sv00-app-key-prod-0.pub.der",
        "//sw/device/silicon_creator/rom_ext/sival/keys:sv00-app-key-dev-0.pub.der",
        "//sw/device/silicon_creator/rom_ext/sival/keys:sv00-app-key-test-0.pub.der",
    ],
)

bin2c(
    name = "sival_owner_config",
    src = ":sival_owner_config_bin",
    var_name = "sival_owner",
)

cc_library(
    name = "sival_owner",
    srcs = [
        "sival_owner.c",
        ":sival_owner_config",
    ],
    deps = [
        "//sw/device/silicon_creator/lib:boot_data",
        "//sw/device/silicon_creator/lib/drivers:flash_ctrl",
        "//sw/device/silicon_creator/lib/ownership",
        "//sw/device/silicon_creator/lib/ownership:datatypes",
        "//sw/device/silicon_creator/lib/ownership:owner_block",
    ],
    alwayslink = True,
)
