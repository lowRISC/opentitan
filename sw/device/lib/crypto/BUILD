# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

package(default_visibility = ["//visibility:public"])

load("//rules/opentitan:defs.bzl", "OPENTITAN_CPU", "opentitan_binary_blob")
load("//rules/opentitan:static_library.bzl", "ot_static_library")
load("@rules_pkg//pkg:mappings.bzl", "pkg_files")
load("@rules_pkg//pkg:tar.bzl", "pkg_tar")

cc_library(
    name = "otcrypto_api",
    defines =
        select({
            "//sw/device/lib/crypto/configs:hashed": [
                "FIPS_MODE",
            ],
            "//conditions:default": [],
        }),
    deps = [
        "//sw/device/lib/crypto/impl:aes",
        "//sw/device/lib/crypto/impl:aes_gcm",
        "//sw/device/lib/crypto/impl:cmac",
        "//sw/device/lib/crypto/impl:cmac_kdf",
        "//sw/device/lib/crypto/impl:cmvp",
        "//sw/device/lib/crypto/impl:config",
        "//sw/device/lib/crypto/impl:cryptolib_build_info",
        "//sw/device/lib/crypto/impl:drbg",
        "//sw/device/lib/crypto/impl:ecc_curve25519",
        "//sw/device/lib/crypto/impl:ecc_p256",
        "//sw/device/lib/crypto/impl:ecc_p384",
        "//sw/device/lib/crypto/impl:entropy_src",
        "//sw/device/lib/crypto/impl:hkdf",
        "//sw/device/lib/crypto/impl:hmac",
        "//sw/device/lib/crypto/impl:hmac_drbg",
        "//sw/device/lib/crypto/impl:integrity",
        "//sw/device/lib/crypto/impl:kats",
        "//sw/device/lib/crypto/impl:kdf_ctr",
        "//sw/device/lib/crypto/impl:key_transport",
        "//sw/device/lib/crypto/impl:kmac",
        "//sw/device/lib/crypto/impl:kmac_kdf",
        "//sw/device/lib/crypto/impl:rsa",
        "//sw/device/lib/crypto/impl:self_integrity",
        "//sw/device/lib/crypto/impl:sha1",
        "//sw/device/lib/crypto/impl:sha2",
        "//sw/device/lib/crypto/impl:sha3",
        "//sw/device/lib/crypto/impl:state",
        "//sw/device/lib/crypto/impl:tdes",
        "//sw/device/lib/crypto/include:datatypes",
    ],
)

cc_library(
    name = "riscv_save_restore",
    srcs = ["riscv_save_restore.S"],
    target_compatible_with = [OPENTITAN_CPU],
)

opentitan_binary_blob(
    name = "otcrypto_binary_blob_api",
    collect_code_coverage = 0,
    config = select({
        "//sw/device/lib/crypto/configs:crypto_fips_all": "//sw/device/lib/crypto/configs:crypto_fips_all.txt",
        "//sw/device/lib/crypto/configs:crypto_fips_dev": "//sw/device/lib/crypto/configs:crypto_fips_dev.txt",
        "//sw/device/lib/crypto/configs:crypto_fips_lightweight": "//sw/device/lib/crypto/configs:crypto_fips_lightweight.txt",
        "//conditions:default": None,
    }),
    deps_blob = [
        ":otcrypto_api",
        ":riscv_save_restore",
        "//sw/device/lib/crypto/include:crypto_hdrs",
        "//sw/device/lib/base:memory",
        "//sw/device/lib/runtime:log",
    ],
    target_compatible_with = select({
        "//sw/device/lib/crypto/configs:crypto_fips_all": [],
        "//sw/device/lib/crypto/configs:crypto_fips_dev": [],
        "//sw/device/lib/crypto/configs:crypto_fips_lightweight": [],
        "//conditions:default": ["@platforms//:incompatible"],
    }),
    # We add the compiler option -fno-jump-tables to prevent the compiler making the code position dependent.
    # Minsize and save_restore reduce code size without weakening hardening.
    transitive_features = [
        "no_jump_tables",
        "minsize",
        "save_restore",
    ],
    deps = [
        "//hw/top_earlgrey/sw/autogen:top_earlgrey",
        "//sw/device/lib/crypto/include:crypto_hdrs",
    ],
)

# Top-level cryptolib target.
ot_static_library(
    name = "otcrypto",
    extra_bazel_features = ["minsize"],
    deps = select({
        "//sw/device/lib/crypto/configs:type_static": [":otcrypto_api"],
        "//sw/device/lib/crypto/configs:type_binary_blob": [":otcrypto_binary_blob_api"],
        "//conditions:default": [":otcrypto_api"],
    }),
)

# This library imports the archive created by the static library rule
# above. This can be used within the codebase to test the cryptolib
# as built.
cc_import(
    name = "crypto",
    static_library = ":otcrypto",
    target_compatible_with = [OPENTITAN_CPU],
    deps = [
        "//sw/device/lib/crypto/include:crypto_hdrs",
    ],
)

# This library imports the archive created by the static library rule
# above AND provides the header files as though they'd been exported
# from the repo in the same way as the packaged headers in the
# cryptolib.tar.xz output below.  This is used to create tests that
# verify the exported library and header files work correctly when
# exported.  Because we export a version of the `hardended_bool_t` and
# `status_t` types, it can be somewhat difficult to use this target
# within the repo (ie: you cannot use the in-repo definitions of those
# types, nor can you directly use anything that depends on those types).
# See //sw/device/test/crypto:otcrypto_export_test as an example.
cc_import(
    name = "crypto_exported_for_test",
    static_library = ":otcrypto",
    target_compatible_with = [OPENTITAN_CPU],
    deps = [
        "//sw/device/lib/crypto/include:exported_headers_for_test",
    ],
)

pkg_files(
    name = "package",
    srcs = [
        ":otcrypto",
    ],
    prefix = "crypto",
)

pkg_tar(
    name = "cryptolib",
    srcs = [
        ":package",
        "//sw/device/lib/crypto/include:package",
        "//sw/device/lib/crypto/include/freestanding:package",
    ],
    extension = "tar.xz",
)

# Rule to be used to view the dis and elf files for the binary blob
filegroup(
    name = "otcrypto_binary_blob_inspection",
    srcs = [":otcrypto_binary_blob_api"],
    tags = ["manual"],
)
