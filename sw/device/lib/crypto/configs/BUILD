# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@bazel_skylib//rules:common_settings.bzl", "bool_flag", "string_flag")

package(default_visibility = ["//visibility:public"])

exports_files([
    "crypto_fips_all.txt",
    "crypto_fips_dev.txt",
    "crypto_fips_lightweight.txt",
    "otcrypto_blob.ld",
    "otcrypto_partial.ld",
])

config_setting(
    name = "hashed",
    flag_values = {
        ":hashed_flag": "True",
    },
)

config_setting(
    name = "type_static",
    flag_values = {
        ":type_flag": "static",
    },
)

config_setting(
    name = "type_binary_blob",
    flag_values = {
        ":type_flag": "binary_blob",
    },
)

config_setting(
    name = "crypto_fips_all",
    flag_values = {
        ":cryptolib_config_flag": "crypto_fips_all",
    },
)

config_setting(
    name = "crypto_fips_dev",
    flag_values = {
        ":cryptolib_config_flag": "crypto_fips_dev",
    },
)

config_setting(
    name = "crypto_fips_lightweight",
    flag_values = {
        ":cryptolib_config_flag": "crypto_fips_lightweight",
    },
)

config_setting(
    name = "crypto_status_debug",
    flag_values = {
        ":crypto_status_debug_flag": "True",
    },
)

config_setting(
    name = "disable_null_checks",
    flag_values = {
        ":disable_null_checks_flag": "True",
    },
)

config_setting(
    name = "disable_buf_integrity_checks",
    flag_values = {
        ":disable_buf_integrity_checks_flag": "True",
    },
)

config_setting(
    name = "disable_hardening",
    flag_values = {
        ":disable_hardening_flag": "True",
    },
)

config_setting(
    name = "disable_sha1",
    flag_values = {
        ":disable_sha1_flag": "True",
    },
)

config_setting(
    name = "disable_aes_gcm",
    flag_values = {
        ":disable_aes_gcm_flag": "True",
    },
)

config_setting(
    name = "disable_rsa_sign",
    flag_values = {
        ":disable_rsa_sign_flag": "True",
    },
)

# Indicate how crypto API should be compiled:
#    - static: using cc_library rule
#    - binary_blob: using opentitan_binary_blob rule which create a binary blob
#        and provide it in a byte array.
#    - relocatable: using opentitan_relocatable rule which create a relocatable
#        library.
string_flag(
    name = "type_flag",
    build_setting_default = "static",
    values = [
        "static",
        "binary_blob",
        "relocatable",
    ],
)

# Enable the self-integration check (hash) of the library.
# Note: not compatible with type_static
bool_flag(
    name = "hashed_flag",
    build_setting_default = False,
)

string_flag(
    name = "cryptolib_config_flag",
    build_setting_default = "crypto_dev",
    values = [
        "crypto_dev",
        "crypto_fips_all",
        "crypto_fips_dev",
        "crypto_fips_lightweight",
    ],
)

# Embed module ID and line number into otcrypto_status_t error codes for debugging.
bool_flag(
    name = "crypto_status_debug_flag",
    build_setting_default = False,
)

# Disable NULL pointer checks on API inputs to save code size.
bool_flag(
    name = "disable_null_checks_flag",
    build_setting_default = False,
)

# Disable runtime buffer integrity checksum verification to save code size.
bool_flag(
    name = "disable_buf_integrity_checks_flag",
    build_setting_default = False,
)

# Replace fault-hardened double-branch sequences in cryptolib with single checks.
bool_flag(
    name = "disable_hardening_flag",
    build_setting_default = False,
)

# Disable SHA-1 support in generic hash dispatch and hash metadata to save code size.
bool_flag(
    name = "disable_sha1_flag",
    build_setting_default = False,
)

# Use AES-KWP KATs instead of AES-GCM KATs on AES/KWP entry points for SKUs
# that omit AES-GCM and CMAC (per FIPS 140-3 IG 10.3.A Resolution 1.d).
bool_flag(
    name = "disable_aes_gcm_flag",
    build_setting_default = False,
)

# Use RSA-2048 verify KAT for all RSA verify sizes in verify-only SKUs (without
# RSA signing, where IG 10.3.A Note 13 exponent-correspondence with RSA-4096
# sign does not apply and Note 14 allows any single approved modulus size).
bool_flag(
    name = "disable_rsa_sign_flag",
    build_setting_default = False,
)
