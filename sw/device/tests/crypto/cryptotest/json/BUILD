# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

package(default_visibility = ["//visibility:public"])

cc_library(
    name = "commands",
    srcs = ["commands.c"],
    hdrs = ["commands.h"],
    deps = [
        ":aes_commands",
        ":aes_gcm_commands",
        ":aes_kwp_commands",
        ":cmac_commands",
        ":drbg_commands",
        ":ecc_acvp_commands",
        ":ecdh_commands",
        ":ecdsa_commands",
        ":ed25519_commands",
        ":gmac_commands",
        ":hash_commands",
        ":hkdf_commands",
        ":hmac_commands",
        ":hmac_drbg_commands",
        ":kdf_commands",
        ":kmac_commands",
        ":mldsa_commands",
        ":mlkem_commands",
        ":rsa_commands",
        ":x25519_commands",
        "//sw/device/lib/ujson",
    ],
)

cc_library(
    name = "hkdf_commands",
    srcs = ["hkdf_commands.c"],
    hdrs = ["hkdf_commands.h"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "aes_commands",
    srcs = ["aes_commands.c"],
    hdrs = ["aes_commands.h"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "aes_gcm_commands",
    srcs = ["aes_gcm_commands.c"],
    hdrs = ["aes_gcm_commands.h"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "drbg_commands",
    srcs = ["drbg_commands.c"],
    hdrs = ["drbg_commands.h"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "ecdsa_commands",
    srcs = ["ecdsa_commands.c"],
    hdrs = ["ecdsa_commands.h"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "ed25519_commands",
    srcs = ["ed25519_commands.c"],
    hdrs = ["ed25519_commands.h"],
    features = ["-coverage"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "hmac_commands",
    srcs = ["hmac_commands.c"],
    hdrs = ["hmac_commands.h"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "hmac_drbg_commands",
    srcs = ["hmac_drbg_commands.c"],
    hdrs = ["hmac_drbg_commands.h"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "hash_commands",
    srcs = ["hash_commands.c"],
    hdrs = ["hash_commands.h"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "ecdh_commands",
    srcs = ["ecdh_commands.c"],
    hdrs = ["ecdh_commands.h"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "kmac_commands",
    srcs = ["kmac_commands.c"],
    hdrs = ["kmac_commands.h"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "mldsa_commands",
    srcs = ["mldsa_commands.c"],
    hdrs = ["mldsa_commands.h"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "rsa_commands",
    srcs = ["rsa_commands.c"],
    hdrs = ["rsa_commands.h"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "sha_commands",
    srcs = ["sha_commands.c"],
    hdrs = ["sha_commands.h"],
    features = ["-coverage"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "sphincsplus_commands",
    srcs = ["sphincsplus_commands.c"],
    hdrs = ["sphincsplus_commands.h"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "mlkem_commands",
    srcs = ["mlkem_commands.c"],
    hdrs = ["mlkem_commands.h"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "x25519_commands",
    srcs = ["x25519_commands.c"],
    hdrs = ["x25519_commands.h"],
    features = ["-coverage"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "kdf_commands",
    srcs = ["kdf_commands.c"],
    hdrs = ["kdf_commands.h"],
    features = ["-coverage"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "ecc_acvp_commands",
    srcs = ["ecc_acvp_commands.c"],
    hdrs = ["ecc_acvp_commands.h"],
    features = ["-coverage"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "aes_kwp_commands",
    srcs = ["aes_kwp_commands.c"],
    hdrs = ["aes_kwp_commands.h"],
    features = ["-coverage"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "cmac_commands",
    srcs = ["cmac_commands.c"],
    hdrs = ["cmac_commands.h"],
    features = ["-coverage"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "gmac_commands",
    srcs = ["gmac_commands.c"],
    hdrs = ["gmac_commands.h"],
    features = ["-coverage"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "mct_commands",
    srcs = ["mct_commands.c"],
    hdrs = ["mct_commands.h"],
    features = ["-coverage"],
    deps = ["//sw/device/lib/ujson"],
)

cc_library(
    name = "stream_commands",
    srcs = ["stream_commands.c"],
    hdrs = ["stream_commands.h"],
    features = ["-coverage"],
    deps = ["//sw/device/lib/ujson"],
)
