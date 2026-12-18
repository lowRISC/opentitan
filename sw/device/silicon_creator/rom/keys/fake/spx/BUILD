# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@opentitan_signing_infra//signing:defs.bzl", "keyset")

package(default_visibility = ["//visibility:public"])

keyset(
    name = "spx_keyset",
    build_setting_default = "",
    keys = {
        "test_key_0_spx.pem": "test_key_0",
        "dev_key_0_spx.pem": "dev_key_0",
        "prod_key_0_spx.pem": "prod_key_0",
        "prod_key_1_spx.pem": "prod_key_1:domain=PreHashedSha256",
    },
    profile = "local",
    tool = "//signing/tokens:local",
)

keyset(
    name = "spx_sha384_keyset",
    build_setting_default = "",
    keys = {
        "test_key_0_spx.pem": "test_key_0:domain=PreHashedSha384",
        "dev_key_0_spx.pem": "dev_key_0:domain=PreHashedSha384",
        "prod_key_0_spx.pem": "prod_key_0:domain=PreHashedSha384",
        "prod_key_1_spx.pem": "prod_key_1:domain=PreHashedSha384",
    },
    profile = "local",
    tool = "//signing/tokens:local",
)
