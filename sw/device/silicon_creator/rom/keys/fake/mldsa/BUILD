# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@opentitan_signing_infra//signing:defs.bzl", "keyset")

package(default_visibility = ["//visibility:public"])

keyset(
    name = "mldsa_keyset",
    build_setting_default = "",
    keys = {
        "test_key_0_mldsa87.pem": "test_key_0",
        "test_key_1_mldsa87.pem": "test_key_1",
        "dev_key_0_mldsa87.pem": "dev_key_0",
        "dev_key_1_mldsa87.pem": "dev_key_1",
        "prod_key_0_mldsa87.pem": "prod_key_0",
        "prod_key_1_mldsa87.pem": "prod_key_1",
        "prod_key_2_mldsa87.pem": "prod_key_2",
        "prod_key_3_mldsa87.pem": "prod_key_3",
    },
    profile = "local",
    tool = "//signing/tokens:local",
)
