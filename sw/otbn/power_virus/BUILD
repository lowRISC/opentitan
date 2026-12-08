# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("//rules:otbn.bzl", "otbn_binary")

package(default_visibility = ["//visibility:public"])

# OTBN app for the power virus system test
# (//sw/device/tests:power_virus_systemtest).
otbn_binary(
    name = "otbn_power_virus",
    srcs = ["power_virus.s"],
    deps = ["//sw/otbn/crypto:xof"],
)
