# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Helper functions for generating expected test signatures for sigverify_key_type tests."""

load("//rules:const.bzl", "CONST", "hex_digits")
load("//rules/opentitan:keyutils.bzl", "key_allowed_in_lc_state")
load(
    "//sw/device/silicon_creator/rom/e2e:defs.bzl",
    "MSG_PASS",
    "MSG_TEMPLATE_BFV_LCV",
)

def mldsa_exit_failure(lc_state_val, key):
    """Generate expected failure test signature.

    Args:
        lc_state_val: Lifecycle state value.
        key: Key object. Must have mldsa key.
    Returns:
        Expected failure test signature to be used in opentitan_test.
    """
    return MSG_PASS if not key_allowed_in_lc_state(
        key.mldsa,
        lc_state_val,
    ) else MSG_TEMPLATE_BFV_LCV.format(
        hex_digits(CONST.BFV.SIGVERIFY.BAD_MLDSA_KEY),
        hex_digits(lc_state_val),
    )

def mldsa_exit_success(lc_state_val, key):
    """Generate expected success test signature.

    Args:
        lc_state_val: Lifecycle state value.
        key: Key object. Must have mldsa key.
    Returns:
        Expected success test signature to be used in opentitan_test.
    """
    return MSG_PASS if key_allowed_in_lc_state(
        key.mldsa,
        lc_state_val,
    ) else MSG_TEMPLATE_BFV_LCV.format(
        hex_digits(CONST.BFV.SIGVERIFY.BAD_MLDSA_KEY),
        hex_digits(lc_state_val),
    )
