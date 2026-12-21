# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load(
    "@opentitan_signing_infra//signing:defs.bzl",
    _KeySetInfo = "KeySetInfo",
    _PreSigningBinaryInfo = "PreSigningBinaryInfo",
    _SigningToolInfo = "SigningToolInfo",
    _key_from_dict = "key_from_dict",
    _keyset = "keyset",
    _offline_fake_ecdsa_sign = "offline_fake_ecdsa_sign",
    _offline_fake_rsa_sign = "offline_fake_rsa_sign",
    _offline_fake_spx_sign = "offline_fake_spx_sign",
    _offline_signature_attach = "offline_signature_attach",
    _ownership_signature_test = "ownership_signature_test",
    _sign_bin = "sign_bin",
    _sign_binary = "sign_binary",
    _signature_test = "signature_test",
    _signing_tool = "signing_tool",
    _wrapped_offline_presigning_artifacts = "offline_presigning_artifacts",
)
load("//rules/opentitan:providers.bzl", "get_binary_files")

def _filter_binary_srcs_impl(ctx):
    """Filter a set of given sources to only their binary files.

    The separate OpenTitan signing rules do not know about the OpenTitan providers,
    and thus cannot filter for binaries themselves. Perform pre-filtering in a
    separate rule to allow wrapping and supporting external signing rules.
    """
    binary_srcs = get_binary_files(ctx.attr.srcs)
    return [
        DefaultInfo(files = depset(binary_srcs)),
    ]

_filter_binary_srcs = rule(
    implementation = _filter_binary_srcs_impl,
    attrs = {
        "srcs": attr.label_list(allow_files = True),
    },
    doc = "A rule to filter out binary sources from OpenTitan providers to provide to the external `offline_presigning_artifacts` rule.",
)

def offline_presigning_artifacts(name, srcs = [], **kwargs):
    filtered_target = "_{}_filtered_binary_srcs_internal".format(name)
    _filter_binary_srcs(
        name = filtered_target,
        srcs = srcs,
        testonly = kwargs.get("testonly", False),
        tags = kwargs.get("tags", []),
        target_compatible_with = kwargs.get("target_compatible_with", []),
        visibility = ["//visibility:private"],
    )

    return _wrapped_offline_presigning_artifacts(
        name = name,
        srcs = [":{}".format(filtered_target)],
        **kwargs
    )

# The definitions below are temporary re-exports of the external signing rules,
# to avoid breakage in downstream projects. The `_warn_deprecated` wrapper lets
# us add noisy deprecation warnings to encourage downstream users to migrate
# to the appropriate targets from `@opentitan_signing_infra//signing:defs.bzl`.
# TODO: These will be removed at some point in the future.

def _warn_deprecated(symbol):
    print(
        "WARNING: loading `{}` from `@lowrisc_opentitan//rules:signing.bzl` is deprecated. ".format(symbol) +
        "Load from `@opentitan_signing_infra//signing:defs.bzl` instead.",
    )

def keyset(**kwargs):
    _warn_deprecated("keyset")
    _keyset(**kwargs)

def signing_tool(**kwargs):
    _warn_deprecated("signing_tool")
    _signing_tool(**kwargs)

def sign_bin(**kwargs):
    _warn_deprecated("sign_bin")
    _sign_bin(**kwargs)

def offline_fake_ecdsa_sign(**kwargs):
    _warn_deprecated("offline_fake_ecdsa_sign")
    _offline_fake_ecdsa_sign(**kwargs)

def offline_fake_rsa_sign(**kwargs):
    _warn_deprecated("offline_fake_rsa_sign")
    _offline_fake_rsa_sign(**kwargs)

def offline_fake_spx_sign(**kwargs):
    _warn_deprecated("offline_fake_spx_sign")
    _offline_fake_spx_sign(**kwargs)

def offline_signature_attach(**kwargs):
    _warn_deprecated("offline_signature_attach")
    _offline_signature_attach(**kwargs)

def signature_test(**kwargs):
    _warn_deprecated("signature_test")
    _signature_test(**kwargs)

def ownership_signature_test(**kwargs):
    _warn_deprecated("ownership_signature_test")
    _ownership_signature_test(**kwargs)

# We cannot add nice warnings for providers & helpers, so just re-export as is.
PreSigningBinaryInfo = _PreSigningBinaryInfo
SigningToolInfo = _SigningToolInfo
KeySetInfo = _KeySetInfo
key_from_dict = _key_from_dict
sign_binary = _sign_binary
