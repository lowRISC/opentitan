# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Test-only Bazel rule for mutating & re-signing delegated BL0 binaries."""

load("@opentitan_signing_infra//signing:defs.bzl", "KeySetInfo")
load("//rules/opentitan:toolchain.bzl", "LOCALTOOLS_TOOLCHAIN")

def _resolve_key(key_dict, attr_name):
    if not key_dict:
        return None
    if len(key_dict) != 1:
        fail("Expected exactly one {{keyset: name}} pair for {}".format(attr_name))
    target, name = key_dict.items()[0]
    if KeySetInfo in target:
        ksi = target[KeySetInfo]
        if name not in ksi.keys:
            fail("Key '{}' not found in {} (available: {})".format(name, target.label, ksi.keys.keys()))
        return ksi.keys[name]
    files = target[DefaultInfo].files.to_list()
    if len(files) != 1:
        fail("Expected single key file for {}".format(attr_name))
    return files[0]

def _mutate_bl0_delegated_image_impl(ctx):
    opentitantool = ctx.toolchains[LOCALTOOLS_TOOLCHAIN].tools.opentitantool
    issuer0 = _resolve_key(ctx.attr.issuer0_key, "issuer0_key")
    issuer1 = _resolve_key(ctx.attr.issuer1_key, "issuer1_key")
    leaf = _resolve_key(ctx.attr.leaf_key, "leaf_key")

    out = ctx.actions.declare_file("{}.signed.bin".format(ctx.attr.name))
    inputs = [ctx.file.src, issuer0, leaf]
    args = [
        "--opentitantool={}".format(opentitantool.executable.path),
        "--input={}".format(ctx.file.src.path),
        "--output={}".format(out.path),
        "--issuer0-key={}".format(issuer0.path),
        "--leaf-key={}".format(leaf.path),
    ]
    if issuer1:
        inputs.append(issuer1)
        args.append("--issuer1-key={}".format(issuer1.path))

    for spec in ctx.attr.set_cert_type:
        args.append("--set-cert-type={}".format(spec))
    for spec in ctx.attr.set_target_id:
        args.append("--set-target-id={}".format(spec))
    for spec in ctx.attr.set_min_secver:
        args.append("--set-min-secver={}".format(spec))
    for spec in ctx.attr.set_max_secver:
        args.append("--set-max-secver={}".format(spec))
    for spec in ctx.attr.set_allowed_slots:
        args.append("--set-allowed-slots={}".format(spec))
    for spec in ctx.attr.set_key_domain:
        args.append("--set-key-domain={}".format(spec))
    if ctx.attr.set_manifest_secver:
        args.append("--set-manifest-secver={}".format(ctx.attr.set_manifest_secver))
    if ctx.attr.set_manifest_version_major:
        args.append("--set-manifest-version-major={}".format(ctx.attr.set_manifest_version_major))
    if ctx.attr.corrupt_cert_sig >= 0:
        args.append("--corrupt-cert-sig={}".format(ctx.attr.corrupt_cert_sig))
    if ctx.attr.zero_cert_sig >= 0:
        args.append("--zero-cert-sig={}".format(ctx.attr.zero_cert_sig))

    ctx.actions.run(
        outputs = [out],
        inputs = inputs,
        tools = [opentitantool],
        executable = ctx.executable._mutator,
        arguments = args,
        mnemonic = "MutateBl0DelegatedImage",
    )
    return [DefaultInfo(files = depset([out]), data_runfiles = ctx.runfiles(files = [out]))]

_mutate_bl0_delegated_image = rule(
    implementation = _mutate_bl0_delegated_image_impl,
    attrs = {
        "src": attr.label(allow_single_file = True, mandatory = True),
        "issuer0_key": attr.label_keyed_string_dict(
            providers = [[KeySetInfo], [DefaultInfo]],
            allow_files = True,
            mandatory = True,
        ),
        "issuer1_key": attr.label_keyed_string_dict(
            providers = [[KeySetInfo], [DefaultInfo]],
            allow_files = True,
        ),
        "leaf_key": attr.label_keyed_string_dict(
            providers = [[KeySetInfo], [DefaultInfo]],
            allow_files = True,
            mandatory = True,
        ),
        "set_cert_type": attr.string_list(),
        "set_target_id": attr.string_list(),
        "set_min_secver": attr.string_list(),
        "set_max_secver": attr.string_list(),
        "set_allowed_slots": attr.string_list(),
        "set_key_domain": attr.string_list(),
        "set_manifest_secver": attr.string(),
        "set_manifest_version_major": attr.string(),
        "corrupt_cert_sig": attr.int(default = -1),
        "zero_cert_sig": attr.int(default = -1),
        "_mutator": attr.label(
            default = Label("//sw/device/silicon_creator/rom_ext/e2e/delegation:mutate_bl0_delegated_image_tool"),
            executable = True,
            cfg = "exec",
        ),
    },
    toolchains = [LOCALTOOLS_TOOLCHAIN],
)

def mutate_bl0_delegated_image(testonly = True, **kwargs):
    _mutate_bl0_delegated_image(testonly = testonly, **kwargs)
