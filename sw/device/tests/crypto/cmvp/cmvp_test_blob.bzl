# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Test-only rule that post-processes the built otcrypto binary blob archive."""

load("@rules_cc//cc:action_names.bzl", "CPP_LINK_STATIC_LIBRARY_ACTION_NAME", "OBJ_COPY_ACTION_NAME")
load("@rules_cc//cc:find_cc_toolchain.bzl", "find_cc_toolchain")

def _cmvp_mutated_crypto_blob_impl(ctx):
    cc_toolchain = find_cc_toolchain(ctx)
    features = cc_common.configure_features(
        ctx = ctx,
        cc_toolchain = cc_toolchain,
        requested_features = ctx.features,
        unsupported_features = ctx.disabled_features,
    )
    ar_tool = cc_common.get_tool_for_action(
        feature_configuration = features,
        action_name = CPP_LINK_STATIC_LIBRARY_ACTION_NAME,
    )
    objcopy_tool = cc_common.get_tool_for_action(
        feature_configuration = features,
        action_name = OBJ_COPY_ACTION_NAME,
    )

    archives = [f for f in ctx.files.src if f.extension == "a"]
    if len(archives) != 1:
        fail("Expected exactly 1 .a archive in src, got: {}".format(archives))
    in_archive = archives[0]

    out_archive = ctx.actions.declare_file(ctx.attr.name + ".a")
    out_header = ctx.actions.declare_file(ctx.attr.name + "_hash.h")

    ctx.actions.run(
        inputs = [in_archive],
        outputs = [out_archive, out_header],
        executable = ctx.executable._mutator,
        arguments = [
            "--ar",
            ar_tool,
            "--objcopy",
            objcopy_tool,
            "--in-archive",
            in_archive.path,
            "--out-archive",
            out_archive.path,
            "--out-header",
            out_header.path,
            "--mode",
            ctx.attr.mode,
        ],
        tools = cc_toolchain.all_files,
        mnemonic = "CmvpMutateBlob",
    )

    lib_to_link = cc_common.create_library_to_link(
        actions = ctx.actions,
        feature_configuration = features,
        cc_toolchain = cc_toolchain,
        static_library = out_archive,
        alwayslink = True,
    )
    linker_input = cc_common.create_linker_input(
        owner = ctx.label,
        libraries = depset([lib_to_link]),
    )
    compilation_context = cc_common.create_compilation_context(
        headers = depset([out_header]),
        defines = depset(['CMVP_BLOB_HASH_HEADER="{}"'.format(out_header.short_path)]),
    )
    own_cc_info = CcInfo(
        compilation_context = compilation_context,
        linking_context = cc_common.create_linking_context(
            linker_inputs = depset([linker_input]),
        ),
    )
    merged = cc_common.merge_cc_infos(
        cc_infos = [own_cc_info] + [d[CcInfo] for d in ctx.attr.deps],
    )
    return [
        DefaultInfo(files = depset([out_archive, out_header])),
        merged,
    ]

cmvp_mutated_crypto_blob = rule(
    implementation = _cmvp_mutated_crypto_blob_impl,
    attrs = {
        "src": attr.label(
            allow_files = True,
            mandatory = True,
            doc = "The otcrypto static library archive built in binary_blob mode.",
        ),
        "mode": attr.string(
            default = "none",
            values = ["none", "neg_bin", "neg_hash"],
            doc = "Mutation applied to .text.libotcrypto.",
        ),
        "deps": attr.label_list(
            providers = [CcInfo],
            default = [],
            doc = "Header-only dependencies merged into CcInfo.",
        ),
        "_mutator": attr.label(
            default = Label("//sw/device/tests/crypto/cmvp:mutate_blob"),
            executable = True,
            cfg = "exec",
        ),
        "_cc_toolchain": attr.label(
            default = Label("@bazel_tools//tools/cpp:current_cc_toolchain"),
        ),
    },
    fragments = ["cpp"],
    toolchains = ["@rules_cc//cc:toolchain_type"],
)
