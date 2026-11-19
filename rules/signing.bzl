# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@bazel_skylib//lib:paths.bzl", "paths")
load(
    "@opentitan_signing_infra//signing:defs.bzl",
    "KeySetInfo",
    "PreSigningBinaryInfo",
    _wrapped_offline_presigning_artifacts = "offline_presigning_artifacts",
    _wrapped_sign_bin = "sign_bin",
)
load("//rules/opentitan:providers.bzl", "get_binary_files")
load("//rules/opentitan:toolchain.bzl", "LOCALTOOLS_TOOLCHAIN")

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

def _resolve_signing_key_target(target, key_name, attr_name):
    """Resolve a signing key struct from either a `KeySetInfo` target or a file `DefaultInfo`."""
    if KeySetInfo in target:
        ksi = target[KeySetInfo]
        name = ksi.selected_key if ksi.selected_key else key_name
        if not name:
            fail("Keyset target {} in {} requires a key name".format(target.label, attr_name))
        if name.isdigit():
            name = ksi.keys.keys()[int(name)]
        if name not in ksi.keys:
            fail("Key '{}' not found in keyset {} (available: {})".format(name, target.label, ksi.keys.keys()))
        return struct(
            label = target,
            file = ksi.keys[name],
            name = name,
            info = None,
            config = ksi.config.get(name, {}),
            ksi = ksi,
        )
    files = target[DefaultInfo].files.to_list()
    if len(files) != 1:
        fail("Expected label {} in {} to refer to exactly one file".format(target.label, attr_name))
    nickname = key_name if key_name else paths.split_extension(files[0].basename)[0]
    return struct(
        label = target,
        file = files[0],
        name = nickname,
        info = None,
        config = {},
        ksi = None,
    )

def _resolve_signing_key_dict(key_dict, attr_name):
    if not key_dict:
        return None
    if len(key_dict) != 1:
        fail("Expected exactly one key/value pair for {}".format(attr_name))
    target, key_name = key_dict.items()[0]
    if target.label.name == "none_key":
        return None
    return _resolve_signing_key_target(target, key_name, attr_name)

def _resolve_signing_key_list(targets, indices, names, attr_name):
    if len(indices) != len(names):
        fail("Internal mismatch between {} indices ({}) and names ({})".format(
            attr_name,
            len(indices),
            len(names),
        ))
    return [_resolve_signing_key_target(targets[indices[i]], names[i], attr_name) for i in range(len(indices))]

def _key_ext(ecdsa, rsa, spx):
    if ecdsa:
        name = ecdsa.name
    elif rsa:
        name = rsa.name
    else:
        fail("Expected an ECDSA or RSA key")
    if spx:
        return ".{}.{}".format(name, spx.name)
    return ".{}".format(name)

def _delegated_presigning_artifacts(
        ctx,
        opentitantool,
        src,
        manifest_attr,
        ecdsa_key,
        rsa_key,
        spx_key,
        root_ecdsa_key = None,
        root_spx_key = None,
        issuer_ecdsa_keys = [],
        issuer_spx_keys = [],
        keyname_in_filenames = False):
    """Create Option 2 delegated pre-signing artifacts (pre-signed binary, digest, spx-message)."""
    if ecdsa_key and rsa_key:
        fail("Only one of ECDSA or RSA key should be provided")
    if rsa_key:
        fail("Delegated signing does not support RSA keys")

    kext = _key_ext(ecdsa_key, rsa_key, spx_key)
    basename = src.basename
    if keyname_in_filenames:
        basename = paths.replace_extension(basename, kext)
    else:
        basename = paths.replace_extension(basename, "")

    manifest_dependent_files = []
    manifest_file = None
    if manifest_attr:
        if DefaultInfo in manifest_attr:
            manifest_dependent_files = manifest_attr[DefaultInfo].data_runfiles.files.to_list()
        manifest_file = manifest_attr.files.to_list()[0]

    out_prefix = ctx.attr.name
    pre = ctx.actions.declare_file("{}/{}.pre-signing".format(out_prefix, basename))
    inputs = [src] + manifest_dependent_files
    if manifest_file:
        inputs.append(manifest_file)

    args = [
        "--rcfile=",
        "--quiet",
        "image",
        "manifest",
        "update",
    ]
    if manifest_file:
        args.append("--manifest={}".format(manifest_file.path))

    spx_domain = None
    if spx_key:
        spx_domain = spx_key.config.get("domain", "Pure")
        args.append("--spx-key={}".format(spx_key.file.path))
        inputs.append(spx_key.file)
    args.append("--domain={}".format(spx_domain))

    if ecdsa_key:
        args.append("--ecdsa-key={}".format(ecdsa_key.file.path))
        inputs.append(ecdsa_key.file)

    if root_ecdsa_key:
        args.append("--root-ecdsa-key={}".format(root_ecdsa_key.file.path))
        inputs.append(root_ecdsa_key.file)

    if root_spx_key:
        args.append("--root-spx-key={}".format(root_spx_key.file.path))
        inputs.append(root_spx_key.file)

    for issuer_ecdsa in issuer_ecdsa_keys:
        args.append("--issuer-ecdsa-keys={}".format(issuer_ecdsa.file.path))
        inputs.append(issuer_ecdsa.file)

    for issuer_spx in issuer_spx_keys:
        args.append("--issuer-spx-keys={}".format(issuer_spx.file.path))
        inputs.append(issuer_spx.file)

    args.extend([
        "--private-keys-sign=false",
        "--output={}".format(pre.path),
        src.path,
    ])

    ctx.actions.run(
        outputs = [pre],
        inputs = inputs,
        arguments = args,
        executable = opentitantool,
        mnemonic = "DelegatedPreSigningManifestUpdate",
    )

    # Compute SHA-256 digest over signed region (which includes finalized signed DLGC).
    digest = ctx.actions.declare_file("{}/{}.digest".format(out_prefix, basename))
    ctx.actions.run(
        outputs = [digest],
        inputs = [pre],
        arguments = [
            "--rcfile=",
            "--quiet",
            "image",
            "digest",
            "--bin={}".format(digest.path),
            pre.path,
        ],
        executable = opentitantool,
        mnemonic = "DelegatedPreSigningDigest",
    )

    signing_directives = []
    if ecdsa_key:
        signing_directives.append(struct(
            command = "ecdsa-sign",
            id = None,
            label = ecdsa_key.name,
            format = "Sha256Hash",
            little_endian = True,
            output = "{}.ecdsa_sig".format(basename),
            input = "{}.digest".format(basename),
        ))

    spxmsg = None
    if spx_key:
        if spx_domain.lower() == "prehashedsha256":
            spxmsg = digest
            rev = spx_key.config.get("byte-reversal-bug", "false")
            fmt = "Sha256HashReversed" if rev == "true" else "Sha256Hash"
            signing_directives.append(struct(
                command = "spx-sign",
                id = None,
                label = spx_key.name,
                format = fmt,
                domain = spx_domain,
                output = "{}.spx_sig".format(basename),
                input = "{}.digest".format(basename),
            ))
        else:
            spxmsg = ctx.actions.declare_file("{}/{}.spx-message".format(out_prefix, basename))
            ctx.actions.run(
                outputs = [spxmsg],
                inputs = [pre],
                arguments = [
                    "--rcfile=",
                    "--quiet",
                    "image",
                    "spx-message",
                    "--output={}".format(spxmsg.path),
                    pre.path,
                ],
                executable = opentitantool,
                mnemonic = "DelegatedPreSigningSpxMessage",
            )
            signing_directives.append(struct(
                command = "spx-sign",
                id = None,
                label = spx_key.name,
                format = "PlainText",
                domain = spx_domain,
                output = "{}.spx_sig".format(basename),
                input = "{}.spx-message".format(basename),
            ))

    return struct(pre = pre, digest = digest, spxmsg = spxmsg, script = signing_directives)

def _local_ecdsa_sign(ctx, opentitantool, digest, ecdsa_key):
    sig = ctx.actions.declare_file("{}/{}".format(
        ctx.attr.name,
        paths.replace_extension(digest.basename, ".ecdsa_sig"),
    ))
    ctx.actions.run(
        outputs = [sig],
        inputs = [digest, ecdsa_key.file],
        arguments = [
            "--rcfile=",
            "--quiet",
            "ecdsa",
            "sign",
            "--input={}".format(digest.path),
            "--output={}".format(sig.path),
            ecdsa_key.file.path,
        ],
        executable = opentitantool,
        mnemonic = "DelegatedLocalEcdsaSign",
    )
    return sig

def _local_spx_sign(ctx, opentitantool, spxmsg, spx_key):
    sig = ctx.actions.declare_file("{}/{}".format(
        ctx.attr.name,
        paths.replace_extension(spxmsg.basename, ".spx_sig"),
    ))
    domain = spx_key.config.get("domain", "Pure")
    rev = spx_key.config.get("byte-reversal-bug", "false")
    ctx.actions.run(
        outputs = [sig],
        inputs = [spxmsg, spx_key.file],
        arguments = [
            "--rcfile=",
            "--quiet",
            "spx",
            "sign",
            "--spx-hash-reversal-bug={}".format(rev),
            "--domain={}".format(domain),
            "--output={}".format(sig.path),
            spxmsg.path,
            spx_key.file.path,
        ],
        executable = opentitantool,
        mnemonic = "DelegatedLocalSpxSign",
    )
    return sig

def _post_signing_attach(ctx, opentitantool, pre, ecdsa_sig, spx_sig):
    signed = ctx.actions.declare_file("{}/{}".format(
        ctx.attr.name,
        paths.replace_extension(pre.basename, ".signed.bin"),
    ))
    inputs = [pre]
    args = [
        "--rcfile=",
        "--quiet",
        "image",
        "manifest",
        "update",
        "--update-length=false",
        "--output={}".format(signed.path),
        pre.path,
    ]
    if ecdsa_sig:
        inputs.append(ecdsa_sig)
        args.append("--ecdsa-signature={}".format(ecdsa_sig.path))
    if spx_sig:
        inputs.append(spx_sig)
        args.append("--spx-signature={}".format(spx_sig.path))

    ctx.actions.run(
        outputs = [signed],
        inputs = inputs,
        arguments = args,
        executable = opentitantool,
        mnemonic = "DelegatedPostSigningAttach",
    )
    return signed

def _delegated_offline_presigning_artifacts_impl(ctx):
    opentitantool = ctx.toolchains[LOCALTOOLS_TOOLCHAIN].tools.opentitantool
    ecdsa_key = _resolve_signing_key_dict(ctx.attr.ecdsa_key, "ecdsa_key")
    rsa_key = _resolve_signing_key_dict(ctx.attr.rsa_key, "rsa_key")
    spx_key = _resolve_signing_key_dict(ctx.attr.spx_key, "spx_key")
    root_ecdsa_key = _resolve_signing_key_dict(ctx.attr.root_ecdsa_key, "root_ecdsa_key")
    root_spx_key = _resolve_signing_key_dict(ctx.attr.root_spx_key, "root_spx_key")
    issuer_ecdsa_keys = _resolve_signing_key_list(
        ctx.attr.issuer_ecdsa_key_targets,
        ctx.attr.issuer_ecdsa_key_indices,
        ctx.attr.issuer_ecdsa_key_names,
        "issuer_ecdsa_keys",
    )
    issuer_spx_keys = _resolve_signing_key_list(
        ctx.attr.issuer_spx_key_targets,
        ctx.attr.issuer_spx_key_indices,
        ctx.attr.issuer_spx_key_names,
        "issuer_spx_keys",
    )

    digests = []
    bins = []
    script = []
    for src in ctx.files.srcs:
        artifacts = _delegated_presigning_artifacts(
            ctx,
            opentitantool,
            src,
            ctx.attr.manifest,
            ecdsa_key,
            rsa_key,
            spx_key,
            root_ecdsa_key = root_ecdsa_key,
            root_spx_key = root_spx_key,
            issuer_ecdsa_keys = issuer_ecdsa_keys,
            issuer_spx_keys = issuer_spx_keys,
            keyname_in_filenames = False,
        )
        bins.append(artifacts.pre)
        digests.append(artifacts.digest)
        script.extend(artifacts.script)
        if artifacts.spxmsg and artifacts.spxmsg != artifacts.digest:
            digests.append(artifacts.spxmsg)

    default_files = list(digests)
    script_files = []
    if script:
        script_file = ctx.actions.declare_file("{}.json".format(ctx.attr.name))
        ctx.actions.write(script_file, json.encode_indent(script, indent = "  ") + "\n")
        default_files.append(script_file)
        script_files.append(script_file)

    return [
        DefaultInfo(files = depset(default_files), data_runfiles = ctx.runfiles(files = default_files)),
        PreSigningBinaryInfo(files = depset(bins)),
        OutputGroupInfo(digest = depset(digests), binary = depset(bins), script = depset(script_files)),
    ]

_DELEGATION_KEY_ATTRS = {
    "ecdsa_key": attr.label_keyed_string_dict(
        providers = [[KeySetInfo], [DefaultInfo]],
        allow_files = True,
        doc = "Leaf ECDSA key (file label or {keyset: name}) for payload signing",
    ),
    "rsa_key": attr.label_keyed_string_dict(
        providers = [[KeySetInfo], [DefaultInfo]],
        allow_files = True,
        doc = "RSA key (unsupported with delegation)",
    ),
    "spx_key": attr.label_keyed_string_dict(
        providers = [[KeySetInfo], [DefaultInfo]],
        allow_files = True,
        doc = "Leaf SPHINCS+ key (file label or {keyset: name}) for Hybrid SPX payload signing",
    ),
    "root_ecdsa_key": attr.label_keyed_string_dict(
        providers = [[KeySetInfo], [DefaultInfo]],
        allow_files = True,
        doc = "Tier-0 Root ECDSA key (file label or {keyset: name}) placed into manifest.pub_key",
    ),
    "root_spx_key": attr.label_keyed_string_dict(
        providers = [[KeySetInfo], [DefaultInfo]],
        allow_files = True,
        doc = "Tier-0 Root SPHINCS+ key (file label or {keyset: name}) for Hybrid SPX delegation",
    ),
    "issuer_ecdsa_key_targets": attr.label_list(allow_files = True, doc = "Internal: deduplicated ECDSA issuer key targets"),
    "issuer_ecdsa_key_indices": attr.int_list(doc = "Internal: target index mapping for issuer_ecdsa_keys"),
    "issuer_ecdsa_key_names": attr.string_list(doc = "Internal: ECDSA issuer keyset names"),
    "issuer_spx_key_targets": attr.label_list(allow_files = True, doc = "Internal: deduplicated SPX issuer key targets"),
    "issuer_spx_key_indices": attr.int_list(doc = "Internal: target index mapping for issuer_spx_keys"),
    "issuer_spx_key_names": attr.string_list(doc = "Internal: SPX issuer keyset names"),
}

_delegated_offline_presigning_artifacts = rule(
    implementation = _delegated_offline_presigning_artifacts_impl,
    attrs = dict(
        _DELEGATION_KEY_ATTRS,
        srcs = attr.label_list(allow_files = True, doc = "Binary files to generate digests for"),
        manifest = attr.label(allow_single_file = True, mandatory = True, doc = "Delegated manifest for this image"),
    ),
    toolchains = [LOCALTOOLS_TOOLCHAIN],
    doc = "Create Option 2 delegated pre-signing artifacts compatible with offline_signature_attach.",
)

def _delegated_sign_bin_impl(ctx):
    opentitantool = ctx.toolchains[LOCALTOOLS_TOOLCHAIN].tools.opentitantool
    ecdsa_key = _resolve_signing_key_dict(ctx.attr.ecdsa_key, "ecdsa_key")
    rsa_key = _resolve_signing_key_dict(ctx.attr.rsa_key, "rsa_key")
    spx_key = _resolve_signing_key_dict(ctx.attr.spx_key, "spx_key")
    root_ecdsa_key = _resolve_signing_key_dict(ctx.attr.root_ecdsa_key, "root_ecdsa_key")
    root_spx_key = _resolve_signing_key_dict(ctx.attr.root_spx_key, "root_spx_key")
    issuer_ecdsa_keys = _resolve_signing_key_list(
        ctx.attr.issuer_ecdsa_key_targets,
        ctx.attr.issuer_ecdsa_key_indices,
        ctx.attr.issuer_ecdsa_key_names,
        "issuer_ecdsa_keys",
    )
    issuer_spx_keys = _resolve_signing_key_list(
        ctx.attr.issuer_spx_key_targets,
        ctx.attr.issuer_spx_key_indices,
        ctx.attr.issuer_spx_key_names,
        "issuer_spx_keys",
    )

    artifacts = _delegated_presigning_artifacts(
        ctx,
        opentitantool,
        ctx.file.bin,
        ctx.attr.manifest,
        ecdsa_key,
        rsa_key,
        spx_key,
        root_ecdsa_key = root_ecdsa_key,
        root_spx_key = root_spx_key,
        issuer_ecdsa_keys = issuer_ecdsa_keys,
        issuer_spx_keys = issuer_spx_keys,
        keyname_in_filenames = True,
    )

    use_hsm = bool(ecdsa_key and ecdsa_key.ksi and ecdsa_key.ksi.profile != "local")
    if spx_key and spx_key.ksi and spx_key.ksi.profile != "local":
        if not use_hsm:
            fail("Cannot mix a local ecdsa_key with a token/HSM spx_key in delegated sign_bin")

    if use_hsm:
        ksi = ecdsa_key.ksi

        # Matches @opentitan_signing_infra//signing/util.bzl::hsmtool_sign 8-arg ABI:
        # (ctx, tool, digest, ecdsa_key, rsa_key, spxmsg, spx_key, profile)
        ecdsa_sig, _, spx_sig = ksi.sign(
            ctx,
            ksi.tool,
            artifacts.digest,
            ecdsa_key,
            None,
            artifacts.spxmsg,
            spx_key,
            ksi.profile,
        )
    else:
        # Local keysets (profile == "local") and plain key files route directly through
        # LOCALTOOLS_TOOLCHAIN's opentitantool.
        ecdsa_sig = _local_ecdsa_sign(ctx, opentitantool, artifacts.digest, ecdsa_key) if ecdsa_key else None
        spx_sig = _local_spx_sign(ctx, opentitantool, artifacts.spxmsg, spx_key) if (spx_key and artifacts.spxmsg) else None

    signed = _post_signing_attach(ctx, opentitantool, artifacts.pre, ecdsa_sig, spx_sig)
    return [
        DefaultInfo(files = depset([signed]), data_runfiles = ctx.runfiles(files = [signed])),
    ]

_delegated_sign_bin = rule(
    implementation = _delegated_sign_bin_impl,
    attrs = dict(
        _DELEGATION_KEY_ATTRS,
        bin = attr.label(allow_single_file = True, mandatory = True, doc = "Unsigned input binary"),
        manifest = attr.label(allow_single_file = True, mandatory = True, doc = "Delegated manifest"),
    ),
    toolchains = [LOCALTOOLS_TOOLCHAIN],
    doc = "Sign a binary with an Option 2 delegation chain (1-tier or 2-tier, ECDSA or Hybrid SPX).",
)

def _normalize_single_key(val):
    if val == None:
        return None
    if type(val) == "string" or type(val) == "Label":
        return {val: ""}
    return val

def _split_key_list(items, attr_name):
    targets = []
    target_to_idx = {}
    indices = []
    names = []
    for item in items:
        if type(item) == "dict":
            if len(item) != 1:
                fail("Each dict entry in {} must have exactly one {{keyset: name}} pair".format(attr_name))
            label, name = item.items()[0]
        else:
            label, name = item, ""
        key_id = str(label)
        if key_id not in target_to_idx:
            target_to_idx[key_id] = len(targets)
            targets.append(label)
        indices.append(target_to_idx[key_id])
        names.append(name)
    return targets, indices, names

def offline_presigning_artifacts(
        name,
        srcs = [],
        root_ecdsa_key = None,
        root_spx_key = None,
        issuer_ecdsa_keys = [],
        issuer_spx_keys = [],
        **kwargs):
    """Generate pre-signing artifacts for offline signing (Direct Boot or Option 2 Delegated)."""
    filtered_target = "_{}_filtered_binary_srcs_internal".format(name)
    _filter_binary_srcs(
        name = filtered_target,
        srcs = srcs,
        testonly = kwargs.get("testonly", False),
        visibility = ["//visibility:private"],
    )

    if root_ecdsa_key == None and root_spx_key == None and not issuer_ecdsa_keys and not issuer_spx_keys:
        return _wrapped_offline_presigning_artifacts(
            name = name,
            srcs = [":{}".format(filtered_target)],
            **kwargs
        )

    attrs = dict(kwargs)
    for k in ("ecdsa_key", "rsa_key", "spx_key"):
        if k in attrs:
            attrs[k] = _normalize_single_key(attrs[k])
    if root_ecdsa_key != None:
        attrs["root_ecdsa_key"] = _normalize_single_key(root_ecdsa_key)
    if root_spx_key != None:
        attrs["root_spx_key"] = _normalize_single_key(root_spx_key)
    if issuer_ecdsa_keys:
        t, idx, n = _split_key_list(issuer_ecdsa_keys, "issuer_ecdsa_keys")
        attrs["issuer_ecdsa_key_targets"] = t
        attrs["issuer_ecdsa_key_indices"] = idx
        attrs["issuer_ecdsa_key_names"] = n
    if issuer_spx_keys:
        t, idx, n = _split_key_list(issuer_spx_keys, "issuer_spx_keys")
        attrs["issuer_spx_key_targets"] = t
        attrs["issuer_spx_key_indices"] = idx
        attrs["issuer_spx_key_names"] = n

    return _delegated_offline_presigning_artifacts(
        name = name,
        srcs = [":{}".format(filtered_target)],
        **attrs
    )

def sign_bin(
        name,
        bin,
        manifest,
        ecdsa_key = None,
        rsa_key = None,
        spx_key = None,
        root_ecdsa_key = None,
        root_spx_key = None,
        issuer_ecdsa_keys = [],
        issuer_spx_keys = [],
        **kwargs):
    """Sign a binary with optional Option 2 delegation chain keys."""
    if root_ecdsa_key == None and root_spx_key == None and not issuer_ecdsa_keys and not issuer_spx_keys:
        return _wrapped_sign_bin(
            name = name,
            bin = bin,
            manifest = manifest,
            ecdsa_key = ecdsa_key,
            rsa_key = rsa_key,
            spx_key = spx_key,
            **kwargs
        )

    attrs = dict(kwargs)
    if ecdsa_key != None:
        attrs["ecdsa_key"] = _normalize_single_key(ecdsa_key)
    if rsa_key != None:
        attrs["rsa_key"] = _normalize_single_key(rsa_key)
    if spx_key != None:
        attrs["spx_key"] = _normalize_single_key(spx_key)
    if root_ecdsa_key != None:
        attrs["root_ecdsa_key"] = _normalize_single_key(root_ecdsa_key)
    if root_spx_key != None:
        attrs["root_spx_key"] = _normalize_single_key(root_spx_key)
    if issuer_ecdsa_keys:
        t, idx, n = _split_key_list(issuer_ecdsa_keys, "issuer_ecdsa_keys")
        attrs["issuer_ecdsa_key_targets"] = t
        attrs["issuer_ecdsa_key_indices"] = idx
        attrs["issuer_ecdsa_key_names"] = n
    if issuer_spx_keys:
        t, idx, n = _split_key_list(issuer_spx_keys, "issuer_spx_keys")
        attrs["issuer_spx_key_targets"] = t
        attrs["issuer_spx_key_indices"] = idx
        attrs["issuer_spx_key_names"] = n

    return _delegated_sign_bin(
        name = name,
        bin = bin,
        manifest = manifest,
        **attrs
    )
