# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@opentitan_signing_infra//signing:defs.bzl", "KeySetInfo")
load("//rules:const.bzl", "CONST", "hex")

_SEL_DEVICE_ID = 1
_SEL_MANUF_STATE_CREATOR = (1 << 8)
_SEL_MANUF_STATE_OWNER = (1 << 9)
_SEL_LIFE_CYCLE_STATE = (1 << 10)

def product_expr(name, mask, value):
    """Create a Product Expression JSON object.

    Args:
        name: The name of the product expression (unused).
        mask: The mask for the product expression.
        value: The value for the product expression.
    Returns:
        A dictionary representing the product expression.
    """
    return {
        "mask": mask,
        "value": value,
    }

def integrator_specific_firmware_binding(name, strike_mask, product_exprs):
    """Create an Integrator Specific Firmware Block (ISFB) JSON object.

    Args:
        name: The name of the ISFB (unused).
        strike_mask: The strike mask for the ISFB.
        product_exprs: A list of product expressions for the ISFB.

    Returns:
        A JSON string representing the ISFB.
    """
    isfb = {}

    if strike_mask:
        isfb["strike_mask"] = strike_mask

    if product_exprs:
        if len(product_exprs) > 16:
            fail("Too many product expressions ({}), maximum is 16.".format(len(product_exprs)))

        isfb["product_expr"] = product_exprs

    return json.encode(isfb)

def isfb_erase_allowed_policy(name, erase_allowed):
    """Create an ISFB Erase Allowed Policy JSON object.

    Args:
        name: The name of the policy (unused).
        erase_allowed: A boolean indicating if erasing is allowed.

    Returns:
        A JSON string representing the policy.
    """
    return json.encode({"erase_allowed": erase_allowed})

def delegation_cert(
        target_identifier,
        delegate_public_key = None,
        cert_type = None,
        version = CONST.DELEGATION.VERSION_1,
        issuer_key_id = 0,
        delegate_key_alg = "EcdsaP256",
        min_security_version = 0,
        max_security_version = CONST.DELEGATION.MAX_SECURITY_VERSION_CAP,
        allowed_slots = CONST.DELEGATION.ALLOWED_SLOTS_BOTH,
        expiration_epoch = None,
        usage_constraint = CONST.DELEGATION.USAGE_CONSTRAINT_CAPABILITY_MASK,
        required_selector_bits = 0,
        device_id = None,
        manuf_state_creator = 0,
        manuf_state_owner = 0,
        life_cycle_state = 0,
        key_domain = 0,
        key_diversifier = None,
        issuer_signature = None):
    """Create an Option 2 Delegation Certificate dictionary for `delegation_chain`.

    Follows Base Delegation RFC Section 4.1.1 defaults. `delegate_public_key` may be
    omitted if populated via `delegate_ecdsa_keys` on `manifest(...)`.

    Args:
        target_identifier: Mandatory non-zero target stage identifier (`"OTRE"`,
            `"OTB0"`, or integer/0x-hex string).
        delegate_public_key: Optional raw key dict (`{"x": ..., "y": ...}`) or path string.
        cert_type: Optional certificate type (`"INTR"`, `"LEAF"`, or u32/hex; inferred by
            position if omitted).
        version: Certificate schema version (default `1`).
        issuer_key_id: Optional issuer key ID (default `0`, auto-populated during signing).
        delegate_key_alg: Key algorithm (`"EcdsaP256"`, `"HybridSpxPure"`,
            `"HybridSpxPrehash"`, or u32/hex).
        min_security_version: Minimum allowed payload `security_version` (default `0`).
        max_security_version: Maximum allowed payload `security_version`
            (default `0xFFFFFFFD`).
        allowed_slots: Allowed boot slot mask (`0x1`=A, `0x2`=B, `0x3`=both).
        expiration_epoch: Optional `[low, high]` timestamp pair (default `[0, 0]`).
        usage_constraint: Capability & usage bitmask (default `0x7800`).
        required_selector_bits: Required manifest selector bits mask (default `0`).
            Bits fixed by a parent cert (including Bit 11 `lock_key_diversifier`)
            MUST be retained by Tier-2 child certs (Base RFC Section 4.3.4).
        device_id: Optional 8-word list of `device_id` constraints (default all zeros).
        manuf_state_creator: Creator manufacturing state constraint (default `0`).
        manuf_state_owner: Owner manufacturing state constraint (default `0`).
        life_cycle_state: Hardware LC state constraint (default `0`).
        key_domain: Key domain (`"Prod"`, `"Dev"`, `"Test"`, or u32/hex; default `0`).
            Explicit non-zero `key_domain` (`"Prod"`, `"Dev"`, or `"Test"`) is
            MANDATORY when `target_identifier == "OTRE"` (Mask ROM Companion RFC Section 3);
            `0` wildcard inheritance is only valid for `"OTB0"` (BL0).
        key_diversifier: Optional 7-word key diversifier list (default all zeros).
        issuer_signature: Optional pre-signed raw ECDSA sig dict or path string.
    Returns:
        A dictionary representing the delegation certificate specification.
    """
    cert = {
        "version": version,
        "issuer_key_id": issuer_key_id,
        "delegate_key_alg": delegate_key_alg,
        "target_identifier": target_identifier,
        "min_security_version": min_security_version,
        "max_security_version": max_security_version,
        "allowed_slots": allowed_slots,
        "expiration_epoch": expiration_epoch if expiration_epoch != None else [0, 0],
        "usage_constraint": usage_constraint,
        "required_selector_bits": required_selector_bits,
        "device_id": device_id if device_id != None else [0] * 8,
        "manuf_state_creator": manuf_state_creator,
        "manuf_state_owner": manuf_state_owner,
        "life_cycle_state": life_cycle_state,
        "key_domain": key_domain,
        "key_diversifier": key_diversifier if key_diversifier != None else [0] * 7,
    }
    if cert_type != None:
        cert["cert_type"] = cert_type
    if delegate_public_key != None:
        cert["delegate_public_key"] = delegate_public_key
    if issuer_signature != None:
        cert["issuer_signature"] = issuer_signature
    return cert

def delegation_chain(certs):
    """Create a packed Option 2 `DLGC` (`delegation_chain`) JSON string.

    Args:
        certs: A list of 1 or 2 certificate dicts created by `delegation_cert(...)`.
    Returns:
        A JSON string suitable for the `delegation_chain` attribute of `manifest(...)`.
    """
    return json.encode({"certs": certs})

def delegation_spx_entry(delegate_spx_key = None, signature = None):
    """Create a single Option 2 `DLGS` companion entry dict for `delegation_chain_spx`."""
    entry = {}
    if delegate_spx_key != None:
        entry["delegate_spx_key"] = delegate_spx_key
    if signature != None:
        entry["signature"] = signature
    return entry

def delegation_chain_spx(entries):
    """Create a packed Option 2 `DLGS` (`delegation_chain_spx`) JSON string.

    Args:
        entries: A list of 1 or 2 entry dicts created by `delegation_spx_entry(...)`.
    Returns:
        A JSON string suitable for the `delegation_chain_spx` attribute of `manifest(...)`.
    """
    return json.encode({"entries": entries})

def _resolve_manifest_key_file(target, key_name, attr_name):
    """Resolve a single key File from either a `KeySetInfo` target or a file `DefaultInfo`."""
    if KeySetInfo in target:
        ksi = target[KeySetInfo]
        name = ksi.selected_key if ksi.selected_key else key_name
        if not name:
            fail("Keyset target {} in {} requires a key name".format(target.label, attr_name))
        if name.isdigit():
            name = ksi.keys.keys()[int(name)]
        if name not in ksi.keys:
            fail("Key '{}' not found in keyset {} (available: {})".format(name, target.label, ksi.keys.keys()))
        return ksi.keys[name]
    files = target[DefaultInfo].files.to_list()
    if len(files) != 1:
        fail("Expected label {} in {} to refer to exactly one file".format(target.label, attr_name))
    return files[0]

def _resolve_manifest_key_dict(key_dict, attr_name):
    if not key_dict:
        return None
    if len(key_dict) != 1:
        fail("Expected exactly one key/value pair for {}".format(attr_name))
    target, key_name = key_dict.items()[0]
    return _resolve_manifest_key_file(target, key_name, attr_name)

def _resolve_manifest_key_list(targets, indices, names, attr_name):
    if len(indices) != len(names):
        fail("Internal mismatch between {} indices ({}) and names ({})".format(
            attr_name,
            len(indices),
            len(names),
        ))
    return [_resolve_manifest_key_file(targets[indices[i]], names[i], attr_name) for i in range(len(indices))]

def _manifest_impl(ctx):
    mf = {}
    mf_version = {}

    # All the easy parameters are simple assignments
    if ctx.attr.signature:
        mf["signature"] = ctx.attr.signature
    if ctx.attr.modulus:
        mf["modulus"] = ctx.attr.modulus
    if ctx.attr.identifier:
        mf["identifier"] = ctx.attr.identifier
    if ctx.attr.length:
        mf["length"] = ctx.attr.length
    if ctx.attr.version_major:
        mf["version_major"] = ctx.attr.version_major
    if ctx.attr.version_minor:
        mf["version_minor"] = ctx.attr.version_minor
    if ctx.attr.security_version:
        mf["security_version"] = ctx.attr.security_version
    if ctx.attr.timestamp:
        mf["timestamp"] = ctx.attr.timestamp
    if ctx.attr.max_key_version:
        mf["max_key_version"] = ctx.attr.max_key_version
    if ctx.attr.code_start:
        mf["code_start"] = ctx.attr.code_start
    if ctx.attr.code_end:
        mf["code_end"] = ctx.attr.code_end
    if ctx.attr.entry_point:
        mf["entry_point"] = ctx.attr.entry_point

    if ctx.attr.manifest_version_major:
        mf_version["major"] = ctx.attr.manifest_version_major
    if ctx.attr.manifest_version_minor:
        mf_version["minor"] = ctx.attr.manifest_version_minor
    if mf_version:
        mf["manifest_version"] = mf_version

    # Address Translation is a bool, but encoded as an int so we can have
    # a special value mean "unset" and so we can set to non-standard values
    # for testing.
    if ctx.attr.address_translation:
        mf["address_translation"] = ctx.attr.address_translation

    # The binding_value, if provided, must be exactly 8 words.
    if ctx.attr.binding_value:
        if len(ctx.attr.binding_value) != 8:
            fail("The binding_value must be exactly 8 words.")
        mf["binding_value"] = [v for v in ctx.attr.binding_value]

    # The selector_bits are set based on the values of the usage_constraints.
    uc = {}
    selector_bits = 0
    device_id = list(ctx.attr.device_id)
    if len(device_id) > 8:
        fail("The device_id must be 8 words or fewer.")

    # Extend the device_id to 8 words, then set the selector_bits for each
    # non-default word.
    if len(device_id) < 8:
        device_id.extend([hex(CONST.DEFAULT_USAGE_CONSTRAINTS)] * (8 - len(device_id)))
    for i, d in enumerate(device_id):
        if d != hex(CONST.DEFAULT_USAGE_CONSTRAINTS):
            selector_bits |= _SEL_DEVICE_ID << i
        device_id[i] = d
    uc["device_id"] = device_id

    # Set the selector bits for the remaining non-default values.
    if ctx.attr.manuf_state_creator:
        uc["manuf_state_creator"] = ctx.attr.manuf_state_creator
        selector_bits |= _SEL_MANUF_STATE_CREATOR
    else:
        uc["manuf_state_creator"] = hex(CONST.DEFAULT_USAGE_CONSTRAINTS)

    if ctx.attr.manuf_state_owner:
        uc["manuf_state_owner"] = ctx.attr.manuf_state_owner
        selector_bits |= _SEL_MANUF_STATE_OWNER
    else:
        uc["manuf_state_owner"] = hex(CONST.DEFAULT_USAGE_CONSTRAINTS)

    if ctx.attr.life_cycle_state:
        uc["life_cycle_state"] = ctx.attr.life_cycle_state
        selector_bits |= _SEL_LIFE_CYCLE_STATE
    else:
        uc["life_cycle_state"] = hex(CONST.DEFAULT_USAGE_CONSTRAINTS)

    # If the user supplied selector_bits, check if they make sense.
    if ctx.attr.selector_bits:
        # If they don't match, fail unless explicitly permitted to set a
        # bad value.
        if int(ctx.attr.selector_bits, base = 16) != selector_bits and ctx.attr.selector_mismatch_is_failure:
            fail("User provided selector_bits ({}) don't match computed selector_bits ({})".format(ctx.attr.selector_bits, selector_bits))
        uc["selector_bits"] = ctx.attr.selector_bits
    else:
        uc["selector_bits"] = selector_bits

    mf["usage_constraints"] = uc

    # Since the ROM / ROM_EXT definitions hardcode a single extension per slot,
    # the order of these extensions must follow the `MANIFEST_EXTENSIONS` table
    # defined in `/sw/device/silicon_creator/lib/manifest.h`.
    # Option 2 fixes slot 8 for `DLGC` (`delegation_cert`) and slot 9 for `DLGS`
    # (`delegation_cert_spx`). Unused entries are cleared by `drop_null_extensions`.
    extensions = [e or None for e in ctx.attr.extensions] if ctx.attr.extensions else [
        "spx_key",
        "spx_signature",
        "secver_write",
        "isfb",
        "isfb_erase",
        "owner_transfer_blob",
        "mldsa87_key",
        "mldsa87_signature",
        "delegation_cert",
        "delegation_cert_spx",
        None,
        None,
        None,
        None,
        None,
    ]

    manifest_dependent_files = []
    if ctx.file.owner_transfer_block:
        manifest_dependent_files.append(ctx.file.owner_transfer_block)
        if ctx.file.owner_transfer_detached_signature:
            manifest_dependent_files.append(ctx.file.owner_transfer_detached_signature)
    if ctx.files.delegation_key_files:
        manifest_dependent_files.extend(ctx.files.delegation_key_files)

    mf["extensions"] = extensions
    mf["extension_params"] = []

    if ctx.file.owner_transfer_block:
        params = {
            "owner_block": ctx.file.owner_transfer_block.path,
        }
        if ctx.file.owner_transfer_detached_signature:
            params["detached_signature"] = ctx.file.owner_transfer_detached_signature.path
        mf["extension_params"].append({
            "owner_transfer_blob": params,
        })

    if ctx.attr.integrator_specific_firmware_binding:
        mf["extension_params"].append(
            {
                "integrator_specific_firmware_binding": json.decode(ctx.attr.integrator_specific_firmware_binding),
            },
        )

    secver_write = ctx.attr.secver_write
    if secver_write == "none":
        # nothing to do
        pass
    elif secver_write in ("false", "true"):
        mf["extension_params"].append(
            {
                "secver_write": {
                    "secver_write": json.decode(secver_write),
                },
            },
        )
    else:
        fail("Unknown value for secver_write:", secver_write)

    if ctx.attr.isfb_erase_allowed_policy:
        mf["extension_params"].append(
            {
                "isfb_erase_policy": json.decode(ctx.attr.isfb_erase_allowed_policy),
            },
        )

    # Option 2 packed DLGC delegation chain (`entries[8]`).
    if ctx.attr.delegation_chain:
        decoded_chain = json.decode(ctx.attr.delegation_chain)
        if type(decoded_chain) == "list":
            chain_obj = {"certs": decoded_chain}
        else:
            chain_obj = dict(decoded_chain)
        certs = [dict(c) for c in chain_obj.get("certs", [])]

        delegate_ecdsa_files = _resolve_manifest_key_list(
            ctx.attr.delegate_ecdsa_key_targets,
            ctx.attr.delegate_ecdsa_key_indices,
            ctx.attr.delegate_ecdsa_key_names,
            "delegate_ecdsa_keys",
        )
        if delegate_ecdsa_files:
            if len(delegate_ecdsa_files) != len(certs):
                fail("delegate_ecdsa_keys length ({}) must match delegation_chain certs length ({})".format(
                    len(delegate_ecdsa_files),
                    len(certs),
                ))
            for i, key_file in enumerate(delegate_ecdsa_files):
                manifest_dependent_files.append(key_file)
                if "delegate_public_key" not in certs[i]:
                    certs[i]["delegate_public_key"] = key_file.path

        if ctx.files.delegation_ecdsa_signatures:
            if len(ctx.files.delegation_ecdsa_signatures) > len(certs):
                fail("Too many delegation_ecdsa_signatures ({}) for {} certs".format(
                    len(ctx.files.delegation_ecdsa_signatures),
                    len(certs),
                ))
            for i, sig_file in enumerate(ctx.files.delegation_ecdsa_signatures):
                manifest_dependent_files.append(sig_file)
                certs[i]["issuer_signature"] = sig_file.path

        chain_obj["certs"] = certs

        root_ecdsa_file = _resolve_manifest_key_dict(ctx.attr.root_ecdsa_key, "root_ecdsa_key")
        if root_ecdsa_file:
            manifest_dependent_files.append(root_ecdsa_file)
            chain_obj["root_ecdsa_key"] = root_ecdsa_file.path

        issuer_ecdsa_files = _resolve_manifest_key_list(
            ctx.attr.issuer_ecdsa_key_targets,
            ctx.attr.issuer_ecdsa_key_indices,
            ctx.attr.issuer_ecdsa_key_names,
            "issuer_ecdsa_keys",
        )
        if issuer_ecdsa_files:
            manifest_dependent_files.extend(issuer_ecdsa_files)
            chain_obj["issuer_ecdsa_keys"] = [f.path for f in issuer_ecdsa_files]

        mf["extension_params"].append({
            "delegation_chain": chain_obj,
        })

    # Option 2 packed DLGS Hybrid SPX companion container (`entries[9]`).
    delegate_spx_files = _resolve_manifest_key_list(
        ctx.attr.delegate_spx_key_targets,
        ctx.attr.delegate_spx_key_indices,
        ctx.attr.delegate_spx_key_names,
        "delegate_spx_keys",
    )
    if ctx.attr.delegation_chain_spx or delegate_spx_files:
        if ctx.attr.delegation_chain_spx:
            decoded_spx = json.decode(ctx.attr.delegation_chain_spx)
            if type(decoded_spx) == "list":
                spx_obj = {"entries": decoded_spx}
            else:
                spx_obj = dict(decoded_spx)
            entries = [dict(e) for e in spx_obj.get("entries", [])]
        else:
            spx_obj = {}
            entries = [{} for _ in delegate_spx_files]

        if delegate_spx_files:
            if len(delegate_spx_files) != len(entries):
                fail("delegate_spx_keys length ({}) must match delegation_chain_spx entries length ({})".format(
                    len(delegate_spx_files),
                    len(entries),
                ))
            for i, key_file in enumerate(delegate_spx_files):
                manifest_dependent_files.append(key_file)
                if "delegate_spx_key" not in entries[i]:
                    entries[i]["delegate_spx_key"] = key_file.path

        if ctx.files.delegation_spx_signatures:
            if len(ctx.files.delegation_spx_signatures) > len(entries):
                fail("Too many delegation_spx_signatures ({}) for {} entries".format(
                    len(ctx.files.delegation_spx_signatures),
                    len(entries),
                ))
            for i, sig_file in enumerate(ctx.files.delegation_spx_signatures):
                manifest_dependent_files.append(sig_file)
                entries[i]["signature"] = sig_file.path

        spx_obj["entries"] = entries

        root_spx_file = _resolve_manifest_key_dict(ctx.attr.root_spx_key, "root_spx_key")
        if root_spx_file:
            manifest_dependent_files.append(root_spx_file)
            spx_obj["root_spx_key"] = root_spx_file.path

        issuer_spx_files = _resolve_manifest_key_list(
            ctx.attr.issuer_spx_key_targets,
            ctx.attr.issuer_spx_key_indices,
            ctx.attr.issuer_spx_key_names,
            "issuer_spx_keys",
        )
        if issuer_spx_files:
            manifest_dependent_files.extend(issuer_spx_files)
            spx_obj["issuer_spx_keys"] = [f.path for f in issuer_spx_files]

        mf["extension_params"].append({
            "delegation_chain_spx": spx_obj,
        })

    file = ctx.actions.declare_file("{}.json".format(ctx.attr.name))
    ctx.actions.write(file, json.encode_indent(mf))
    return [
        DefaultInfo(
            files = depset([file]),
            data_runfiles = ctx.runfiles(files = [file] + manifest_dependent_files),
        ),
    ]

_manifest = rule(
    implementation = _manifest_impl,
    # Manifest attrs are supplied as strings due to Bazel limiting int types to 32-bit signed integers
    attrs = {
        "signature": attr.string(doc = "Image signature as a 0x-prefixed hex-encoded string"),
        "modulus": attr.string(doc = "Signing key modulus as a 0x-prefixed hex-encoded string"),
        "selector_bits": attr.string(doc = "Usage constraint selector bits as a 0x-prefixed hex-encoded string"),
        "selector_mismatch_is_failure": attr.bool(default = True, doc = "A mismatch in computed selector bits is a failure"),
        "device_id": attr.string_list(doc = "Usage constraint device ID as a 0x-prefixed hex-encoded string"),
        "manuf_state_creator": attr.string(doc = "Usage constraint for silicon creator manufacturing status as a 0x-prefixed hex-encoded string"),
        "manuf_state_owner": attr.string(doc = "Usage constraint for silicon owner manufacturing status as a 0x-prefixed hex-encoded string"),
        "life_cycle_state": attr.string(doc = "Usage constraint for life cycle status as a 0x-prefixed hex-encoded string"),
        "address_translation": attr.string(doc = "Whether this image uses address translation as a 0x-prefixed hex-encoded string"),
        "identifier": attr.string(doc = "Manifest identifier as a 0x-prefixed hex-encoded string"),
        "manifest_version_major": attr.string(doc = "Manifest major version as a 0x-prefixed hex-encoded string"),
        "manifest_version_minor": attr.string(doc = "Manifest minor version as a 0x-prefixed hex-encoded string"),
        "length": attr.string(doc = "Length of this image as a 0x-prefixed hex-encoded string"),
        "version_major": attr.string(doc = "Image major version as a 0x-prefixed hex-encoded string"),
        "version_minor": attr.string(doc = "Image minor version as a 0x-prefixed hex-encoded string"),
        "security_version": attr.string(doc = "Security version for anti-rollback protection as a 0x-prefixed hex-encoded string"),
        "timestamp": attr.string(doc = "Unix timestamp of the image as a 0x-prefixed hex-encoded string"),
        "binding_value": attr.string_list(doc = "Binding value used by key manager to derive secrets as a 0x-prefixed hex-encoded string"),
        "max_key_version": attr.string(doc = "Maximum allowed version for keys generated at the next boot stage as a 0x-prefixed hex-encoded string"),
        "code_start": attr.string(doc = "Start offset of the executable region in the image as a 0x-prefixed hex-encoded string"),
        "code_end": attr.string(doc = "End offset of the executable region in the image as a 0x-prefixed hex-encoded string"),
        "entry_point": attr.string(doc = "Offset of the first instruction in the image as a 0x-prefixed hex-encoded string"),
        "extensions": attr.string_list(doc = "Names of the manifest extensions as an array of strings"),
        "integrator_specific_firmware_binding": attr.string(doc = "Create an Integrator Specific Firmware Block (ISFB) JSON object"),
        "isfb_erase_allowed_policy": attr.string(doc = "Create an ISFB Erase Allowed Policy JSON object"),
        "secver_write": attr.string(default = "none", values = ["none", "false", "true"], doc = "Add the secver_write extension with the specified value"),
        "owner_transfer_block": attr.label(allow_single_file = True, doc = "The owner block file to include for transfer"),
        "owner_transfer_detached_signature": attr.label(allow_single_file = True, doc = "The detached signature of the owner block"),
        "delegation_chain": attr.string(doc = "JSON string for Option 2 packed DLGC delegation chain (use delegation_chain(...))"),
        "delegation_chain_spx": attr.string(doc = "JSON string for Option 2 packed DLGS Hybrid SPX companion chain (use delegation_chain_spx(...))"),
        "delegate_ecdsa_key_targets": attr.label_list(allow_files = True, doc = "Internal: deduplicated targets for delegate_ecdsa_keys"),
        "delegate_ecdsa_key_indices": attr.int_list(doc = "Internal: target index mapping for delegate_ecdsa_keys"),
        "delegate_ecdsa_key_names": attr.string_list(doc = "Internal: keyset names for delegate_ecdsa_keys"),
        "delegate_spx_key_targets": attr.label_list(allow_files = True, doc = "Internal: deduplicated targets for delegate_spx_keys"),
        "delegate_spx_key_indices": attr.int_list(doc = "Internal: target index mapping for delegate_spx_keys"),
        "delegate_spx_key_names": attr.string_list(doc = "Internal: keyset names for delegate_spx_keys"),
        "root_ecdsa_key": attr.label_keyed_string_dict(
            providers = [[KeySetInfo], [DefaultInfo]],
            allow_files = True,
            doc = "Tier-0 Root ECDSA key (file label or {keyset: name}) for delegated manifest",
        ),
        "root_spx_key": attr.label_keyed_string_dict(
            providers = [[KeySetInfo], [DefaultInfo]],
            allow_files = True,
            doc = "Tier-0 Root SPX key (file label or {keyset: name}) for Hybrid SPX delegated manifest",
        ),
        "issuer_ecdsa_key_targets": attr.label_list(allow_files = True, doc = "Internal: deduplicated targets for issuer_ecdsa_keys"),
        "issuer_ecdsa_key_indices": attr.int_list(doc = "Internal: target index mapping for issuer_ecdsa_keys"),
        "issuer_ecdsa_key_names": attr.string_list(doc = "Internal: keyset names for issuer_ecdsa_keys"),
        "issuer_spx_key_targets": attr.label_list(allow_files = True, doc = "Internal: deduplicated targets for issuer_spx_keys"),
        "issuer_spx_key_indices": attr.int_list(doc = "Internal: target index mapping for issuer_spx_keys"),
        "issuer_spx_key_names": attr.string_list(doc = "Internal: keyset names for issuer_spx_keys"),
        "delegation_ecdsa_signatures": attr.label_list(allow_files = True, doc = "Optional pre-signed detached ECDSA certificate signatures for certs[0..N]"),
        "delegation_spx_signatures": attr.label_list(allow_files = True, doc = "Optional pre-signed detached SPX certificate signatures for dlgs.entries[0..N]"),
        "delegation_key_files": attr.label_list(allow_files = True, doc = "Additional key or signature files referenced by path in delegation JSON"),
    },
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

def manifest(d):
    attrs = dict(d)
    for single_attr in ("root_ecdsa_key", "root_spx_key"):
        if single_attr in attrs:
            attrs[single_attr] = _normalize_single_key(attrs[single_attr])
    for list_attr, target_attr, idx_attr, name_attr in (
        ("delegate_ecdsa_keys", "delegate_ecdsa_key_targets", "delegate_ecdsa_key_indices", "delegate_ecdsa_key_names"),
        ("delegate_spx_keys", "delegate_spx_key_targets", "delegate_spx_key_indices", "delegate_spx_key_names"),
        ("issuer_ecdsa_keys", "issuer_ecdsa_key_targets", "issuer_ecdsa_key_indices", "issuer_ecdsa_key_names"),
        ("issuer_spx_keys", "issuer_spx_key_targets", "issuer_spx_key_indices", "issuer_spx_key_names"),
    ):
        if list_attr in attrs:
            items = attrs.pop(list_attr)
            if items:
                t, idx, n = _split_key_list(items, list_attr)
                attrs[target_attr] = t
                attrs[idx_attr] = idx
                attrs[name_attr] = n
    _manifest(**attrs)
    return attrs["name"]
