# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Generate C and Rust constants from a top's firmware slot spec.

A slot spec is the `string_dict` passed to `opentitan_binary` and
`opentitan_test` exec envs (see `rules/opentitan/exec_env.bzl`). The same
values are also passed to the linker as `_<key>` symbols. These rules expose
them to C and Rust code so that image size limits and NVM offsets have a single
source of truth per top.
"""

load("@rules_rust//rust:defs.bzl", "rust_library")

_LICENSE = [
    "Copyright lowRISC contributors (OpenTitan project).",
    "Licensed under the Apache License, Version 2.0, see LICENSE for details.",
    "SPDX-License-Identifier: Apache-2.0",
]

def _parse(key, value):
    if not key or not key.replace("_", "").isalnum() or not key[0].isalpha():
        fail("slot_spec key '{}' is not a valid identifier".format(key))
    if value.startswith("0x") or value.startswith("0X"):
        val = int(value[2:], 16)
    else:
        val = int(value)
    if val < 0 or val > 0xffffffff:
        fail("slot_spec '{}' value '{}' out of uint32 range".format(key, value))
    return val

def _slot_spec_src_impl(ctx):
    spec = {k: _parse(k, v) for k, v in ctx.attr.slot_spec.items()}
    keys = sorted(spec.keys())
    upper_seen = {}
    for k in keys:
        uk = k.upper()
        if uk in upper_seen:
            fail("slot_spec keys '{}' and '{}' collide when uppercased".format(upper_seen[uk], k))
        upper_seen[uk] = k
    out = ctx.actions.declare_file(ctx.attr.out)
    if ctx.attr.lang == "c":
        guard = "OPENTITAN_HW_TOP_SLOT_SPEC_H_"

        # Use /* ... */ comments: this header is also preprocessed into linker
        # scripts via `clang -E -P -C`, and lld rejects `//` comments.
        lines = ["/* " + l + " */" for l in _LICENSE] + [
            "",
            "/* Generated from the top's Bazel slot_spec. Do not edit. */",
            "",
            "#ifndef " + guard,
            "#define " + guard,
            "",
        ]
        for k in keys:
            # No `u` suffix: this header is also included from assembly and linker scripts.
            lines.append("#define OT_SLOT_SPEC_{} 0x{}".format(
                k.upper(),
                "%x" % spec[k],
            ))
        lines += ["", "#endif /* " + guard + " */", ""]
    else:
        lines = ["// " + l for l in _LICENSE] + [
            "",
            "//! Generated from the top's Bazel slot_spec. Do not edit.",
            "",
        ]
        for k in keys:
            lines.append("pub const {}: u32 = 0x{};".format(k.upper(), "%x" % spec[k]))
        lines.append("")
    ctx.actions.write(out, "\n".join(lines))
    return [DefaultInfo(files = depset([out]))]

_slot_spec_src = rule(
    implementation = _slot_spec_src_impl,
    attrs = {
        "slot_spec": attr.string_dict(doc = "Firmware slot spec."),
        "lang": attr.string(values = ["c", "rust"], mandatory = True),
        "out": attr.string(mandatory = True),
    },
)

def opentitan_slot_spec(name, slot_spec, gen_rust = True, **kwargs):
    """Create `<name>` (C header) and optionally `<name>_rust` from a slot spec.

    The C header is exposed as `hw/top/slot_spec.h` and defines
    `OT_SLOT_SPEC_<KEY>` for every key. When `gen_rust` is True, the Rust crate
    `<name>_rust` defines `pub const <KEY>: u32` for every key.

    Note: Per-target or per-exec_env `slot_spec` overrides do not regenerate
    this top-level header; linker scripts enforce agreement at link time via
    `//hw/top:slot_spec_ld`.

    Args:
      name: Base name of the generated libraries.
      slot_spec: A `string_dict` (or a `select()` of them) of slot spec values.
      gen_rust: Whether to also emit `<name>_rust`.
      **kwargs: Extra attributes (e.g. `visibility`) for the public libraries.
    """
    _slot_spec_src(
        name = name + "_h",
        slot_spec = slot_spec,
        lang = "c",
        out = name + "/slot_spec.h",
        visibility = ["//visibility:private"],
    )
    native.cc_library(
        name = name,
        hdrs = [":" + name + "_h"],
        strip_include_prefix = name,
        include_prefix = "hw/top",
        **kwargs
    )
    if gen_rust:
        _slot_spec_src(
            name = name + "_rs",
            slot_spec = slot_spec,
            lang = "rust",
            out = name + "/slot_spec.rs",
            visibility = ["//visibility:private"],
        )
        rust_library(
            name = name + "_rust",
            srcs = [":" + name + "_rs"],
            crate_name = "ot_slot_spec",
            crate_root = ":" + name + "_rs",
            **kwargs
        )
