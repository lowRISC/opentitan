# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

def flatten(list_of_list):
    """
    Flatten a list of list. This function will work even if some of the
    elements are select() that evaluate to a list.

    Example:
      flatten([[a], [b,c]]) = [a,b,c]
      flatten([select({"bla": [a], []), [x]]) = [a, x] or [x]
    """
    result = []
    for element in list_of_list:
        # Note the use of '+' that handles both lists and select.
        result += element
    return result

def get_override(obj, item, overrides):
    """Get an item from obj unless it exists in overrides.

    Args:
      obj: The object holding the item.
      item: An object path to the desired item (ie: `attr.srcs`).
      overrides: A dict that may contain an override named by the last
                 component of the item path (ie: `srcs`).
    """
    items = item.split(".")
    item = items[-1]
    if item in overrides:
        return overrides.get(item)
    for i in items:
        obj = getattr(obj, i)
    return obj

_unbound = struct(unbound = True)

def get_fallback(obj, item, fallback):
    """Get an item from obj and fall back to `fallback` if falsy.

    Args:
      obj: The object holding the item.
      item: An object path to the desired item (ie: `attr.srcs`).
      fallback: An object that contains a fallback value named by the last
                component of the item path (ie: `srcs`).
    """
    items = item.split(".")
    item = items[-1]
    for i in items:
        obj = getattr(obj, i, _unbound)
    if obj and obj != _unbound:
        return obj
    return getattr(fallback, item)

def get_files(attrs):
    """Get the list of files associated with a list of labels.

    Args:
      attrs: a list of labels with DefaultInfo providers.
    Returns:
      List[File]: the files associated with the labels.
    """
    files = []
    for attr in attrs:
        if DefaultInfo in attr:
            files.extend(attr[DefaultInfo].files.to_list())
        else:
            print("No DefaultInfo in ", attr)
    return files

def assemble_for_test(ctx, name, spec, data_files, opentitantool):
    """Assemble a set of images into a flash binary for testing.

    Args:
      ctx: A context object.
      name: The base name of the output image.
      spec: A list of strings specifying the assembly parameters.
            e.g.: ["rom_ext_path@0x0", "test_path@0x10000"].
      data_files: A list of files needed by the spec.
      opentitantool: The opentitantool executable.
    Returns:
      File: the assembled image.
    """
    image = ctx.actions.declare_file(name + ".img")
    ctx.actions.run(
        outputs = [image],
        inputs = data_files,
        arguments = [
            "--rcfile=",
            "image",
            "assemble",
            "--mirror=false",
            "--output={}".format(image.path),
        ] + spec,
        executable = opentitantool,
    )
    return image

def recursive_format(spec, variables, max_depth = 10):
    """Recursively apply string formatting to a string.

    This function repeatedly applies `str.format()` using the provided
    `variables` until all placeholders are resolved or `max_depth` is
    reached. This is useful for handling nested variable substitutions.

    All `format` placeholders like `{something}` are recursively resolved,
    and escaped sequences `{{` are unescaped only once to `{`.

    Examples:
      "{{ blah }}"                      =>  "{ blah }"
      "{  blah  }",  blah="{{ blah }}"  =>  "{ blah }"
      "{  blah  }",  blah="   blah   "  =>  "   blah   "
      "{  blah  }",  blah="{  blah  }"  =>  error
      "{"                               =>  error

    Args:
      spec: The string to be formatted.
      variables: A dictionary of variables to use for formatting.
      max_depth: The maximum number of times to apply formatting.

    Returns:
      The fully formatted string.

    Raises:
      If the spec cannot be fully evaluated within `max_depth` iterations.
    """
    for _ in range(max_depth):
        spec = spec.replace("{{", "{{{{").replace("}}", "}}}}")
        spec = spec.format(**variables)

    spec_without_escape = spec.replace("{{", "").replace("}}", "")
    if "{" in spec_without_escape or "}" in spec_without_escape:
        fail("RecursionError: the spec cannot be fully evaluated after ", max_depth, " levels: ", spec)

    return spec.format()

PRIMARY_KEY_FIELDS = ("ecdsa_key", "rsa_key", "mldsa_key")

def _has_active_key(key_dict):
    return any([k.label.name != "none_key" for k in (key_dict or {}).keys()])

def resolve_primary_keys(explicit, base, owner_name):
    """Resolve primary signing keys against an optional base mapping.

    Allows implicitly replacing a single inherited primary key when an override
    specifies a new active primary key, preserves single-slot CLEAR_KEY_SET
    inheritance when no active primary key is explicitly supplied, and fails if
    an active override against a multi-key base leaves another active base slot
    unspecified.

    Args:
      explicit: dict[str, dict | None]; primary key attributes declared on the
                target or derived exec_env.
      base: dict[str, dict | None] | None; inherited primary key values, or
            None when there is no base exec_env.
      owner_name: str; label name included in failure diagnostics.
    Returns:
      dict[str, dict | None]: resolved values keyed by PRIMARY_KEY_FIELDS.
    """
    has_explicit_active = any([
        _has_active_key(explicit.get(p))
        for p in PRIMARY_KEY_FIELDS
    ])
    base_active = [
        p
        for p in PRIMARY_KEY_FIELDS
        if base and _has_active_key(base.get(p))
    ]
    if has_explicit_active:
        if len(base_active) >= 2:
            missing = [p for p in base_active if not explicit.get(p)]
            if missing:
                fail(
                    (
                        "{}: overriding a primary key on a multi-key base ({}) " +
                        "requires explicitly setting or clearing (with " +
                        "CLEAR_KEY_SET): {}"
                    ).format(
                        owner_name,
                        ", ".join(base_active),
                        ", ".join(missing),
                    ),
                )
        return {p: explicit.get(p) for p in PRIMARY_KEY_FIELDS}

    resolved = {}
    for p in PRIMARY_KEY_FIELDS:
        val = explicit.get(p)
        resolved[p] = val if (val or not base) else base.get(p)
    return resolved
