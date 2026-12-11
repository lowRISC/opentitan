# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@bazel_skylib//lib:types.bzl", "types")
load("@lowrisc_opentitan//rules/opentitan:providers.bzl", "OpenTitanBinaryInfo", "get_one_binary_file")
load("@lowrisc_opentitan//rules/opentitan:transform.bzl", "rram_otp_image")
load(
    "@lowrisc_opentitan//rules/opentitan:util.bzl",
    "PRIMARY_KEY_FIELDS",
    "get_fallback",
    "get_files",
    "resolve_primary_keys",
)
load("//rules/opentitan:toolchain.bzl", "LOCALTOOLS_TOOLCHAIN")

# ExecEnvInfo provider fields and whether the field is required.
_FIELDS = {
    "design": ("attr.design", True),
    "exec_env": ("attr.exec_env", False),
    "libs": ("attr.libs", True),
    "linker_script": ("attr.linker_script", False),
    "ecdsa_key": ("attr.ecdsa_key", False),
    "rsa_key": ("attr.rsa_key", False),
    "spx_key": ("attr.spx_key", False),
    "mldsa_key": ("attr.mldsa_key", False),
    "manifest": ("attr.manifest", False),
    "rom": ("attr.rom", False),
    "rom_ext": ("attr.rom_ext", False),
    "otp": ("file.otp", False),
    "mmi": ("file.mmi", False),
    "bitstream": ("file.base_bitstream", False),
    "args": ("attr.args", False),
    "test_cmd": ("attr.test_cmd", False),
    "param": ("attr.param", False),
    "data": ("attr.data", False),
    "extract_sw_logs": ("attr.extract_sw_logs", False),
    "otp_mmap": ("file.otp_mmap", False),
    "top_gen_hjson": ("file.top_gen_hjson", False),
    "top_secret_cfg": ("file.top_secret_cfg", False),
    "otp_data_perm": ("attr.otp_data_perm", False),
    "flash_scramble_tool": ("attr.flash_scramble_tool", False),
    "rram_scramble_tool": ("attr.rram_scramble_tool", False),
    "openocd": ("attr.openocd", False),
    "openocd_adapter_config": ("attr.openocd_adapter_config", False),
    "slot_spec": ("attr.slot_spec", False),
}

_NESTED_FIELDS = {
    "param": True,
}

ExecEnvInfo = provider(
    doc = "Execution Environment Info",
)

_unbound = struct(unbound = True)

def getattr_path(obj, path, defval = _unbound):
    """Gets a named item from an object hierarchy.

    This function is like `getattr`, but it walks an object path instead of
    retrieving a single item.

    Args:
      obj: The root of an object hierarchy.
      path: An object path to the desired attribute (e.g. attr.srcs).
      defval: An optional default value if the item is not found.
    Returns:
      The requested object or defval.
    """
    path = path.split(".")
    item = path.pop(-1)
    for p in path:
        obj = getattr(obj, p, None)
    val = getattr(obj, item, defval)
    if val == _unbound:
        fail("Item '{}' not found in object".format(path))
    return val

def exec_env_as_dict(ctx):
    """Initialize provider fields, possibly inheriting from a base provider.

    This function will return a dict of ExecEnvInfo provider fields, preferring
    the values in the `ctx` object and falling back to the base provider (if given).

    Args:
      ctx: The rule context.
    Returns:
      dict: A dict of items to initialize in the ExecEnvInfo provider.
    """
    base = ctx.attr.base
    if base:
        base = base[ExecEnvInfo]
    tc = ctx.toolchains[LOCALTOOLS_TOOLCHAIN]
    result = {
        "_opentitantool": tc.tools.opentitantool,
    }
    resolved_primary_keys = resolve_primary_keys(
        {p: getattr_path(ctx, _FIELDS[p][0]) for p in PRIMARY_KEY_FIELDS},
        {p: getattr(base, p) for p in PRIMARY_KEY_FIELDS} if base else None,
        ctx.attr.name,
    )
    for field, (path, required) in _FIELDS.items():
        val = getattr_path(ctx, path)
        if field in resolved_primary_keys:
            val = resolved_primary_keys[field]
        elif _NESTED_FIELDS.get(field, False) and base:
            merged_val = dict(getattr(base, field) or {})
            merged_val.update(val or {})
            val = merged_val
        elif not val and base:
            # If the value doesn't exist in the context object, get the
            # value from the base provider (if present).
            val = getattr(base, field)

        if required and not val:
            fail("No value for required field {} in {}".format(field, ctx.attr.name))

        result[field] = val

    return result

def exec_env_common_attrs(**kwargs):
    """Common attributes for rules creating ExecEnvInfo providers."""
    return {
        "base": attr.label(
            default = kwargs.get("base"),
            providers = [ExecEnvInfo],
            doc = "Base execution environment used to initialize this environment",
        ),
        "design": attr.string(
            default = kwargs.get("design", ""),
            doc = "Top-level hardware design name (e.g. `earlgrey`)",
        ),
        "exec_env": attr.string(
            default = kwargs.get("exec_env", "{name}"),
            doc = "Name of the execution environment (e.g. `fpga_cw340`)",
        ),
        "libs": attr.label_list(
            default = kwargs.get("libs", []),
            providers = [CcInfo],
            doc = "Libraries providing environment-specific constants",
        ),
        "linker_script": attr.label(
            default = kwargs.get("linker_script"),
            providers = [CcInfo],
            doc = "Library providing the environment-specific linker script",
        ),
        "ecdsa_key": attr.label_keyed_string_dict(
            default = kwargs.get("ecdsa_key", {}),
            allow_files = True,
            doc = "ECDSA key to sign images",
        ),
        "rsa_key": attr.label_keyed_string_dict(
            default = kwargs.get("rsa_key", {}),
            allow_files = True,
            doc = "RSA key to sign images",
        ),
        "spx_key": attr.label_keyed_string_dict(
            default = kwargs.get("spx_key", {}),
            allow_files = True,
            doc = "SPX key to sign images",
        ),
        "mldsa_key": attr.label_keyed_string_dict(
            default = kwargs.get("mldsa_key", {}),
            allow_files = True,
            doc = "ML-DSA key to sign images",
        ),
        "manifest": attr.label(
            default = kwargs.get("manifest"),
            allow_single_file = True,
            doc = "Manifest used when signing images",
        ),
        "rom": attr.label(
            default = kwargs.get("rom"),
            allow_files = True,
            doc = "ROM image to use in this environment",
        ),
        "rom_ext": attr.label(
            default = kwargs.get("rom_ext"),
            allow_files = True,
            doc = "ROM_EXT image to use in this environment",
        ),
        "slot_spec": attr.string_dict(
            default = kwargs.get("slot_spec", {}),
            doc = "Firmware slot addresses to use in this environment",
        ),
        "otp": attr.label(
            default = kwargs.get("otp"),
            allow_single_file = True,
            doc = "OTP image to use in this environment",
        ),
        "mmi": attr.label(
            default = kwargs.get("mmi"),
            allow_single_file = True,
            doc = "Memory layout description for splicing",
        ),
        "base_bitstream": attr.label(
            default = kwargs.get("base_bitstream"),
            allow_single_file = True,
            doc = "Bitstream to use in this environment",
        ),
        "args": attr.string_list(
            default = kwargs.get("args", []),
            doc = "Pre-test_cmd arguments in this environment",
        ),
        "test_cmd": attr.string(
            default = kwargs.get("test_cmd", ""),
            doc = "Command to execute a test in this environment",
        ),
        "param": attr.string_dict(
            default = kwargs.get("param", {}),
            doc = "Additional parameters for this environment or test",
        ),
        "data": attr.label_list(
            default = kwargs.get("data", []),
            allow_files = True,
            cfg = "exec",
            doc = "Additonal dependencies for this environment or test",
        ),
        "extract_sw_logs": attr.label(
            default = kwargs.get("extract_sw_logs"),
            executable = True,
            cfg = "exec",
        ),
        "otp_mmap": attr.label(
            allow_single_file = True,
            default = kwargs.get("otp_mmap"),
            doc = "OTP memory map configuration HJSON file.",
        ),
        "top_gen_hjson": attr.label(
            allow_single_file = True,
            default = "//hw/top:top_gen_hjson",
            doc = "Generated top configuration file of the top.",
        ),
        "top_secret_cfg": attr.label(
            allow_single_file = True,
            default = "//hw/top:secrets",
            doc = "Generated top configuration file including secrets.",
        ),
        "otp_data_perm": attr.label(
            default = kwargs.get("otp_data_perm"),
            doc = "Option to indicate OTP VMEM file bit layout.",
        ),
        "flash_scramble_tool": attr.label(
            default = kwargs.get("flash_scramble_tool"),
            executable = True,
            cfg = "exec",
        ),
        "rram_scramble_tool": attr.label(
            default = kwargs.get("rram_scramble_tool"),
            executable = True,
            cfg = "exec",
        ),
        "rom_scramble_tool": attr.label(
            doc = "ROM scrambling tool.",
            default = "//hw/ip/rom_ctrl/util:scramble_image",
            executable = True,
            cfg = "exec",
        ),
        "openocd": attr.label(
            doc = "OpenOCD binary for this environment",
            default = "//third_party/openocd:openocd_bin",
            executable = True,
            cfg = "exec",
        ),
        "openocd_adapter_config": attr.label(
            default = kwargs.get("openocd_adapter_config", None),
            allow_single_file = True,
            doc = "OpenOCD adapter configuration for this environment",
        ),
    }

def _do_update(name, file, data_files, param, action_param):
    """Update the files list and param dictionaries."""
    if name in param:
        fail(name, "already exists in the param dictionary")
    if type(file) != "File":
        return
    data_files.append(file)
    param[name] = file.short_path
    if action_param != None:
        action_param[name] = file.path

def _update(name, file, data_files, param, action_param):
    """Update the files list and param dictionaries."""
    if types.is_list(file) or types.is_tuple(file):
        for i, f in enumerate(file):
            _do_update("{}:{}".format(name, i), f, data_files, param, action_param)
    else:
        _do_update(name, file, data_files, param, action_param)

def update_file_provider(name, provider, data_files, param, action_param = None, default = "default"):
    """Map available provider files into a file list and param dictionary.

    All available Files will be added into the data_files list and param
    dictionary.  Dict keys will be named as `name:fieldname` for all
    non-default items in the provider.

    Args:
      name: The name of the item to add to the param dictionary.
      provider: The provider contaning the files.
      data_files: A list of files to append available files into.
      param: A mapping of item names to file short_paths.
      action_param: A mapping of item names to full file paths.
      default: The element of the provider to consider as the default item.
    Returns:
      None
    """
    if not provider:
        # Nothing to do.
        return
    for field in dir(provider):
        file = getattr(provider, field, None)
        if field == default:
            _update(name, file, data_files, param, action_param)
        else:
            _update("{}:{}".format(name, field), file, data_files, param, action_param)

def update_file_attr(ctx, name, attr, exec_env, data_files, param, action_param = None, default = "default"):
    """Map available attr files into a file list and param dictionary.

    All available Files will be added into the data_files list and param
    dictionary.  Dict keys will be named as `name:fieldname` for all
    non-default items in the provider.

    If the `exec_env` is not present in `attr`, DefaultInfo will be inspected.

    Args:
      ctx: The rule context for this test.
      name: The name of the item to add to the param dictionary.
      attr: The attribute holding the files.
      exec_env: The ExecEnvInfo of the exec env to check in `attr`.
      data_files: A list of files to append available files into.
      param: A mapping of item names to file short_paths.
      action_param: A mapping of item names to full file paths.
      default: The element of the exec_env to consider as the default item.
    Returns:
      None
    """

    if not attr:
        # Nothing to do.
        return
    if types.is_list(attr):
        if len(attr) == 1:
            attr = attr[0]
        else:
            fail("attr must be a single item")
    if type(attr) == "File":
        _update(name, attr, data_files, param, action_param)
        return

    # Propagate runfiles
    if DefaultInfo in attr:
        data_files.extend(attr[DefaultInfo].default_runfiles.files.to_list() or [])

    if OpenTitanBinaryInfo in attr:
        # This target was built by opentitan_binary, so make a few sanity check to make
        # sure that it contains a binary for the right target.
        if exec_env == None:
            fail("For target {}, attribute {} is {}, ".format(ctx.label, name, attr) +
                 "which is an opentitan binary, but no exec_env was provided")
        provider = exec_env.provider
        env_name = "{}/{}".format(exec_env.design, exec_env.exec_env)
        if provider not in attr:
            built_env_names = [
                "{}/{}".format(env.design, env.exec_env)
                for env in attr[OpenTitanBinaryInfo].exec_env.values()
            ]
            fail("For target {}, attribute {} is {}, which was built".format(ctx.label, name, attr) +
                 " for {} and is not compatible with {}".format(", ".join(built_env_names), env_name))

        # NOTE Here is it entirely possible that the exec_env of this target is not the same
        # as the one for building this target, they just happen to have the same provider. We
        # assume in this case that they are compatible. This happens for example for a target
        # that depends on the ROM or ROM_EXT: it will most likely have been built for a different
        # (but compatible) exec_env.
        provider = exec_env.provider

        update_file_provider(name, attr[provider], data_files, param, action_param, default)
    elif DefaultInfo in attr:
        file = attr[DefaultInfo].files.to_list()
        if len(file) > 1:
            fail("Expected to find exactly one file in", attr, ", but got", file)
        _update(name, file[0], data_files, param, action_param)
    else:
        fail("No file providers in", attr)

def common_test_setup(ctx, exec_env, firmware):
    """Perform the common test setup used by the exec_envs.

    Args:
      ctx: The rule context for this test.
      exec_env: The execution environment for this test.
      firmware: The firmware for this test.
    Returns:
      (test_harness, data_labels, data_files, param, action_param)
    """

    # If there is no explicitly specified test_harness, then the harness is opentitantool.
    if ctx.attr.test_harness:
        test_harness = ctx.attr.test_harness.files_to_run
    else:
        test_harness = exec_env._opentitantool

    # Get the files we'll need to run the test.
    data_labels = ctx.attr.data + exec_env.data
    data_files = get_files(data_labels)
    data_files.append(test_harness.executable)

    # Construct a param dictionary by combining the exec_env.param, the rule's
    # param and some extra file references.
    param = dict(exec_env.param)
    param.update(ctx.attr.param)
    action_param = dict(param)

    # Collect all file resource specified in the exec_env or as overrides.
    bitstream = get_fallback(ctx, "attr.bitstream", exec_env)
    update_file_attr(ctx, "bitstream", bitstream, None, data_files, param, action_param)

    otp = get_fallback(ctx, "attr.otp", exec_env)
    update_file_attr(ctx, "otp", otp, None, data_files, param, action_param)

    if ctx.attr.kind == "rom" and firmware:
        # If its a "rom" test, then the firmware built by the rule should be
        # loaded into ROM.
        update_file_provider("rom", firmware, data_files, param, action_param)
    else:
        rom = get_fallback(ctx, "attr.rom", exec_env)
        update_file_attr(ctx, "rom", rom, exec_env, data_files, param, action_param, default = "rom")

    rom_ext = get_fallback(ctx, "attr.rom_ext", exec_env)
    update_file_attr(ctx, "rom_ext", rom_ext, exec_env, data_files, param, action_param)

    # Add the binaries built by the test or added to the test.
    update_file_provider("firmware", firmware, data_files, param, action_param)
    for attr, name in ctx.attr.binaries.items():
        update_file_attr(ctx, name, attr, exec_env, data_files, param, action_param)

    if ctx.attr.needs_jtag:
        openocd = exec_env.openocd
        jtag_data = [openocd]
        jtag_test_cmd = '''--openocd="$(rootpath {})"'''.format(openocd.label)

        openocd_adapter_config = get_fallback(ctx, "attr.openocd_adapter_config", exec_env)
        if openocd_adapter_config != None:
            jtag_data.append(openocd_adapter_config)
            jtag_test_cmd += ''' --openocd-adapter-config="$(rootpath {})"'''.format(openocd_adapter_config.label)

        data_labels += jtag_data
        data_files += get_files(jtag_data)
        param["jtag_test_cmd"] = jtag_test_cmd

    # Update the actual firmware slot spec
    slot_spec = dict(exec_env.slot_spec)
    slot_spec.update(ctx.attr.slot_spec)
    action_param.update(slot_spec)
    param.update(slot_spec)

    return test_harness, data_labels, data_files, param, action_param

def _bitstream_from_env_impl(ctx):
    """Retrieve the bitstream used by an execution environment, re-exporting it
    as "<name>.bit". Can be overriden by `src` to allow build options to modify
    the bitstream that is used. """

    if ctx.attr.exec_env.label.name == "none":
        # This is required so that this rule won't fail in Bazel queries.
        print("{}: No exec_env. Nothing to do.".format(ctx.label))
        return DefaultInfo()
    if ExecEnvInfo not in ctx.attr.exec_env:
        fail("Not an exec_env:", ctx.attr.exec_env.label)

    exec_env = ctx.attr.exec_env[ExecEnvInfo]
    src = ctx.file.src if ctx.file.src else exec_env.bitstream

    # Re-export the input as an output of this rule; ensures the bitstream appears
    # in runfiles under this target's path.
    out = ctx.actions.declare_file("{}.bit".format(ctx.label.name))
    ctx.actions.symlink(
        output = out,
        target_file = src,
    )

    return DefaultInfo(files = depset([out]))

bitstream_from_env = rule(
    implementation = _bitstream_from_env_impl,
    attrs = {
        "src": attr.label(allow_single_file = True, doc = "The bitstream to retrieve (i.e. an override)"),
        "exec_env": attr.label(providers = [[ExecEnvInfo], [DefaultInfo]], mandatory = True, doc = "The exec_env to get the bitstream from"),
    },
)

def _memory_from_env_impl(ctx):
    """Retrieve some memory (e.g. OTP, ROM) used by an execution environment.
    The memory will be in the form of some VMEM that has already had scrambling, etc.
    applied, so that it can be directly used. Can be overriden by `src` to allow
    build options to modify the bitstream that is used. """

    if ctx.attr.exec_env.label.name == "none":
        # This is required so that this rule won't fail in Bazel queries.
        print("{}: No exec_env. Nothing to do.".format(ctx.label))
        return DefaultInfo()
    if ExecEnvInfo not in ctx.attr.exec_env:
        fail("Not an exec_env:", ctx.attr.exec_env.label)

    # If a src is given (and not named `none`), override and use that instead.
    exec_env = ctx.attr.exec_env[ExecEnvInfo]
    if ctx.file.src and ctx.attr.src.label.name != "none":
        src = ctx.file.src
    else:
        src = getattr(exec_env, ctx.attr.memory)
    if ctx.attr.memory == "rom":
        src = get_one_binary_file(src, field = ctx.attr.memory, providers = [exec_env.provider])
    elif ctx.attr.memory == "otp":
        # exec_env.otp is otp_image()'s native-format output (also used for firmware
        # scrambling-key derivation, which needs that format) - OTP lives inside the RRAM data
        # array now, so backdoor-loading it needs the RRAM-native layout instead.
        rram_otp = rram_otp_image(ctx, exec_env, src)
        if rram_otp:
            src = rram_otp

    out = ctx.actions.declare_file("{}.vmem".format(ctx.label.name))
    ctx.actions.symlink(
        output = out,
        target_file = src,
    )

    return DefaultInfo(files = depset([out]))

memory_from_env = rule(
    implementation = _memory_from_env_impl,
    attrs = {
        "src": attr.label(allow_single_file = True, doc = "The VMEM to retrieve (i.e. an override)"),
        "exec_env": attr.label(providers = [[ExecEnvInfo], [DefaultInfo]], mandatory = True, doc = "The exec_env to get the memory from"),
        "memory": attr.string(mandatory = True, doc = "The type of memory to retrieve (e.g. 'rom', 'otp')"),
    },
)
