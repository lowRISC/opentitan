# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@lowrisc_opentitan//rules/opentitan:providers.bzl", "SimVerilatorBinaryInfo")
load(
    "@lowrisc_opentitan//rules/opentitan:util.bzl",
    "assemble_for_test",
    "get_fallback",
    "recursive_format",
)
load(
    "//rules/opentitan:exec_env.bzl",
    "ExecEnvInfo",
    "common_test_setup",
    "exec_env_as_dict",
    "exec_env_common_attrs",
)
load(
    "@lowrisc_opentitan//rules/opentitan:transform.bzl",
    "convert_to_scrambled_rom_vmem",
    "convert_to_vmem",
    "rram_info_image",
    "rram_otp_image",
    "scramble_rram",
)
load("//rules/opentitan:toolchain.bzl", "LOCALTOOLS_TOOLCHAIN")

_TEST_SCRIPT = """#!/bin/bash
set -e

TEST_CMD=({test_cmd})
echo Invoking test: {test_harness} {args} "$@" "${{TEST_CMD[@]}}"
RUST_BACKTRACE=1 {test_harness} {args} "$@" "${{TEST_CMD[@]}}"
"""

def _transform(ctx, exec_env, name, elf, binary, signed_bin, disassembly, mapfile):
    """Transform binaries into the preferred forms for sim_verilator.

    Args:
      ctx: The rule context.
      exec_env: The ExecEnvInfo for this environment.
      name: The rule name/basename.
      elf: The compiled elf program.
      binary: The raw binary of the compiled program.
      signed_bin: The signed binary (if available).
      disassembly: A disassembly listing.
      mapfile: The linker-created mapfile.
    Returns:
      dict: A dict of fields to create in the provider.
    """
    hashfile = None
    if ctx.attr.kind == "rom":
        (rom, hashfile) = convert_to_scrambled_rom_vmem(
            ctx,
            name = name,
            src = elf,
            suffix = "39.scr.vmem",
            rom_scramble_tool = ctx.executable.rom_scramble_tool,
            top_gen_hjson = exec_env.top_gen_hjson,
            top_secret_cfg = exec_env.top_secret_cfg,
        )

        # The englishbreakfast verilator model does not understand ROM
        # scrambling, so we also create a non-scrambled VMEM file.
        rom32 = convert_to_vmem(
            ctx,
            name = name,
            src = binary,
            word_size = 32,
        )
        default = rom
        vmem = rom
    elif ctx.attr.kind == "ram":
        default = elf
        rom = None
        rom32 = None

        # Generate Un-scrambled RAM VMEM (for testing SRAM injection in DV)
        vmem = convert_to_vmem(
            ctx,
            name = name,
            src = signed_bin if signed_bin else binary,
            word_size = 32,
        )
    elif ctx.attr.kind in ("flash", "rram"):
        is_rram = ctx.attr.kind == "rram"
        if is_rram:
            word_size = 128
        else:
            # FIXME: We need to separate the concept of a software component
            # from the physical device and its properties; software test
            # images are usually loaded into flash memory for English
            # Breakfast and Earl Grey but they are stored in the ConTrol
            # Network RAM on Darjeeling targets.
            word_size = 32 if exec_env.design == "darjeeling" else 64
        vmem = convert_to_vmem(
            ctx,
            name = name,
            src = signed_bin if signed_bin else binary,
            word_size = word_size,
            fill = "0x00" if is_rram else "0xff",
        )
        if is_rram and exec_env.rram_scramble_tool != None:
            # RRAM images are scrambled at load-time depending on the target slot.
            default = signed_bin if signed_bin else binary
        else:
            default = vmem
        rom = None
        rom32 = None
    else:
        fail("Not implemented: kind ==", ctx.attr.kind)

    return {
        "elf": elf,
        "binary": binary,
        "default": default,
        "rom": rom,
        "signed_bin": signed_bin,
        "disassembly": disassembly,
        "mapfile": mapfile,
        "vmem": vmem,
        "rom32": rom32,
        "hashfile": hashfile,
    }

def _test_dispatch(ctx, exec_env, firmware):
    """Dispatch a test for the sim_verilator environment.

    Args:
      ctx: The rule context.
      exec_env: The ExecEnvInfo for this environment.
      firmware: A label with a SimVerilatorBinaryInfo provider attached.
    Returns:
      (File, List[File]) The test script and needed runfiles.
    """
    if ctx.attr.kind == "ram":
        fail("verilator is not capable of executing RAM tests")

    test_harness, data_labels, data_files, param, action_param = common_test_setup(ctx, exec_env, firmware)

    if "otp" in param:
        # `otp` here (--verilator-otp={otp}) must be the RRAM-native layout: OTP lives in the
        # tail pages of the RRAM data array now (see rram_ctrl_pkg.sv and chip_sim_tb.cc's
        # `otp` MemArea), not otp_image()'s native 16b-word format.
        otp_attr = get_fallback(ctx, "attr.otp", exec_env)
        rram_otp = rram_otp_image(ctx, exec_env, otp_attr)
        if rram_otp:
            data_files.append(rram_otp)
            param["otp"] = rram_otp.short_path
            action_param["otp"] = rram_otp.path
        # --verilator-rram-info={rram_info} loads the INFO array image into
        # chip_sim_tb.cc's `rram_info` MemArea.
        rram_info = rram_info_image(ctx, exec_env, otp_attr)
        if rram_info:
            data_files.append(rram_info)
            param["rram_info"] = rram_info.short_path
            action_param["rram_info"] = rram_info.path

    # Without an OTP image, there is no INFO array image either.
    if "rram_info" not in param:
        param["rram_info"] = ""
        action_param["rram_info"] = ""

    if ctx.attr.kind == "rram" and exec_env.rram_scramble_tool != None:
        # RRAM images are loaded via a backdoor and scrambling is not currently supported in
        # the Verilator model. Since RRAM scrambling depends on absolute addresses, we must
        # scramble at load time when the physical slot is known (i.e. it depends on `assemble`).
        if "assemble" in param:
            assemble = recursive_format(param["assemble"], action_param)
            assemble = ctx.expand_location(assemble, data_labels)
            image = assemble_for_test(
                ctx,
                name = ctx.attr.name,
                spec = assemble.strip().split(" "),
                data_files = data_files,
                opentitantool = exec_env._opentitantool,
                size = exec_env.slot_spec.get("nvm_size"),
            )
            vmem = convert_to_vmem(
                ctx,
                name = "{}_assembled".format(ctx.attr.name),
                src = image,
                word_size = 128,
                fill = "0x00",
            )
            # TODO: This still does not exactly match the FPGA and silicon environments, which
            # may skip pages (as per EEPROM SPI page programming) whilst bootstrapping that
            # are all ones. But this is an edge case that needs more thought towards supporting.

        elif firmware:
            vmem = firmware.vmem
        else:
            vmem = None

        # After assembling the test image, we simply scramble for slot A, which will
        # create the correct address for images in either (or both) slots etc.
        if vmem:
            nvm = scramble_rram(
                ctx,
                name = ctx.attr.name,
                suffix = "128.scr.vmem",
                slot = "a",
                src = vmem,
                otp = get_fallback(ctx, "file.otp", exec_env),
                otp_mmap = exec_env.otp_mmap,
                top_secret_cfg = exec_env.top_secret_cfg,
                otp_data_perm = exec_env.otp_data_perm,
                _tool = exec_env.rram_scramble_tool.files_to_run,
            )
            param["firmware"] = nvm.short_path
            action_param["firmware"] = nvm.path
            data_files.append(nvm)

    # Perform all relevant substitutions on the test_cmd.
    test_cmd = get_fallback(ctx, "attr.test_cmd", exec_env)
    test_cmd = test_cmd.format(**param)
    test_cmd = ctx.expand_location(test_cmd, data_labels)

    # Get the pre-test_cmd args.
    args = get_fallback(ctx, "attr.args", exec_env)
    if ctx.attr.kind == "rom":
        # FIXME: This is a bit of inside-baseball: We know the opentitantool
        # args for a verilator based test will contain an argument with the
        # firmware substitution.  For a ROM test, we eliminate this arg because
        # we don't want to load any firmware.
        args = [a for a in args if "{firmware" not in a]
    args = " ".join(args).format(**param)
    args = ctx.expand_location(args, data_labels)

    # Construct the test script
    script = ctx.actions.declare_file(ctx.attr.name + ".bash")
    ctx.actions.write(
        script,
        _TEST_SCRIPT.format(
            test_harness = test_harness.executable.short_path,
            args = args,
            test_cmd = test_cmd,
        ),
        is_executable = True,
    )
    return script, data_files

def _sim_verilator(ctx):
    fields = exec_env_as_dict(ctx)
    return ExecEnvInfo(
        provider = SimVerilatorBinaryInfo,
        test_dispatch = _test_dispatch,
        transform = _transform,
        **fields
    )

sim_verilator = rule(
    implementation = _sim_verilator,
    attrs = exec_env_common_attrs(),
    toolchains = [LOCALTOOLS_TOOLCHAIN],
)

def verilator_params(
        tags = [],
        timeout = "moderate",
        test_harness = None,
        binaries = {},
        rom = None,
        rom_ext = None,
        otp = None,
        needs_jtag = False,
        test_cmd = "",
        data = [],
        defines = [],
        **kwargs):
    """A macro to create verilator parameters for OpenTitan tests.

    Args:
      tags: The test tags to apply to the test rule.
      timeout: The timeout to apply to the test rule.
      test_harness: Use an alternative test harness for this test.
      binaries: Dict of binaries labels to substitution parameter names.
      rom: Use an alternate ROM for this test.
      rom_ext: Use an alternate ROM_EXT for this test.
      otp: Use an alternate OTP configuration for this test.
      needs_jtag: If this test requires JTAG access, set this to True.
      test_cmd: Use an alternate test_cmd for this test.
      data: Additional files needed by this test.
      kwargs: Additional key-value pairs to override in the test `param` dict.
    Returns:
      struct of test parameters.
    """
    return struct(
        tags = ["verilator", "cpu:5"] + (["exclusive"] if needs_jtag else []) + tags,
        timeout = timeout,
        test_harness = test_harness,
        binaries = binaries,
        rom = rom,
        rom_ext = rom_ext,
        otp = otp,
        bitstream = None,
        needs_jtag = needs_jtag,
        test_cmd = ("""
            {jtag_test_cmd}
        """ if needs_jtag else "") + test_cmd,
        data = data,
        param = kwargs,
        defines = defines,
    )
