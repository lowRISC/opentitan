# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
#

load("//rules/opentitan:hw.bzl", "opentitan_top")
load("//hw/top_earlgrey/data/autogen:defs.bzl", "EARLGREY_IPS")
load("//hw/top_earlgrey/data/otp:defs.bzl", "EARLGREY_OTP_SIGVERIFY_FAKE_KEYS", "EARLGREY_STD_OTP_OVERLAYS")
load("//hw/top_earlgrey:slots.bzl", "EARLGREY_SLOTS_COVERAGE", "EARLGREY_SLOTS_NORMAL")

EARLGREY = opentitan_top(
    name = "earlgrey",
    hjson = "//hw/top_earlgrey/data/autogen:top_earlgrey.gen.hjson",
    top_lib = "//hw/top_earlgrey/sw/autogen:top_earlgrey",
    top_rtl = "//hw/top_earlgrey:rtl_files",
    top_verilator_core = ["lowrisc:dv:top_earlgrey_chip_verilator_sim"],
    top_verilator_binary = {
        "binary": ["lowrisc_dv_top_earlgrey_chip_verilator_sim_0.1/sim-verilator/Vchip_sim_tb"],
        "files_to_hash": ["lowrisc_dv_top_earlgrey_chip_verilator_sim_0.1/sim-verilator/src/"],
    },
    top_ld = "//hw/top_earlgrey/sw/autogen:top_earlgrey_memory",
    otp_map = "//hw/top_earlgrey/data/otp:otp_ctrl_mmap.hjson",
    std_otp_overlay = EARLGREY_STD_OTP_OVERLAYS,
    otp_sigverify_fake_keys = EARLGREY_OTP_SIGVERIFY_FAKE_KEYS,
    ips = EARLGREY_IPS,
    secret_cfgs = {
        "testing": "//hw/top_earlgrey/data/autogen:top_earlgrey.secrets.testing.gen.hjson",
    },
    silicon_creator_hooks = "//hw/top_earlgrey/sw/device/silicon_creator:hooks",
    rom = "//sw/device/silicon_creator/rom:earlgrey_rom",
    slot_spec_lib = "//hw/top_earlgrey:slot_spec",
)

# The slot layout is defined in slots.bzl.
EARLGREY_SLOTS = select({
    "@lowrisc_opentitan//rules/coverage:enabled": EARLGREY_SLOTS_COVERAGE,
    "//conditions:default": EARLGREY_SLOTS_NORMAL,
})
