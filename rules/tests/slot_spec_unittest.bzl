# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Unit tests for Earl Grey slot_spec layout."""

load("@bazel_skylib//lib:unittest.bzl", "asserts", "unittest")
load(
    "//hw/top_earlgrey:slots.bzl",
    "EARLGREY_BL0_SIZE",
    "EARLGREY_NVM_PAGE_SIZE",
    "EARLGREY_NVM_SIZE",
    "EARLGREY_NVM_SLOT_RESERVED_SIZE",
    "EARLGREY_NVM_SLOT_SIZE",
    "EARLGREY_ROM_EXT_RESIZABLE_SIZE",
    "EARLGREY_ROM_EXT_SIZE",
    "EARLGREY_ROM_EXT_SIZE_COVERAGE",
    "EARLGREY_SLOTS_COVERAGE",
    "EARLGREY_SLOTS_NORMAL",
    "earlgrey_slot_spec",
)
load("//rules:const.bzl", "hex")

def _earlgrey_slots_test(ctx):
    env = unittest.begin(ctx)

    asserts.equals(env, hex(0), EARLGREY_SLOTS_NORMAL["rom_ext_slot_a"])
    asserts.equals(env, hex(EARLGREY_NVM_SLOT_SIZE), EARLGREY_SLOTS_NORMAL["rom_ext_slot_b"])
    asserts.equals(env, hex(EARLGREY_ROM_EXT_SIZE), EARLGREY_SLOTS_NORMAL["owner_slot_a"])
    asserts.equals(
        env,
        hex(EARLGREY_NVM_SLOT_SIZE + EARLGREY_ROM_EXT_SIZE),
        EARLGREY_SLOTS_NORMAL["owner_slot_b"],
    )
    asserts.equals(env, hex(EARLGREY_ROM_EXT_SIZE), EARLGREY_SLOTS_NORMAL["rom_ext_size"])
    asserts.equals(env, hex(EARLGREY_NVM_SIZE), EARLGREY_SLOTS_NORMAL["nvm_size"])
    asserts.equals(env, hex(EARLGREY_NVM_SLOT_SIZE), EARLGREY_SLOTS_NORMAL["nvm_slot_size"])
    asserts.equals(
        env,
        hex(EARLGREY_NVM_SLOT_RESERVED_SIZE),
        EARLGREY_SLOTS_NORMAL["nvm_slot_reserved_size"],
    )
    asserts.equals(env, hex(EARLGREY_NVM_PAGE_SIZE), EARLGREY_SLOTS_NORMAL["nvm_page_size"])

    asserts.equals(
        env,
        hex(EARLGREY_ROM_EXT_SIZE_COVERAGE),
        EARLGREY_SLOTS_COVERAGE["rom_ext_size"],
    )
    asserts.equals(
        env,
        hex(EARLGREY_NVM_SLOT_SIZE + EARLGREY_ROM_EXT_SIZE_COVERAGE),
        EARLGREY_SLOTS_COVERAGE["owner_slot_b"],
    )

    asserts.equals(
        env,
        EARLGREY_NVM_SLOT_SIZE - EARLGREY_ROM_EXT_SIZE - EARLGREY_NVM_SLOT_RESERVED_SIZE,
        EARLGREY_BL0_SIZE,
    )
    asserts.equals(
        env,
        EARLGREY_NVM_SLOT_SIZE - EARLGREY_NVM_SLOT_RESERVED_SIZE,
        EARLGREY_ROM_EXT_RESIZABLE_SIZE,
    )

    custom = earlgrey_slot_spec(0x18000)
    asserts.equals(env, hex(0x18000), custom["owner_slot_a"])
    asserts.equals(env, hex(0x118000), custom["owner_slot_b"])
    asserts.equals(env, hex(0x18000), custom["rom_ext_size"])

    return unittest.end(env)

earlgrey_slots_test = unittest.make(_earlgrey_slots_test)

def slot_spec_test_suite():
    unittest.suite(
        "slot_spec_tests",
        earlgrey_slots_test,
    )
