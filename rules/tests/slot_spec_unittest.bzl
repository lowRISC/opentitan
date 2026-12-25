# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Unit tests for Earl Grey slot_spec layout and derived CONST limits."""

load("@bazel_skylib//lib:unittest.bzl", "asserts", "unittest")
load(
    "//hw/top_earlgrey:slots.bzl",
    "EARLGREY_NVM_PAGE_SIZE",
    "EARLGREY_NVM_SIZE",
    "EARLGREY_NVM_SLOT_RESERVED_SIZE",
    "EARLGREY_NVM_SLOT_SIZE",
    "EARLGREY_ROM_EXT_SIZE",
    "EARLGREY_ROM_EXT_SIZE_COVERAGE",
    "EARLGREY_SLOTS_COVERAGE",
    "EARLGREY_SLOTS_NORMAL",
    "earlgrey_slot_spec",
)
load("//rules:const.bzl", "CONST")

def _earlgrey_slots_test(ctx):
    env = unittest.begin(ctx)

    asserts.equals(env, "0x0", EARLGREY_SLOTS_NORMAL["rom_ext_slot_a"])
    asserts.equals(env, "0x%x" % EARLGREY_NVM_SLOT_SIZE, EARLGREY_SLOTS_NORMAL["rom_ext_slot_b"])
    asserts.equals(env, "0x%x" % EARLGREY_ROM_EXT_SIZE, EARLGREY_SLOTS_NORMAL["owner_slot_a"])
    asserts.equals(
        env,
        "0x%x" % (EARLGREY_NVM_SLOT_SIZE + EARLGREY_ROM_EXT_SIZE),
        EARLGREY_SLOTS_NORMAL["owner_slot_b"],
    )
    asserts.equals(env, "0x%x" % EARLGREY_ROM_EXT_SIZE, EARLGREY_SLOTS_NORMAL["rom_ext_size"])
    asserts.equals(env, "0x%x" % EARLGREY_NVM_SIZE, EARLGREY_SLOTS_NORMAL["nvm_size"])
    asserts.equals(env, "0x%x" % EARLGREY_NVM_SLOT_SIZE, EARLGREY_SLOTS_NORMAL["nvm_slot_size"])
    asserts.equals(
        env,
        "0x%x" % EARLGREY_NVM_SLOT_RESERVED_SIZE,
        EARLGREY_SLOTS_NORMAL["nvm_slot_reserved_size"],
    )
    asserts.equals(env, "0x%x" % EARLGREY_NVM_PAGE_SIZE, EARLGREY_SLOTS_NORMAL["nvm_page_size"])

    asserts.equals(
        env,
        "0x%x" % EARLGREY_ROM_EXT_SIZE_COVERAGE,
        EARLGREY_SLOTS_COVERAGE["rom_ext_size"],
    )
    asserts.equals(
        env,
        "0x%x" % (EARLGREY_NVM_SLOT_SIZE + EARLGREY_ROM_EXT_SIZE_COVERAGE),
        EARLGREY_SLOTS_COVERAGE["owner_slot_b"],
    )

    custom = earlgrey_slot_spec(0x18000)
    asserts.equals(env, "0x18000", custom["owner_slot_a"])
    asserts.equals(env, "0x118000", custom["owner_slot_b"])
    asserts.equals(env, "0x18000", custom["rom_ext_size"])

    return unittest.end(env)

earlgrey_slots_test = unittest.make(_earlgrey_slots_test)

def _const_slot_limits_test(ctx):
    env = unittest.begin(ctx)

    asserts.equals(env, EARLGREY_ROM_EXT_SIZE, CONST.ROM_EXT_SIZE_MAX)
    asserts.equals(
        env,
        EARLGREY_NVM_SLOT_SIZE - EARLGREY_ROM_EXT_SIZE - EARLGREY_NVM_SLOT_RESERVED_SIZE,
        CONST.BL0_SIZE_MAX,
    )
    asserts.equals(
        env,
        EARLGREY_NVM_SLOT_SIZE - EARLGREY_NVM_SLOT_RESERVED_SIZE,
        CONST.ROM_EXT_RESIZABLE_SIZE_MAX,
    )
    asserts.equals(env, CONST.ROM_EXT_SIZE_MAX + CONST.BL0_SIZE_MAX, CONST.ROM_EXT_RESIZABLE_SIZE_MAX)

    return unittest.end(env)

const_slot_limits_test = unittest.make(_const_slot_limits_test)

def slot_spec_test_suite():
    unittest.suite(
        "slot_spec_tests",
        earlgrey_slots_test,
        const_slot_limits_test,
    )
