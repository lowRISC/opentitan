# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

"""Earl Grey firmware slot layout.

Single source of truth for the A/B slot layout of the NVM data partition. The
derived slot spec is passed to the linker (`_<key>` symbols), to test
parameters (`{key}` placeholders), and to C and Rust code via
`//hw/top:slot_spec` (see `rules/opentitan/slot_spec.bzl`).
"""

load("//rules:const.bzl", "hex")

# Size of one firmware slot (half of the 2 MiB RRAM data partition).
EARLGREY_NVM_SLOT_SIZE = 0x100000

# These sizes should match the sizes in `hw/ip/rram_ctrl/rtl/rram_ctrl_pkg.sv`:
#   TotalBytes     = 2*1024*1024; // 2 MiB
#   TotalOtpBytes  = 2*1024 + 512 + 512; // (2.5 KiB data + 0.5 KiB integrity)
# EARLGREY_NVM_SIZE = TotalBytes - TotalOtpBytes = 0x1FF400
# Info pages (real or emulated) are not OTP and are considered part of the NVM.
EARLGREY_NVM_SIZE = 0x1ff400

# Bytes reserved at the tail of every slot for emulated info pages. Must match
# `_nvm_slot_reserved_bytes` (topgen) and `kRramCtrlReservedPageCount`.
EARLGREY_NVM_SLOT_RESERVED_SIZE = 0x8000

# Maximum ROM_EXT size; BL0 starts right after it in each slot.
EARLGREY_ROM_EXT_SIZE = 0x10000
EARLGREY_ROM_EXT_SIZE_COVERAGE = 0x20000

# Derived non-coverage BL0 and resizable ROM_EXT limits. Must match chip.h.
EARLGREY_BL0_SIZE = EARLGREY_NVM_SLOT_SIZE - EARLGREY_ROM_EXT_SIZE - EARLGREY_NVM_SLOT_RESERVED_SIZE
EARLGREY_ROM_EXT_RESIZABLE_SIZE = EARLGREY_ROM_EXT_SIZE + EARLGREY_BL0_SIZE

# Erase/protection granularity of the NVM (RRAM_CTRL_PARAM_BYTES_PER_PAGE).
# Owner flash regions and rescue windows are expressed in these pages.
EARLGREY_NVM_PAGE_SIZE = 512

def earlgrey_slot_spec(rom_ext_size):
    """Return the Earl Grey slot spec for a given ROM_EXT size."""
    slot = EARLGREY_NVM_SLOT_SIZE
    page = EARLGREY_NVM_PAGE_SIZE
    if slot % page != 0:
        fail("NVM slot size {} is not a multiple of page size {}".format(hex(slot), hex(page)))
    if EARLGREY_NVM_SLOT_RESERVED_SIZE % 4096 != 0:
        fail("Reserved slot tail {} must be 4 KiB-aligned".format(hex(EARLGREY_NVM_SLOT_RESERVED_SIZE)))
    if rom_ext_size <= 0 or rom_ext_size % page != 0:
        fail("ROM_EXT size {} must be a positive multiple of page size {}".format(hex(rom_ext_size), hex(page)))
    if rom_ext_size + EARLGREY_NVM_SLOT_RESERVED_SIZE >= slot:
        fail("ROM_EXT size {} leaves no room for BL0".format(hex(rom_ext_size)))
    return {
        "nvm_size": hex(EARLGREY_NVM_SIZE),
        "rom_ext_slot_a": hex(0),
        "rom_ext_slot_b": hex(slot),
        "owner_slot_a": hex(rom_ext_size),
        "owner_slot_b": hex(slot + rom_ext_size),
        "rom_ext_size": hex(rom_ext_size),
        "nvm_slot_size": hex(slot),
        "nvm_slot_reserved_size": hex(EARLGREY_NVM_SLOT_RESERVED_SIZE),
        "nvm_page_size": hex(EARLGREY_NVM_PAGE_SIZE),
    }

EARLGREY_SLOTS_NORMAL = earlgrey_slot_spec(EARLGREY_ROM_EXT_SIZE)
EARLGREY_SLOTS_COVERAGE = earlgrey_slot_spec(EARLGREY_ROM_EXT_SIZE_COVERAGE)
