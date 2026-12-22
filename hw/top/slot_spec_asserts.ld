/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

#include "hw/top/slot_spec.h"

#if defined(OT_SLOT_SPEC_ROM_EXT_SIZE)
/*
 * Fail the link if a per-target or per-exec_env slot_spec override diverges
 * from the top-level slot_spec compiled into C (chip.h).
 */
ASSERT(!DEFINED(_rom_ext_size) || _rom_ext_size == OT_SLOT_SPEC_ROM_EXT_SIZE,
  "Error: slot_spec rom_ext_size does not match compiled OT_SLOT_SPEC_ROM_EXT_SIZE.");
ASSERT(!DEFINED(_nvm_slot_size) || _nvm_slot_size == OT_SLOT_SPEC_NVM_SLOT_SIZE,
  "Error: slot_spec nvm_slot_size does not match compiled OT_SLOT_SPEC_NVM_SLOT_SIZE.");
ASSERT(!DEFINED(_nvm_slot_reserved_size) ||
  _nvm_slot_reserved_size == OT_SLOT_SPEC_NVM_SLOT_RESERVED_SIZE,
  "Error: slot_spec nvm_slot_reserved_size does not match compiled OT_SLOT_SPEC_NVM_SLOT_RESERVED_SIZE.");
ASSERT(!DEFINED(_rom_ext_slot_a) || _rom_ext_slot_a == OT_SLOT_SPEC_ROM_EXT_SLOT_A,
  "Error: slot_spec rom_ext_slot_a does not match compiled OT_SLOT_SPEC_ROM_EXT_SLOT_A.");
ASSERT(!DEFINED(_rom_ext_slot_b) || _rom_ext_slot_b == OT_SLOT_SPEC_ROM_EXT_SLOT_B,
  "Error: slot_spec rom_ext_slot_b does not match compiled OT_SLOT_SPEC_ROM_EXT_SLOT_B.");
ASSERT(!DEFINED(_owner_slot_a) || _owner_slot_a == OT_SLOT_SPEC_OWNER_SLOT_A,
  "Error: slot_spec owner_slot_a does not match compiled OT_SLOT_SPEC_OWNER_SLOT_A.");
ASSERT(!DEFINED(_owner_slot_b) || _owner_slot_b == OT_SLOT_SPEC_OWNER_SLOT_B,
  "Error: slot_spec owner_slot_b does not match compiled OT_SLOT_SPEC_OWNER_SLOT_B.");
#endif
