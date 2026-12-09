// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_NVM_CTRL_INTERNAL_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_NVM_CTRL_INTERNAL_H_

#include "sw/device/silicon_creator/lib/nvm_ctrl.h"

// Shared between nvm_ctrl.c and the per-backend nvm_ctrl_*.c files, and
// private to them: nothing outside this library may include this header. The
// public surface is nvm_ctrl.h.

#ifdef __cplusplus
extern "C" {
#endif

// Exactly one backend must be selected. The `nvm_ctrl` build rule does this
// per top (see its `defines`), so a failure here means the build rule and the
// source list have drifted apart, or a caller is compiling this library by
// hand. Spelled inline rather than behind a macro: `defined` inside a macro
// that is then expanded in `#if` is undefined behaviour.
#if defined(USE_FLASH) + defined(USE_RRAM) != 1
#error "The NVM library needs exactly one of USE_FLASH, USE_RRAM"
#endif

// ---------------------------------------------------------------------------
// Internal: info page count per bank in the wire-format (bank, page) address
// bridge (see `nvm_ctrl_info_page_lookup`).
//
// These are fixed constants independent of NVM technology: on-flash owner
// config structs encode info pages as (bank, page) pairs assuming 2 banks of
// 10 pages each, matching flash's original type-0 info partition layout.
// `NVM_NUM_BANKS` must not be used here instead of `kNvmWireFormatBankCount`:
// it is a hardware-derived value (1 for RRAM, which has no bank concept) and
// would incorrectly reject bank-1 pages (BootData0/1, OwnerSlot0/1,
// DiceCerts, ...) that owner configs still legitimately encode.
// ---------------------------------------------------------------------------
enum {
  kNvmInfoPagesPerBank = 10,
  kNvmWireFormatBankCount = 2,
};

/**
 * Info pages the silicon owner must not reach, locked down by
 * `nvm_ctrl_creator_info_pages_lockdown()`.
 *
 * Defined once in nvm_ctrl.c rather than per backend so that the list cannot
 * drift between them, which for a lockdown list would be a security bug rather
 * than an inconsistency.
 */
extern const nvm_info_page_t kNvmPagesNoOwnerAccess[];

enum {
  kNvmPagesNoOwnerAccessCount = 7,
};

#ifdef __cplusplus
}
#endif

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_NVM_CTRL_INTERNAL_H_
