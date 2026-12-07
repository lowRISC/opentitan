// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_LIB_ROM_ATTESTATION_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_LIB_ROM_ATTESTATION_H_

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/manifest.h"
#include "sw/device/silicon_creator/rom/lib/rom.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

/**
 * Establishes the device's attestation identity.
 *
 * Does the keymgr_dpe work: computes the attestation measurement, selects and
 * optionally locks the KDF engine, loads the UDS and derives the sealing and
 * attestation CreatorRootKeys. If the keymgr_dpe is disabled, programs the
 * software binding value and the max key version instead and leaves the
 * keymgr_dpe in reset.
 *
 * Runs before the mutable ROM_EXT text is unlocked, so the ROM_EXT is not yet
 * executable while this runs.
 *
 * @param ctx The ROM context.
 * @param manifest Manifest of the ROM_EXT to boot.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t rom_attestation_init(rom_ctx_t *ctx, const manifest_t *manifest);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_LIB_ROM_ATTESTATION_H_
