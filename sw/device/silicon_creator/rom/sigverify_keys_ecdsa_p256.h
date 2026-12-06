// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_SIGVERIFY_KEYS_ECDSA_P256_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_SIGVERIFY_KEYS_ECDSA_P256_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/sigverify/ecdsa_p256_key.h"
#include "sw/device/silicon_creator/rom/sigverify_key_types.h"
#include "sw/device/silicon_creator/rom/sigverify_otp_keys.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

/**
 * Authenticates an ECDSA-only Tier-0 Root P-256 public key against the unified
 * 52-byte OTP root key commitment slots in `sigverify_ctx`.
 *
 * @param sigverify_ctx Initialized OTP root key context in SRAM.
 * @param ecdsa_key Candidate Tier-0 ECDSA P-256 public key (copied to SRAM).
 * @param lc_state Life cycle state of the device.
 * @param[out] out_slot_index Optional matched OTP slot index (`0..3`).
 * @param[out] out_key_type Optional matched hardened `sigverify_key_type_t`.
 * @return `kErrorOk` if authenticated and valid in `lc_state`,
 *         `kErrorSigverifyBadEcdsaKey` otherwise.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sigverify_ecdsa_p256_root_key_verify(
    const sigverify_otp_key_ctx_t *sigverify_ctx,
    const ecdsa_p256_public_key_t *ecdsa_key, lifecycle_state_t lc_state,
    size_t *out_slot_index, sigverify_key_type_t *out_key_type);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_SIGVERIFY_KEYS_ECDSA_P256_H_
