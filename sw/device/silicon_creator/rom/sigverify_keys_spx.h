// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_SIGVERIFY_KEYS_SPX_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_SIGVERIFY_KEYS_SPX_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/sigverify/ecdsa_p256_key.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_key.h"
#include "sw/device/silicon_creator/rom/sigverify_key_types.h"
#include "sw/device/silicon_creator/rom/sigverify_otp_keys.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

/**
 * Authenticates a hybrid ECDSA P-256 + SPHINCS+ Tier-0 Root key pair against
 * the unified 52-byte OTP commitment slots in `sigverify_ctx`.
 *
 * Probes both supported SLH-DSA configurations (`SHA2_128S` Pure with
 * `kOwnershipKeyAlgHybridSpxPure`, and `SHA2_128S_PREHASH` with
 * `kOwnershipKeyAlgHybridSpxPrehash`) against the atomic OTP commitment
 * `H_root`, guaranteeing classical and PQC keys originate from the same slot.
 *
 * @param sigverify_ctx Initialized OTP root key context in SRAM.
 * @param ecdsa_key Candidate Tier-0 ECDSA P-256 public key in SRAM.
 * @param spx_key Candidate Tier-0 SPHINCS+ public key in SRAM.
 * @param lc_state Life cycle state of the device.
 * @param[out] out_config Matched SPHINCS+ configuration ID.
 * @param[out] out_slot_index Optional matched OTP slot index (`0..3`).
 * @param[out] out_key_type Optional matched hardened `sigverify_key_type_t`.
 * @return `kErrorOk` if authenticated and valid in `lc_state`,
 *         `kErrorSigverifyBadEcdsaKey` otherwise.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sigverify_spx_root_key_verify(
    const sigverify_otp_key_ctx_t *sigverify_ctx,
    const ecdsa_p256_public_key_t *ecdsa_key,
    const sigverify_spx_key_t *spx_key, lifecycle_state_t lc_state,
    sigverify_spx_config_id_t *out_config, size_t *out_slot_index,
    sigverify_key_type_t *out_key_type);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_SIGVERIFY_KEYS_SPX_H_
