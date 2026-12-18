// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_SIGVERIFY_KEYS_MLDSA_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_SIGVERIFY_KEYS_MLDSA_H_

#include <stdint.h>

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_key.h"
#include "sw/device/silicon_creator/rom/sigverify_key_types.h"
#include "sw/device/silicon_creator/rom/sigverify_otp_keys.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

/**
 * Returns the OTP key entry for an ML-DSA-87-only or Hybrid root key.
 *
 * Computes the 48-byte big-endian `"OT-ROOT-v1"` commitment over
 * `(alg_id, manifest_mldsa_key [, manifest_spx_key])`, looks up the matching
 * slot across all 8 unified OTP slots via `sigverify_otp_keys_get()`, performs
 * a separate hardened revocation check against `sigverify_ctx->states.keys`,
 * compares all 48 bytes via `hardened_memeq()`, and computes
 * `tr = SHAKE256(manifest_mldsa_key, 64)`.
 *
 * For ML-DSA-only slots (`manifest_spx_key == NULL`), rebuilds `*second_share`
 * (`kSigverifySpxSuccess` = 0x8d6c8c17) dynamically from hardened checks of
 * the commitment, slot key type, life cycle state, and ML-DSA-only allow gate
 * without storing 0x8d6c8c17 as a code constant. For Hybrid slots
 * (`manifest_spx_key != NULL`), sets `*second_share = 0` so SLH-DSA
 * verification must supply the second boot-token share.
 *
 * @param sigverify_ctx OTP key context loaded by `sigverify_otp_keys_init()`.
 * @param manifest_mldsa_key ML-DSA-87 public key from the `ML8K` extension.
 * @param manifest_spx_key SLH-DSA public key from `EXT0` (NULL for ML-DSA-only,
 *                         non-NULL for Hybrid).
 * @param lc_state Life cycle state of the device.
 * @param[out] tr 16-word buffer receiving the full 64-byte `tr` digest.
 * @param[out] key Matched OTP root key entry on success.
 * @param[out] second_share Rebuilt second boot-token share for ML-DSA-only
 *                          slots, or 0 for Hybrid slots.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sigverify_mldsa_key_get(
    const sigverify_otp_key_ctx_t *sigverify_ctx,
    const sigverify_mldsa87_key_t *manifest_mldsa_key,
    const sigverify_spx_key_t *manifest_spx_key, lifecycle_state_t lc_state,
    uint32_t *tr, const sigverify_rom_mldsa_key_t **key,
    uint32_t *second_share);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_SIGVERIFY_KEYS_MLDSA_H_
