// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_ATTESTATION_SEED_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_ATTESTATION_SEED_H_

#include <stdint.h>

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/attestation.h"
#include "sw/device/silicon_creator/lib/error.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

/**
 * Retrieve an additional attestation key generation seed.
 *
 * This function retrieves an optional, secondary key seed to be loaded into
 * OTBN data memory (DMEM). This seed complements the primary seed sideloaded
 * from `keymgr_dpe` for generating the attestation key.
 *
 * This implementation is top-specific because the seed's origin, storage
 * location, and availability vary across OpenTitan hardware configurations.
 * Tops that do not require or provide a secondary seed must zero `seed` and
 * return `kErrorOk`.
 *
 * @param seed_idx The index of the seed, if multiple are stored.
 * @param[out] seed Buffer of at least `kAttestationSeedWords` words receiving
 *                  the retrieved seed (zeroed if unavailable).
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t otbn_boot_attestation_keygen_seed(uint32_t seed_idx,
                                              uint32_t *seed);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_ATTESTATION_SEED_H_
