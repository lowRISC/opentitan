// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_EXT_ROM_EXT_VERIFY_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_EXT_ROM_EXT_VERIFY_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/boot_data.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/keymgr_dpe_binding_value.h"
#include "sw/device/silicon_creator/lib/manifest.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"
#include "sw/device/silicon_creator/lib/ownership/owner_block.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

#ifndef OT_ROM_EXT_DELEGATION_ENABLE
#define OT_ROM_EXT_DELEGATION_ENABLE 1
#endif

/**
 * Effective delegation metadata resolved by `rom_ext_verify()`.
 *
 * On `kErrorOk`:
 * - Direct Boot: `is_delegated = kHardenedBoolFalse`, `depth = 0`,
 *   `usage_constraint = kDelegationUsageConstraintCapMask` (`0x7800u`),
 *   `raw_diversifier` copied from `keyring->key[*verify_key]->raw_diversifier`,
 *   and `key_domain = keyring->key[*verify_key]->key_domain`.
 * - Delegated Boot: `is_delegated = kHardenedBoolTrue`, `depth` in
 *   `[1..kDelegationMaxDepth]`, `usage_constraint` from the verified leaf
 *   certificate, and `raw_diversifier`/`key_domain` resolved top-down across
 *   `root_key -> cert1 -> [cert2]`.
 *
 * On error:
 * - `is_delegated == kHardenedBoolTrue` indicates that the manifest attempted
 *   delegated verification (non-empty or malformed delegation extensions
 *   `entries[8..9]`), allowing `rom_ext_try_next_stage()` to apply hard-fail
 *   no-fallback policy strictly to delegated images while preserving Direct
 *   Boot A/B fallback.
 */
typedef struct rom_ext_delegation_info {
  hardened_bool_t is_delegated;
  uint32_t depth;
  uint32_t usage_constraint;
  uint32_t raw_diversifier[8];
  owner_app_domain_t key_domain;
} rom_ext_delegation_info_t;

/**
 * Verify the the next boot stage according to the owner configuration.
 *
 * @param manifest Pointer to the manifest being examined.
 * @param slot_id Name of the slot being examined ('A', 'B' or 0). Delegated
 *                verification strictly requires 'A' or 'B'.
 * @param boot_data Pointer to the boot_data struct.
 * @param flash_exec[out] Redundant check word for image validity
 *                        (`kSigverifyFlashExec` on success, `0` on failure).
 * @param keyring A list of valid owner Application keys.
 * @param verify_key[out] Key selected for verification.
 * @param owner_config The owner configuration.
 * @param isfb_check_count[out] The number of checks performed by ISFB (if
 *                              present).
 * @param[out] delegation_info Optional delegation metadata resolved during
 *                             verification (may be `NULL`).
 * @return kErrorOk or a validation error.
 */
OT_WARN_UNUSED_RESULT
rom_error_t rom_ext_verify(const manifest_t *manifest, char slot_id,
                           const boot_data_t *boot_data, uint32_t *flash_exec,
                           owner_application_keyring_t *keyring,
                           size_t *verify_key, owner_config_t *owner_config,
                           uint32_t *isfb_check_count,
                           rom_ext_delegation_info_t *delegation_info);

/**
 * Derives the effective KeyMgr sealing binding, DICE attestation BL0
 * measurement, and application key domain for `rom_ext_boot()` according to
 * Direct Boot vs. Delegated Boot Bit 13 (`allow_production_attestation`).
 *
 * Leaves `bl0_measurement` unmodified in all modes:
 * - Direct Boot or Delegated with Bit 13 == 1: copies
 *   `delegation_info->raw_diversifier` into `sealing_binding` (strictly when
 *   `ownership_state == kOwnershipStateLockedOwner`, else fills with `0x55`),
 *   copies `bl0_measurement` into `attest_measurement`, and sets
 *   `*eff_domain = delegation_info->key_domain`.
 * - Delegated with Bit 13 == 0 (Sandboxed): derives
 *   `sealing_binding = SHA256("OT-DLG-SEAL-RESTRICTED-v1\0\0\0\0\0\0\0" ||
 *   delegation_info->raw_diversifier)` strictly when
 *   `ownership_state == kOwnershipStateLockedOwner` (else fills with `0x55`),
 *   derives `attest_measurement =
 *   SHA256("OT-DLG-ATTEST-RESTRICTED-v1\0\0\0\0\0" || *bl0_measurement)`, and
 *   forces `*eff_domain = kOwnerAppDomainTest`.
 *
 * @param delegation_info Resolved metadata from `rom_ext_verify()`.
 * @param ownership_state Current ownership state
 * (`boot_data->ownership_state`).
 * @param bl0_measurement Verified BL0 payload digest
 * (`&boot_measurements.bl0`).
 * @param[out] sealing_binding Effective KeyMgr sealing binding value.
 * @param[out] attest_measurement Effective BL0 measurement for DICE CDI_1.
 * @param[out] eff_domain Effective application key domain for DICE and ISFB.
 */
void rom_ext_delegation_attestation_inputs(
    const rom_ext_delegation_info_t *delegation_info, uint32_t ownership_state,
    const keymgr_dpe_binding_value_t *bl0_measurement,
    keymgr_dpe_binding_value_t *sealing_binding,
    keymgr_dpe_binding_value_t *attest_measurement,
    owner_app_domain_t *eff_domain);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_EXT_ROM_EXT_VERIFY_H_
