// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_OWNER_BLOCK_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_OWNER_BLOCK_H_

#include "sw/device/lib/base/hardened.h"
#include "sw/device/silicon_creator/lib/boot_data.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

/**
 * The signature or sealing status of an owner page.
 */
typedef enum owner_page_status {
  /** Invalid: `INV_`. */
  kOwnerPageStatusInvalid = 0x5f564e49,
  /** Sealed: `SEAL`. */
  kOwnerPageStatusSealed = 0x4c414553,
  /** Signed: `SIGN`. */
  kOwnerPageStatusSigned = 0x4e474953,
} owner_page_status_t;

/**
 * RAM copies of the owner pages read out of NVM INFO pages.
 */
extern owner_block_t owner_page[2];
extern owner_page_status_t owner_page_valid[2];

/**
 * The owner config struct contains high-level configuration items
 * from an owner block.
 */
typedef struct owner_config {
  /** The requested SRAM execution configuration. */
  owner_sram_exec_mode_t sram_exec;
  /** Allow boot_svc after wakeup. */
  hardened_bool_t boot_svc_after_wakeup;
  /** The requested NVM configuration. */
  const owner_nvm_config_t *nvm;
  /** The requested NVM INFO configuration. */
  const owner_nvm_info_config_t *info;
  /** The requested rescue configuration. */
  const owner_rescue_config_t *rescue;
  /**
   * The requested Integrator Specific Firmware Binding (ISFB) configuration.
   */
  const owner_isfb_config_t *isfb;
} owner_config_t;

/**
 * The application keyring collects application keys from the owner config
 * block.
 */
typedef struct owner_application_keyring {
  /** The number of application keys found. */
  size_t length;
  /**
   * Pointers to the application keys. Sized to 32 (up to 16 96-byte APPKs per
   * 1536-byte owner block across both owner pages during unlocked two-page
   * keyring merging).
   */
  const owner_application_key_t *key[32];
} owner_application_keyring_t;

/**
 * Determine if the owner keys are equal between owner page 0 and 1.
 *
 * @return kHardenedBoolTrue if the owner key are the same between both pages.
 */
hardened_bool_t owner_block_owner_key_equal(void);

/**
 * Determine if the ownership update mode is one of the "newversion" modes.
 *
 * @return kHardenedBoolTrue if it is a newversion mode.
 */
hardened_bool_t owner_block_newversion_mode(void);

/**
 * Check if owner page 1 is valid for ownership transfer.
 *
 * @param bootdata The current bootdata.
 * @return kHardenedBoolTrue if page 1 is valid.
 */
hardened_bool_t owner_block_page1_valid_for_transfer(boot_data_t *bootdata);

/**
 * Initialize the owner config with default values.
 *
 * The sram_exec mode is set to DisabledLocked and the three configuration
 * pointers are set to kHardenedBoolFalse.
 *
 * The default implementation is weak and can be overridden for SKU-specific
 * defaults.
 *
 * @param config A pointer to a config struct holding pointers to config items.
 */
void owner_config_default(owner_config_t *config);

/**
 * Parse an owner block, extracting pointers to keys and configuration items.
 *
 * @param block The owner block to parse.
 * @param check_only Check the owner_block for validity, but do not parse into
 *                   config and keyring structs.
 * @param config A pointer to a config struct holding pointers to config items.
 * @param keyring A pointer to a keyring struct holding application key
 * pointers.
 * @return error code.
 */
rom_error_t owner_block_parse(const owner_block_t *block,
                              hardened_bool_t check_only,
                              owner_config_t *config,
                              owner_application_keyring_t *keyring);

/**
 * Check the NVM config for errors.
 *
 * Currently, this checks that a NVM config region covering the ROM_EXT
 * is compatible with the default NVM config region.
 *
 * @param nvm A pointer to a NVM configuration struct.
 * @return error code.
 */
rom_error_t owner_block_nvm_check(const owner_nvm_config_t *nvm);

/**
 * Check the ISFB configuration for errors.
 *
 * Currently, this checks that the ISFB configuration is on an owner page,
 * and that the product_words field is within bounds.
 *
 * @param isfb A pointer to an ISFB configuration struct.
 * @return error code.
 */
rom_error_t owner_isfb_config_check(const owner_isfb_config_t *isfb);

/**
 * Apply the NVM configuration parameters from the owner block.
 *
 * @param nvm A pointer to a NVM configuration struct.
 * @param config_side Which side of the NVM to configure.
 * @param owner_lockdown Apply any special lockdown configuration to
 *                       silicon_owner regions on the specified side of the
 *                       NVM.  May use kHardenedBoolFalse to skip lockdown.
 * @param mp_index The destination configuration index.  The value should be
 *                 initialized to zero before the first call to this function.
 * @return error code.
 */
rom_error_t owner_block_nvm_apply(const owner_nvm_config_t *nvm,
                                  uint32_t config_side, uint32_t owner_lockdown,
                                  uint32_t *mp_index);

/**
 * Apply the NVM info configuration parameters from the owner block.
 *
 * @param info A pointer to an NVM info configuration.
 * @return error code.
 */
rom_error_t owner_block_info_apply(const owner_nvm_info_config_t *info);

/**
 * Lock the NVM info configuration parameters as requested by the owner block.
 *
 * @param info A pointer to an NVM info configuration.
 * @return error code.
 */
rom_error_t owner_block_info_lockdown(const owner_nvm_info_config_t *info);

/**
 * Enable erase on the ISFB info page.
 *
 * Unconditionally enables erase on the ISFB info page. This function is used
 * to enable the erase policy for the ISFB info page.
 *
 * The function does not enable erase on the ISFB info page if the owner config
 * does not contain the ISFB or info page owner blocks. The settings are also
 * ignored if the device is not in the `kOwnershipStateLockedOwner` state.
 *
 * @param bootdata The current boot data.
 * @param owner_config The owner configuration.
 *
 * @return The result of the operation.
 */
rom_error_t owner_block_info_isfb_erase_enable(
    boot_data_t *bootdata, const owner_config_t *owner_config);

rom_error_t owner_keyring_find_key(const owner_application_keyring_t *keyring,
                                   uint32_t key_id, size_t *index);

/**
 * Finds an ML-DSA-87 or hybrid ML-DSA-87 + SLH-DSA application key in the
 * keyring by matching the full 32-bit `key_alg` and all 48 bytes of the
 * `OT-APPK-v1` SHA-384 commitment.
 *
 * @param keyring The application keyring to search.
 * @param key_alg Exact algorithm (`kOwnershipKeyAlgMldsa87Only` or
 *                `kOwnershipKeyAlgMldsa87Hybrid`).
 * @param commitment Expected 48-byte big-endian `OT-APPK-v1` commitment.
 * @param[out] index Index of the matching key on success.
 * @return `kErrorOk` if found, else `kErrorOwnershipKeyNotFound`.
 */
OT_WARN_UNUSED_RESULT
rom_error_t owner_keyring_find_mldsa_key(
    const owner_application_keyring_t *keyring, uint32_t key_alg,
    const hmac_sha384_digest_t *commitment, size_t *index);

/**
 * Apply the rescue configuration parameters in the owner block.
 *
 * This function sets up the trigger detection when a GPIO trigger specified in
 * the configuration.
 *
 * @param rescue A pointer to the rescue configuration.
 * @return error code.
 */
rom_error_t owner_block_rescue_apply(const owner_rescue_config_t *rescue);

/**
 * Determine whether the given key is on owner page 0 or page 1.
 *
 * @return page number.
 */
size_t owner_block_key_page(const owner_application_key_t *key);

/**
 * Determine whether a particular rescue command is allowed.
 *
 * @param rescue A pointer to the rescue configuration.
 * @param command The rescue command to check.
 * @return kHardenedBoolTrue if allowed.
 */
hardened_bool_t owner_rescue_command_allowed(
    const owner_rescue_config_t *rescue, uint32_t command);

/**
 * Measure the content of the owner page.
 *
 * @param page The owner page to measure.
 * @param measurement The measurement value.
 */
void owner_block_measurement(size_t page, hmac_digest_t *mesaurment);
#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus
#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_OWNER_BLOCK_H_
