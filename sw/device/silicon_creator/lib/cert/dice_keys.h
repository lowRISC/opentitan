// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_DICE_KEYS_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_DICE_KEYS_H_

#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"

extern const sc_keymgr_dpe_ecc_key_t kDiceKeyUds;
extern const sc_keymgr_dpe_ecc_key_t kDiceKeyCdi0;
extern const sc_keymgr_dpe_ecc_key_t kDiceKeyCdi1;

enum {
  /** AttestationKeySeeds indices matching `nvm_info_field.h`. */
  kDiceKeyUdsSeedIdx = 0,
  kDiceKeyCdi0SeedIdx = 1,
  kDiceKeyCdi1SeedIdx = 2,
};

/**
 * Keymgr DPE diversifiers for ML-DSA-87 DICE attestation keys.
 *
 * Ports the 32-byte ML-DSA-87 salts from `earlgrey_1.0.0` onto `keymgr_dpe`
 * (`sel_src_slot` is overridden by callers using the active hardware DPE slot).
 */
extern const sc_keymgr_dpe_diversification_t kMldsa87UdsKeymgrDiversifier;
extern const sc_keymgr_dpe_diversification_t kMldsa87Cdi0KeymgrDiversifier;
extern const sc_keymgr_dpe_diversification_t kMldsa87Cdi1KeymgrDiversifier;

/**
 * Fixed `keymgr_dpe` attestation slots for the `1 -> 2 -> 2 -> 1` schedule.
 */
enum {
  kDiceUdsAttestSlot = 1,
  kDiceCreatorIntAttestSlot = 2,
  kDiceCdi0AttestSlot = 2,
  kDiceCdi1AttestSlot = 1,
};

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_DICE_KEYS_H_
