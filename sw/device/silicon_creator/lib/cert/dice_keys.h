// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_DICE_KEYS_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_DICE_KEYS_H_

#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"

extern const sc_keymgr_dpe_ecc_key_t kDiceKeyUds;
extern const sc_keymgr_dpe_ecc_key_t kDiceKeyCdi0;
extern const sc_keymgr_dpe_ecc_key_t kDiceKeyCdi1;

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
