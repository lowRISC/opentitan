// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_DICE_KEYS_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_DICE_KEYS_H_

#include <stdint.h>

#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"

#ifdef __cplusplus
extern "C" {
#endif

extern const sc_keymgr_dpe_ecc_key_t kDiceKeyUds;
extern const sc_keymgr_dpe_ecc_key_t kDiceKeyCdi0;
extern const sc_keymgr_dpe_ecc_key_t kDiceKeyCdi1;

/**
 * Returns a copy of `key->keymgr_dpe_diversifier` targeting `slot`.
 *
 * Keeps the static `kDiceKey*` descriptors intact while allowing callers to
 * derive keys from any active DPE attestation slot (e.g., Slot 2 in the 2-slot
 * ping-pong schedule).
 *
 * Preconditions (enforced via `HARDENED_CHECK_*` traps):
 * - `key` and `key->keymgr_dpe_diversifier` must be non-NULL.
 * - `slot` must be an attestation slot (`1 <= slot <
 *   KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT`; sealing Slot 0 is rejected).
 *
 * @param key DICE key descriptor providing salt and version.
 * @param slot Hardware `keymgr_dpe` source slot index (`>= 1`).
 * @return Copy of the diversifier with `sel_src_slot` set to `slot`.
 */
sc_keymgr_dpe_diversification_t dice_key_diversifier_for_slot(
    const sc_keymgr_dpe_ecc_key_t *key, uint32_t slot);

#ifdef __cplusplus
}
#endif

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_DICE_KEYS_H_
