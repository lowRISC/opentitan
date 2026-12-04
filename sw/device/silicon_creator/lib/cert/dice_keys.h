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
 * Keymgr DPE diversifiers for ML-DSA-87 DICE attestation keys.
 *
 * Ports the 32-byte ML-DSA-87 salts from `earlgrey_1.0.0` onto `keymgr_dpe`
 * (`sel_src_slot` is overridden by callers using the active hardware DPE slot).
 */
extern const sc_keymgr_dpe_diversification_t kMldsa87UdsKeymgrDiversifier;
extern const sc_keymgr_dpe_diversification_t kMldsa87Cdi0KeymgrDiversifier;
extern const sc_keymgr_dpe_diversification_t kMldsa87Cdi1KeymgrDiversifier;

/**
 * Returns a copy of `key->keymgr_dpe_diversifier` targeting `slot`.
 *
 * Keeps the static `kDiceKey*` descriptors intact while allowing callers to
 * derive keys from any active DPE attestation slot (e.g., Slot 2 in the 2-slot
 * ping-pong schedule).
 *
 * @param key DICE key descriptor providing salt and version.
 * @param slot Hardware `keymgr_dpe` source slot index.
 * @return Copy of the diversifier with `sel_src_slot` set to `slot`.
 */
sc_keymgr_dpe_diversification_t dice_key_diversifier_for_slot(
    const sc_keymgr_dpe_ecc_key_t *key, uint32_t slot);

#ifdef __cplusplus
}
#endif

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_DICE_KEYS_H_
