// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/cert/dice_keys.h"
#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"

// ML-DSA-87 UDS attestation key diversifier constants (ported from
// earlgrey_1.0.0).
const sc_keymgr_dpe_diversification_t kMldsa87UdsKeymgrDiversifier = {
    .salt =
        {
            0xe99e7925,
            0x400ae269,
            0x3fbcd8aa,
            0xeb6a5f83,
            0x19187f97,
            0x2b345e09,
            0x1be6629f,
            0x5297f218,
        },
    .version = 0,
    .sel_src_slot = kDiceUdsAttestSlot,
};

// ML-DSA-87 CDI_0 attestation key diversifier constants (ported from
// earlgrey_1.0.0).
const sc_keymgr_dpe_diversification_t kMldsa87Cdi0KeymgrDiversifier = {
    .salt =
        {
            0x3547a824,
            0x38d7b581,
            0x577165fb,
            0x0ce6ce17,
            0x37f43828,
            0x2cb11798,
            0xd13d78e7,
            0xfd67e2f4,
        },
    .version = 0,
    .sel_src_slot = kDiceCdi0AttestSlot,
};

// ML-DSA-87 CDI_1 attestation key diversifier constants (ported from
// earlgrey_1.0.0).
const sc_keymgr_dpe_diversification_t kMldsa87Cdi1KeymgrDiversifier = {
    .salt =
        {
            0x4db2a610,
            0x405b7748,
            0xba3ba3eb,
            0xdc928ebb,
            0xd658b44c,
            0x16a0fc10,
            0x2cbe44cd,
            0x6ec31567,
        },
    .version = 0,
    .sel_src_slot = kDiceCdi1AttestSlot,
};
