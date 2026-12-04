// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom/sigverify_keys_ecdsa_p256.h"

#include "sw/device/silicon_creator/lib/ownership/datatypes.h"
#include "sw/device/silicon_creator/rom/sigverify_otp_keys.h"

rom_error_t sigverify_ecdsa_p256_root_key_verify(
    const sigverify_otp_key_ctx_t *sigverify_ctx,
    const ecdsa_p256_public_key_t *ecdsa_key, lifecycle_state_t lc_state,
    size_t *out_slot_index, sigverify_key_type_t *out_key_type) {
  return sigverify_otp_root_key_verify(
      sigverify_ctx, lc_state, kOwnershipKeyAlgEcdsaP256, ecdsa_key,
      /*pq_anchor=*/NULL, out_slot_index, out_key_type);
}
