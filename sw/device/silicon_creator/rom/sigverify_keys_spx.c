// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom/sigverify_keys_spx.h"

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"
#include "sw/device/silicon_creator/rom/sigverify_otp_keys.h"

/**
 * Helper to build the 48-byte SLH-DSA `pq_anchor` (`spx_key[32] ||
 * config_id[4 LE] || 0^12`) and verify against OTP.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t verify_spx_variant(
    const sigverify_otp_key_ctx_t *sigverify_ctx,
    const ecdsa_p256_public_key_t *ecdsa_key,
    const sigverify_spx_key_t *spx_key, lifecycle_state_t lc_state,
    uint32_t alg_id, sigverify_spx_config_id_t config_id,
    size_t *out_slot_index, sigverify_key_type_t *out_key_type) {
  uint8_t pq_anchor[kSigVerifyOtpRootPqAnchorBytes];
  memset(pq_anchor, 0, sizeof(pq_anchor));
  static_assert(sizeof(spx_key->data) + sizeof(uint32_t) <= sizeof(pq_anchor),
                "SPX pq_anchor overflow.");
  memcpy(pq_anchor, spx_key->data, sizeof(spx_key->data));
  uint32_t cfg_word = (uint32_t)config_id;
  memcpy(pq_anchor + sizeof(spx_key->data), &cfg_word, sizeof(cfg_word));

  return sigverify_otp_root_key_verify(sigverify_ctx, lc_state, alg_id,
                                       ecdsa_key, pq_anchor, out_slot_index,
                                       out_key_type);
}

rom_error_t sigverify_spx_root_key_verify(
    const sigverify_otp_key_ctx_t *sigverify_ctx,
    const ecdsa_p256_public_key_t *ecdsa_key,
    const sigverify_spx_key_t *spx_key, lifecycle_state_t lc_state,
    sigverify_spx_config_id_t *out_config, size_t *out_slot_index,
    sigverify_key_type_t *out_key_type) {
  *out_config = (sigverify_spx_config_id_t)0;

  rom_error_t error = verify_spx_variant(
      sigverify_ctx, ecdsa_key, spx_key, lc_state,
      kOwnershipKeyAlgHybridSpxPure, kSigverifySpxConfigIdSha2128s,
      out_slot_index, out_key_type);
  if (launder32(error) == kErrorOk) {
    HARDENED_CHECK_EQ(error, kErrorOk);
    *out_config = kSigverifySpxConfigIdSha2128s;
    return error;
  }

  error = verify_spx_variant(sigverify_ctx, ecdsa_key, spx_key, lc_state,
                             kOwnershipKeyAlgHybridSpxPrehash,
                             kSigverifySpxConfigIdSha2128sPrehash,
                             out_slot_index, out_key_type);
  if (launder32(error) == kErrorOk) {
    HARDENED_CHECK_EQ(error, kErrorOk);
    *out_config = kSigverifySpxConfigIdSha2128sPrehash;
    return error;
  }

  return kErrorSigverifyBadEcdsaKey;
}
