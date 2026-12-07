// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom/sigverify_otp_keys.h"

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/otp.h"
#include "sw/device/silicon_creator/lib/drivers/rnd.h"
#include "sw/device/silicon_creator/lib/error.h"

#include "hw/top/otp_ctrl_regs.h"

enum {
  // The size of the `ROT_CREATOR_AUTH_CODESIGN` partition ignoring the size of
  // the partition digest.
  kAuthCodesignPartitionSize =
      OTP_CTRL_PARAM_ROT_CREATOR_AUTH_CODESIGN_SIZE -
      OTP_CTRL_PARAM_ROT_CREATOR_AUTH_CODESIGN_DIGEST_SIZE,

  kAuthCodesignPartitionSizeInWords =
      kAuthCodesignPartitionSize / sizeof(uint32_t),

  // Size of the hashed message portion of `ROT_CREATOR_AUTH_CODESIGN`
  // (4 * 52 B slots + 224 B zero-filled reserved = 432 B).
  kAuthcodesignPartitionMsgSize =
      kAuthCodesignPartitionSize - sizeof(hmac_digest_t),

  // The size of the `ROT_CREATOR_AUTH_STATE` partition ignoring the size of the
  // partition digest.
  kAuthStatePartitionSize = OTP_CTRL_PARAM_ROT_CREATOR_AUTH_STATE_SIZE -
                            OTP_CTRL_PARAM_ROT_CREATOR_AUTH_STATE_DIGEST_SIZE,

  kAuthStatePartitionSizeInWords = kAuthStatePartitionSize / sizeof(uint32_t),
};

static_assert(sizeof(sigverify_otp_keys_t) == kAuthCodesignPartitionSize,
              "Size of sigverify_otp_keys_t must match the size of the OTP "
              "partition.");
static_assert(
    sizeof(sigverify_otp_key_states_t) == kAuthStatePartitionSize,
    "Size of sigverify_otp_key_states_t must match the size of the OTP "
    "partition.");

/**
 * Canonical 128-byte preimage for unified OTP Root Key commitment `H_root`.
 */
typedef struct root_key_commit_preimage {
  uint8_t prefix[kSigVerifyOtpRootPrefixLen];
  uint32_t alg_id;
  ecdsa_p256_public_key_t ecdsa_key;
  uint8_t pq_anchor[kSigVerifyOtpRootPqAnchorBytes];
} root_key_commit_preimage_t;

OT_ASSERT_MEMBER_OFFSET(root_key_commit_preimage_t, prefix, 0);
OT_ASSERT_MEMBER_OFFSET(root_key_commit_preimage_t, alg_id, 12);
OT_ASSERT_MEMBER_OFFSET(root_key_commit_preimage_t, ecdsa_key, 16);
OT_ASSERT_MEMBER_OFFSET(root_key_commit_preimage_t, pq_anchor, 80);
OT_ASSERT_SIZE(root_key_commit_preimage_t, 128);

static const uint8_t kRootKeyCommitPrefix[kSigVerifyOtpRootPrefixLen] = {
    'O', 'T', '-', 'R', 'O', 'O', 'T', '-', 'v', '1', 0, 0,
};

/**
 * Determines whether a key is valid in the RMA life cycle state.
 *
 * Only test and production keys that are valid in the RMA life cycle state.
 *
 * @param key_type Type of the key.
 * @return The result of the operation.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t key_is_valid_in_lc_state_rma(sigverify_key_type_t key_type) {
  switch (launder32(key_type)) {
    case kSigverifyKeyTypeTest:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeTest);
      return kErrorOk;
    case kSigverifyKeyTypeProd:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProd);
      return kErrorOk;
    case kSigverifyKeyTypeDev:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeDev);
      return kErrorOk;
    default:
      HARDENED_TRAP();
      OT_UNREACHABLE();
  }
}

/**
 * Determines whether a key is valid in the DEV life cycle state.
 *
 * Only production and development keys are valid in the DEV life cycle state.
 *
 * @param key_type Type of the key.
 * @return The result of the operation.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t key_is_valid_in_lc_state_dev(sigverify_key_type_t key_type) {
  switch (launder32(key_type)) {
    case kSigverifyKeyTypeTest:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeTest);
      return kErrorSigverifyBadKey;
    case kSigverifyKeyTypeProd:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProd);
      return kErrorOk;
    case kSigverifyKeyTypeDev:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeDev);
      return kErrorOk;
    default:
      HARDENED_TRAP();
      OT_UNREACHABLE();
  }
}

/**
 * Determines whether a key is valid in PROD and PROD_END life cycle states.
 *
 * Only production keys are valid in PROD and PROD_END life cycle states.
 *
 * @param key_type Type of the key.
 * @return The result of the operation.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t key_is_valid_in_lc_state_prod(
    sigverify_key_type_t key_type) {
  switch (launder32(key_type)) {
    case kSigverifyKeyTypeTest:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeTest);
      return kErrorSigverifyBadKey;
    case kSigverifyKeyTypeProd:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProd);
      return kErrorOk;
    case kSigverifyKeyTypeDev:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeDev);
      return kErrorSigverifyBadKey;
    default:
      HARDENED_TRAP();
      OT_UNREACHABLE();
  }
}

/**
 * Determines whether a key is valid in TEST_UNLOCKED_* life cycle states.
 *
 * Only test and production keys are valid in TEST_UNLOCKED_* states.
 *
 * @param key_type Type of the key.
 * @return The result of the operation.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t key_is_valid_in_lc_state_test(
    sigverify_key_type_t key_type) {
  switch (launder32(key_type)) {
    case kSigverifyKeyTypeTest:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeTest);
      return kErrorOk;
    case kSigverifyKeyTypeProd:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProd);
      return kErrorOk;
    case kSigverifyKeyTypeDev:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeDev);
      return kErrorOk;
    default:
      HARDENED_TRAP();
      OT_UNREACHABLE();
  }
}

/**
 * Determines whether a given key is valid in the given life cycle state.
 *
 * @param key_type Type of the key.
 * @param lc_state Life cycle state of the device.
 * @return The result of the operation.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t key_is_valid(sigverify_key_type_t key_type,
                                lifecycle_state_t lc_state) {
  switch (launder32(lc_state)) {
    case kLcStateTest:
      HARDENED_CHECK_EQ(lc_state, kLcStateTest);
      return key_is_valid_in_lc_state_test(key_type);
    case kLcStateProd:
      HARDENED_CHECK_EQ(lc_state, kLcStateProd);
      return key_is_valid_in_lc_state_prod(key_type);
    case kLcStateProdEnd:
      HARDENED_CHECK_EQ(lc_state, kLcStateProdEnd);
      return key_is_valid_in_lc_state_prod(key_type);
    case kLcStateDev:
      HARDENED_CHECK_EQ(lc_state, kLcStateDev);
      return key_is_valid_in_lc_state_dev(key_type);
    case kLcStateRma:
      HARDENED_CHECK_EQ(lc_state, kLcStateRma);
      return key_is_valid_in_lc_state_rma(key_type);
    default:
      HARDENED_TRAP();
      OT_UNREACHABLE();
  }
}

rom_error_t sigverify_otp_keys_init(sigverify_otp_key_ctx_t *ctx) {
  uint32_t *raw_buffer = (uint32_t *)&ctx->keys;
  size_t i;
  for (i = 0; launder32(i) < kAuthCodesignPartitionSizeInWords; ++i) {
    raw_buffer[i] = otp_read32(OTP_CTRL_PARAM_ROT_CREATOR_AUTH_CODESIGN_OFFSET +
                               i * sizeof(uint32_t));
  }
  HARDENED_CHECK_EQ(i, kAuthCodesignPartitionSizeInWords);

  uint32_t *raw_state = (uint32_t *)&ctx->states;
  for (i = 0; launder32(i) < kAuthStatePartitionSizeInWords; ++i) {
    raw_state[i] = otp_read32(OTP_CTRL_PARAM_ROT_CREATOR_AUTH_STATE_OFFSET +
                              i * sizeof(uint32_t));
  }
  HARDENED_CHECK_EQ(i, kAuthStatePartitionSizeInWords);
  return sigverify_otp_keys_check(ctx);
}

rom_error_t sigverify_otp_keys_check(sigverify_otp_key_ctx_t *ctx) {
  hmac_digest_t got;
  hmac_sha256(&ctx->keys, kAuthcodesignPartitionMsgSize, &got);
  hardened_bool_t eq = hardened_memeq(
      got.digest, ctx->keys.integrity_measurement.digest, kHmacDigestNumWords);
  if (launder32(eq) != kHardenedBoolTrue) {
    return kErrorSigverifyBadAuthPartition;
  }
  HARDENED_CHECK_EQ(eq, kHardenedBoolTrue);
  return kErrorOk;
}

void sigverify_otp_root_key_commit_compute(
    uint32_t alg_id, const ecdsa_p256_public_key_t *ecdsa_key,
    const uint8_t pq_anchor[kSigVerifyOtpRootPqAnchorBytes],
    hmac_sha384_digest_t *commit) {
  root_key_commit_preimage_t preimage;
  memcpy(preimage.prefix, kRootKeyCommitPrefix, sizeof(preimage.prefix));
  preimage.alg_id = alg_id;
  memcpy(&preimage.ecdsa_key, ecdsa_key, sizeof(preimage.ecdsa_key));
  if (pq_anchor != NULL) {
    memcpy(preimage.pq_anchor, pq_anchor, sizeof(preimage.pq_anchor));
  } else {
    memset(preimage.pq_anchor, 0, sizeof(preimage.pq_anchor));
  }
  hmac_sha384(&preimage, sizeof(preimage), commit);
}

rom_error_t sigverify_otp_root_key_verify(
    const sigverify_otp_key_ctx_t *ctx, lifecycle_state_t lc_state,
    uint32_t alg_id, const ecdsa_p256_public_key_t *ecdsa_key,
    const uint8_t pq_anchor[kSigVerifyOtpRootPqAnchorBytes],
    size_t *out_slot_index, sigverify_key_type_t *out_key_type) {
  if (out_slot_index != NULL) {
    *out_slot_index = UINT32_MAX;
  }
  if (out_key_type != NULL) {
    *out_key_type = (sigverify_key_type_t)0;
  }

  hmac_sha384_digest_t expected_commit;
  sigverify_otp_root_key_commit_compute(alg_id, ecdsa_key, pq_anchor,
                                        &expected_commit);

  size_t cand_key_index = UINT32_MAX;

  // Randomize the start index to harden against timing/power side-channel
  // prediction of which slot matched.
  size_t i =
      ((uint64_t)rnd_uint32() * (uint64_t)kSigVerifyOtpKeysRootCount) >> 32;

  // Forward and backward loop counters verify that all 4 slots were inspected.
  size_t iter_cnt = 0;
  size_t r_iter_cnt = kSigVerifyOtpKeysRootCount - 1;
  for (; launder32(iter_cnt) < kSigVerifyOtpKeysRootCount &&
         launder32(r_iter_cnt) < kSigVerifyOtpKeysRootCount;
       ++iter_cnt, --r_iter_cnt) {
    // Check OTP provisioning state and SHA-384 commitment match BEFORE
    // `key_is_valid()` so blank/revoked slots (key_type == 0) never trap.
    if (launder32(ctx->states.root[i]) == kSigVerifyKeyAuthStateProvisioned) {
      HARDENED_CHECK_EQ(ctx->states.root[i], kSigVerifyKeyAuthStateProvisioned);
      hardened_bool_t commit_eq =
          hardened_memeq(ctx->keys.slots[i].key_commit.digest,
                         expected_commit.digest, kHmacSha384DigestNumWords);
      if (launder32(commit_eq) == kHardenedBoolTrue) {
        HARDENED_CHECK_EQ(commit_eq, kHardenedBoolTrue);
        rom_error_t error = key_is_valid(ctx->keys.slots[i].key_type, lc_state);
        if (launder32(error) == kErrorOk) {
          HARDENED_CHECK_EQ(error, kErrorOk);
          cand_key_index = i;
        }
      }
    }
    i++;
    if (launder32(i) >= kSigVerifyOtpKeysRootCount) {
      i -= kSigVerifyOtpKeysRootCount;
    }
    HARDENED_CHECK_LT(i, kSigVerifyOtpKeysRootCount);
  }
  HARDENED_CHECK_EQ(iter_cnt, kSigVerifyOtpKeysRootCount);
  HARDENED_CHECK_EQ(r_iter_cnt, SIZE_MAX);

  // Redundant second verification pass over the matched slot.
  if (launder32(cand_key_index) < kSigVerifyOtpKeysRootCount) {
    HARDENED_CHECK_LT(cand_key_index, kSigVerifyOtpKeysRootCount);
    if (launder32(ctx->states.root[cand_key_index]) ==
        kSigVerifyKeyAuthStateProvisioned) {
      HARDENED_CHECK_EQ(ctx->states.root[cand_key_index],
                        kSigVerifyKeyAuthStateProvisioned);
      hardened_bool_t commit_eq =
          hardened_memeq(ctx->keys.slots[cand_key_index].key_commit.digest,
                         expected_commit.digest, kHmacSha384DigestNumWords);
      if (launder32(commit_eq) == kHardenedBoolTrue) {
        HARDENED_CHECK_EQ(commit_eq, kHardenedBoolTrue);
        rom_error_t error =
            key_is_valid(ctx->keys.slots[cand_key_index].key_type, lc_state);
        HARDENED_CHECK_EQ(error, kErrorOk);
        if (out_slot_index != NULL) {
          *out_slot_index = cand_key_index;
        }
        if (out_key_type != NULL) {
          *out_key_type = ctx->keys.slots[cand_key_index].key_type;
        }
        return error;
      }
    }
  }
  return kErrorSigverifyBadEcdsaKey;
}
