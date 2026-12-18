// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom/sigverify_otp_keys.h"

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/otp.h"
#include "sw/device/silicon_creator/lib/drivers/rnd.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_commitment.h"

#include "hw/top/otp_ctrl_regs.h"

enum {
  // The size of the `ROT_CREATOR_AUTH_CODESIGN` partition ignoring the size of
  // the partition digest.
  kAuthCodesignPartitionSize =
      OTP_CTRL_PARAM_ROT_CREATOR_AUTH_CODESIGN_SIZE -
      OTP_CTRL_PARAM_ROT_CREATOR_AUTH_CODESIGN_DIGEST_SIZE,

  kAuthCodesignPartitionSizeInWords =
      kAuthCodesignPartitionSize / sizeof(uint32_t),

  // The size of the `ROT_CREATOR_AUTH_CODESIGN` region covered by the
  // SHA-384 integrity hash (8 unified 52-byte root key slots = 416 bytes).
  kAuthcodesignPartitionMsgSize =
      kAuthCodesignPartitionSize - sizeof(hmac_sha384_digest_t),

  kAuthcodesignPartitionMsgSizeInWords =
      kAuthcodesignPartitionMsgSize / sizeof(uint32_t),

  // The size of the `ROT_CREATOR_AUTH_STATE` partition ignoring the size of the
  // partition digest.
  kAuthStatePartitionSize = OTP_CTRL_PARAM_ROT_CREATOR_AUTH_STATE_SIZE -
                            OTP_CTRL_PARAM_ROT_CREATOR_AUTH_STATE_DIGEST_SIZE,

  kAuthStatePartitionSizeInWords = kAuthStatePartitionSize / sizeof(uint32_t),

  // Mask applied when comparing `CREATOR_SW_CFG_SIGVERIFY_SPX_EN` against
  // `kSigverifyMldsaOnlyAllowGate` (0x8d6c8c17) so the raw second-share value
  // is not emitted as an immediate constant in ROM code.
  kAllowGateCompareMask = 0x5c3a91e4u,
  kAllowGateCompareExpected =
      kSigverifyMldsaOnlyAllowGate ^ kAllowGateCompareMask,
};

static_assert(sizeof(sigverify_otp_keys_t) == kAuthCodesignPartitionSize,
              "Size of sigverify_otp_keys_t must match the size of the OTP "
              "partition.");
static_assert(
    sizeof(sigverify_otp_key_states_t) == kAuthStatePartitionSize,
    "Size of sigverify_otp_key_states_t must match the size of the OTP "
    "partition.");

/**
 * Checks whether the OTP ML-DSA-only allow gate is provisioned to
 * `kSigverifyMldsaOnlyAllowGate` (0x8d6c8c17).
 *
 * Any other value (including blank / 0) denies ML-DSA-only slots.
 *
 * @return `kErrorOk` if allowed, `kErrorSigverifyBadKey` otherwise.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t mldsa_only_allow_gate_check(void) {
  uint32_t gate =
      otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_SIGVERIFY_SPX_EN_OFFSET);
  uint32_t masked = launder32(gate) ^ launder32(kAllowGateCompareMask);
  if (launder32(masked) == kAllowGateCompareExpected) {
    HARDENED_CHECK_EQ(masked, kAllowGateCompareExpected);
    return kErrorOk;
  }
  HARDENED_CHECK_NE(masked, kAllowGateCompareExpected);
  return kErrorSigverifyBadKey;
}

/**
 * Verifies that `expected_alg_id` matches the required slot mode.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t check_alg_id(uint32_t expected_alg_id,
                                sigverify_mldsa87_alg_id_t required_alg_id) {
  if (launder32(expected_alg_id) == (uint32_t)required_alg_id) {
    HARDENED_CHECK_EQ(expected_alg_id, (uint32_t)required_alg_id);
    return kErrorOk;
  }
  HARDENED_CHECK_NE(expected_alg_id, (uint32_t)required_alg_id);
  return kErrorSigverifyBadKey;
}

/**
 * Determines whether a key is valid in the RMA life cycle state.
 *
 * Test, Dev, and Prod keys are valid in RMA; ML-DSA-only slots require the
 * OTP allow gate.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t key_is_valid_in_lc_state_rma(sigverify_key_type_t key_type,
                                                uint32_t expected_alg_id) {
  switch (launder32(key_type)) {
    case kSigverifyKeyTypeTestMldsaOnly:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeTestMldsaOnly);
      HARDENED_RETURN_IF_ERROR(
          check_alg_id(expected_alg_id, kSigverifyMldsa87AlgOnly));
      return mldsa_only_allow_gate_check();
    case kSigverifyKeyTypeDevMldsaOnly:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeDevMldsaOnly);
      HARDENED_RETURN_IF_ERROR(
          check_alg_id(expected_alg_id, kSigverifyMldsa87AlgOnly));
      return mldsa_only_allow_gate_check();
    case kSigverifyKeyTypeProdMldsaOnly:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProdMldsaOnly);
      HARDENED_RETURN_IF_ERROR(
          check_alg_id(expected_alg_id, kSigverifyMldsa87AlgOnly));
      return mldsa_only_allow_gate_check();
    case kSigverifyKeyTypeTestHybrid:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeTestHybrid);
      return check_alg_id(expected_alg_id, kSigverifyMldsa87AlgHybrid);
    case kSigverifyKeyTypeDevHybrid:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeDevHybrid);
      return check_alg_id(expected_alg_id, kSigverifyMldsa87AlgHybrid);
    case kSigverifyKeyTypeProdHybrid:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProdHybrid);
      return check_alg_id(expected_alg_id, kSigverifyMldsa87AlgHybrid);
    default:
      return kErrorSigverifyBadKey;
  }
}

/**
 * Determines whether a key is valid in the DEV life cycle state.
 *
 * Dev and Prod keys are valid in DEV; ML-DSA-only slots require the OTP allow
 * gate.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t key_is_valid_in_lc_state_dev(sigverify_key_type_t key_type,
                                                uint32_t expected_alg_id) {
  switch (launder32(key_type)) {
    case kSigverifyKeyTypeTestMldsaOnly:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeTestMldsaOnly);
      return kErrorSigverifyBadKey;
    case kSigverifyKeyTypeTestHybrid:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeTestHybrid);
      return kErrorSigverifyBadKey;
    case kSigverifyKeyTypeDevMldsaOnly:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeDevMldsaOnly);
      HARDENED_RETURN_IF_ERROR(
          check_alg_id(expected_alg_id, kSigverifyMldsa87AlgOnly));
      return mldsa_only_allow_gate_check();
    case kSigverifyKeyTypeProdMldsaOnly:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProdMldsaOnly);
      HARDENED_RETURN_IF_ERROR(
          check_alg_id(expected_alg_id, kSigverifyMldsa87AlgOnly));
      return mldsa_only_allow_gate_check();
    case kSigverifyKeyTypeDevHybrid:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeDevHybrid);
      return check_alg_id(expected_alg_id, kSigverifyMldsa87AlgHybrid);
    case kSigverifyKeyTypeProdHybrid:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProdHybrid);
      return check_alg_id(expected_alg_id, kSigverifyMldsa87AlgHybrid);
    default:
      return kErrorSigverifyBadKey;
  }
}

/**
 * Determines whether a key is valid in PROD and PROD_END life cycle states.
 *
 * Only Prod keys are valid; ML-DSA-only Prod slots require the OTP allow gate.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t key_is_valid_in_lc_state_prod(sigverify_key_type_t key_type,
                                                 uint32_t expected_alg_id) {
  switch (launder32(key_type)) {
    case kSigverifyKeyTypeTestMldsaOnly:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeTestMldsaOnly);
      return kErrorSigverifyBadKey;
    case kSigverifyKeyTypeTestHybrid:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeTestHybrid);
      return kErrorSigverifyBadKey;
    case kSigverifyKeyTypeDevMldsaOnly:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeDevMldsaOnly);
      return kErrorSigverifyBadKey;
    case kSigverifyKeyTypeDevHybrid:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeDevHybrid);
      return kErrorSigverifyBadKey;
    case kSigverifyKeyTypeProdMldsaOnly:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProdMldsaOnly);
      HARDENED_RETURN_IF_ERROR(
          check_alg_id(expected_alg_id, kSigverifyMldsa87AlgOnly));
      return mldsa_only_allow_gate_check();
    case kSigverifyKeyTypeProdHybrid:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProdHybrid);
      return check_alg_id(expected_alg_id, kSigverifyMldsa87AlgHybrid);
    default:
      return kErrorSigverifyBadKey;
  }
}

/**
 * Determines whether a key is valid in TEST_UNLOCKED_* life cycle states.
 *
 * Test, Dev, and Prod keys are valid. Per the ML-DSA allow-gate policy,
 * `kSigverifyKeyTypeTestMldsaOnly` is accepted even when the OTP allow gate is
 * not set; `DevMldsaOnly` and `ProdMldsaOnly` still require the OTP allow gate.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t key_is_valid_in_lc_state_test(sigverify_key_type_t key_type,
                                                 uint32_t expected_alg_id) {
  switch (launder32(key_type)) {
    case kSigverifyKeyTypeTestMldsaOnly:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeTestMldsaOnly);
      return check_alg_id(expected_alg_id, kSigverifyMldsa87AlgOnly);
    case kSigverifyKeyTypeDevMldsaOnly:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeDevMldsaOnly);
      HARDENED_RETURN_IF_ERROR(
          check_alg_id(expected_alg_id, kSigverifyMldsa87AlgOnly));
      return mldsa_only_allow_gate_check();
    case kSigverifyKeyTypeProdMldsaOnly:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProdMldsaOnly);
      HARDENED_RETURN_IF_ERROR(
          check_alg_id(expected_alg_id, kSigverifyMldsa87AlgOnly));
      return mldsa_only_allow_gate_check();
    case kSigverifyKeyTypeTestHybrid:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeTestHybrid);
      return check_alg_id(expected_alg_id, kSigverifyMldsa87AlgHybrid);
    case kSigverifyKeyTypeDevHybrid:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeDevHybrid);
      return check_alg_id(expected_alg_id, kSigverifyMldsa87AlgHybrid);
    case kSigverifyKeyTypeProdHybrid:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProdHybrid);
      return check_alg_id(expected_alg_id, kSigverifyMldsa87AlgHybrid);
    default:
      return kErrorSigverifyBadKey;
  }
}

/**
 * Determines whether a given key is valid in the given life cycle state and
 * matches the requested slot mode (`expected_alg_id`).
 *
 * @param key_type Type of the key.
 * @param lc_state Life cycle state of the device.
 * @param expected_alg_id Sparse algorithm ID hashed into the commitment.
 * @return The result of the operation.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t key_is_valid(sigverify_key_type_t key_type,
                                lifecycle_state_t lc_state,
                                uint32_t expected_alg_id) {
  switch (launder32(lc_state)) {
    case kLcStateTest:
      HARDENED_CHECK_EQ(lc_state, kLcStateTest);
      return key_is_valid_in_lc_state_test(key_type, expected_alg_id);
    case kLcStateProd:
      HARDENED_CHECK_EQ(lc_state, kLcStateProd);
      return key_is_valid_in_lc_state_prod(key_type, expected_alg_id);
    case kLcStateProdEnd:
      HARDENED_CHECK_EQ(lc_state, kLcStateProdEnd);
      return key_is_valid_in_lc_state_prod(key_type, expected_alg_id);
    case kLcStateDev:
      HARDENED_CHECK_EQ(lc_state, kLcStateDev);
      return key_is_valid_in_lc_state_dev(key_type, expected_alg_id);
    case kLcStateRma:
      HARDENED_CHECK_EQ(lc_state, kLcStateRma);
      return key_is_valid_in_lc_state_rma(key_type, expected_alg_id);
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
  hmac_sha384_digest_t got;
  uint32_t i = 0;
  for (; launder32(i) < kHmacSha384DigestNumWords; ++i) {
    got.digest[i] = launder32(~ctx->keys.integrity_measurement.digest[i]);
  }
  HARDENED_CHECK_EQ(i, kHmacSha384DigestNumWords);
  hmac_sha384(&ctx->keys, kAuthcodesignPartitionMsgSize, &got);
  if (launder32(
          hardened_memeq(got.digest, ctx->keys.integrity_measurement.digest,
                         kHmacSha384DigestNumWords)) != kHardenedBoolTrue) {
    hardened_memshred(got.digest, kHmacSha384DigestNumWords);
    return kErrorSigverifyBadAuthPartition;
  }
  HARDENED_CHECK_EQ(
      hardened_memeq(got.digest, ctx->keys.integrity_measurement.digest,
                     kHmacSha384DigestNumWords),
      kHardenedBoolTrue);
  hardened_memshred(got.digest, kHmacSha384DigestNumWords);
  return kErrorOk;
}

/**
 * Utility function to get a key entry from any array.
 *
 * @param array An array.
 * @param entry_size Size of each entry in `array`.
 * @param entry_index Index of the entry to get.
 * @return Requested entry.
 */
OT_WARN_UNUSED_RESULT
static inline const sigverify_rom_key_header_t *array_get_generic(
    const sigverify_rom_key_header_t *array, size_t entry_size,
    size_t entry_index) {
  return (const sigverify_rom_key_header_t *)((const char *)array +
                                              entry_size * entry_index);
}

rom_error_t sigverify_otp_keys_get(sigverify_otp_keys_get_params_t params,
                                   const sigverify_rom_key_header_t **key) {
  if (params.extra_digest_words > 0 &&
      (params.extra_digest == NULL ||
       params.extra_digest_offset > params.key_size ||
       (params.extra_digest_offset % sizeof(uint32_t)) != 0 ||
       params.extra_digest_words >
           (params.key_size - params.extra_digest_offset) / sizeof(uint32_t))) {
    return kErrorSigverifyBadKey;
  }

  size_t cand_key_index = UINT32_MAX;

  // Randomize the start index to avoid always picking the first key. A
  // potential attacker will have a hardtime predicting the timing in which the
  // key will be selected.
  size_t i = ((uint64_t)rnd_uint32() * (uint64_t)params.key_cnt) >> 32;

  // Use forward and backwards iteration counters to ensure that the loop was
  // executed exactly `params.key_cnt` times. This is to prevent faults causing
  // the loop to skip inner iterations.
  size_t iter_cnt = 0, r_iter_cnt = params.key_cnt - 1;
  for (; launder32(iter_cnt) < params.key_cnt &&
         launder32(r_iter_cnt) < params.key_cnt;
       ++iter_cnt, --r_iter_cnt) {
    const sigverify_rom_key_header_t *k =
        array_get_generic(params.key_array, params.key_size, i);
    if (k->key_id == params.key_id) {
      HARDENED_CHECK_EQ(k->key_id, params.key_id);
      hardened_bool_t digest_ok = kHardenedBoolFalse;
      if (launderw(params.extra_digest_words) > 0) {
        HARDENED_CHECK_GT(params.extra_digest_words, 0);
        const uint32_t *slot_digest =
            (const uint32_t *)((const char *)k + params.extra_digest_offset);
        digest_ok = hardened_memeq(params.extra_digest, slot_digest,
                                   params.extra_digest_words);
        if (launder32(digest_ok) == kHardenedBoolTrue) {
          HARDENED_CHECK_EQ(hardened_memeq(params.extra_digest, slot_digest,
                                           params.extra_digest_words),
                            kHardenedBoolTrue);
        }
      } else {
        HARDENED_CHECK_EQ(params.extra_digest_words, 0);
        digest_ok = kHardenedBoolTrue;
      }
      if (launder32(digest_ok) == kHardenedBoolTrue) {
        if (launder32(params.key_states[i]) ==
            kSigVerifyKeyAuthStateProvisioned) {
          HARDENED_CHECK_EQ(params.key_states[i],
                            kSigVerifyKeyAuthStateProvisioned);
          rom_error_t error = key_is_valid(k->key_type, params.lc_state,
                                           params.expected_alg_id);
          if (launder32(error) == kErrorOk) {
            HARDENED_CHECK_EQ(error, kErrorOk);
            // Store the index of the valid key rather than returning early.
            // This is to make it harder for an attacker to predict the timing
            // of the function. This will also allow us to perform a redundant
            // check to ensure that the key is valid.
            cand_key_index = i;
          }
        }
      }
    }
    i++;
    if (launder32(i) >= params.key_cnt) {
      i -= params.key_cnt;
    }
    HARDENED_CHECK_LT(i, params.key_cnt);
  }
  // Ensure that the loop was executed exactly `params.key_cnt` times.
  HARDENED_CHECK_EQ(iter_cnt, params.key_cnt);
  HARDENED_CHECK_EQ(r_iter_cnt, SIZE_MAX);

  // Verify the key a second time and only return it if it passes all checks.
  // The hardened check macros create barriers in the code, causing the binary
  // to perform the checks as written in the code (i.e. the checks, or their
  // order, cannot be optimized out by the compiler). This is a security measure
  // to ensure that the checks are performed as intended.
  if (launder32(cand_key_index) < params.key_cnt) {
    HARDENED_CHECK_LT(cand_key_index, params.key_cnt);
    const sigverify_rom_key_header_t *cand_key =
        array_get_generic(params.key_array, params.key_size, cand_key_index);
    if (launder32(params.key_states[cand_key_index]) ==
        kSigVerifyKeyAuthStateProvisioned) {
      HARDENED_CHECK_EQ(params.key_states[cand_key_index],
                        kSigVerifyKeyAuthStateProvisioned);
      HARDENED_CHECK_EQ(cand_key->key_id, params.key_id);
      if (launderw(params.extra_digest_words) > 0) {
        HARDENED_CHECK_GT(params.extra_digest_words, 0);
        const uint32_t *cand_digest =
            (const uint32_t *)((const char *)cand_key +
                               params.extra_digest_offset);
        HARDENED_CHECK_EQ(hardened_memeq(params.extra_digest, cand_digest,
                                         params.extra_digest_words),
                          kHardenedBoolTrue);
      } else {
        HARDENED_CHECK_EQ(params.extra_digest_words, 0);
      }
      rom_error_t error = key_is_valid(cand_key->key_type, params.lc_state,
                                       params.expected_alg_id);
      HARDENED_CHECK_EQ(error, kErrorOk);
      *key = cand_key;
      return error;
    }
  }
  return kErrorSigverifyBadKey;
}
