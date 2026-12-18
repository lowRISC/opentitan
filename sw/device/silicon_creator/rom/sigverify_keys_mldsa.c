// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom/sigverify_keys_mldsa.h"

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/otp.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_commitment.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_mu.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_verify.h"
#include "sw/device/silicon_creator/rom/sigverify_otp_keys.h"

#include "hw/top/otp_ctrl_regs.h"

enum {
  // Four sparse shares whose XOR equals `kSigverifySpxSuccess` (0x8d6c8c17),
  // generated with:
  // $ ./bazelisk.sh run //util/design:sparse-fsm-encode -- -d 14 -m 3 -n 32
  //     -s 2026121603 --language=c
  // with the 4th share equal to `0x8d6c8c17 ^ share0 ^ share1 ^ share2`.
  //
  // Minimum pairwise Hamming distance: 14; Hamming weights: 14..16.
  // Skipping any of the four slot checks (commitment, key type, life cycle, or
  // allow gate) omits or corrupts its share so the boot token fails to unlock.
  kMldsaOnlySecondShareCommit = 0xe3859c1bu,
  kMldsaOnlySecondShareKeyType = 0x3968e865u,
  kMldsaOnlySecondShareLc = 0xca0d7966u,
  kMldsaOnlySecondShareGate = 0x9d8c810fu,
};

static_assert((kMldsaOnlySecondShareCommit ^ kMldsaOnlySecondShareKeyType ^
               kMldsaOnlySecondShareLc ^ kMldsaOnlySecondShareGate) ==
                  kSigverifySpxSuccess,
              "ML-DSA-only second-share decomposition mismatch.");

/**
 * Rebuilds the ML-DSA-only second boot-token share (`kSigverifySpxSuccess`)
 * from four independent hardened slot checks (commitment, key type, life cycle,
 * and OTP allow gate) without storing 0x8d6c8c17 as a code constant.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t rebuild_mldsa_only_second_share(
    const hmac_sha384_digest_t *commitment,
    const sigverify_rom_mldsa_key_t *cand_key, lifecycle_state_t lc_state,
    uint32_t *share_out) {
  *share_out = 0;
  uint32_t share = 0;

  // 1. Key commitment check: fold all 12 words into `commit_diff`.
  uint32_t commit_diff = 0;
  size_t i = 0;
  for (; launder32(i) < kSigverifyMldsa87KeyDigestWords; ++i) {
    commit_diff |= commitment->digest[i] ^ cand_key->entry.key.digest[i];
  }
  HARDENED_CHECK_EQ(i, kSigverifyMldsa87KeyDigestWords);
  commit_diff |= ~commit_diff + 1;
  commit_diff |= ~(commit_diff >> 31) + 1;
  share ^= launder32(kMldsaOnlySecondShareCommit) | commit_diff;

  // 2. Key type check: reload from OTP SRAM copy and bind to an ML-DSA-only
  // sparse constant.
  sigverify_key_type_t key_type =
      ((const sigverify_rom_mldsa_key_t *)launderw((uintptr_t)cand_key))
          ->entry.key_type;
  switch (launder32(key_type)) {
    case kSigverifyKeyTypeTestMldsaOnly:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeTestMldsaOnly);
      share ^= (launder32(key_type) ^ kSigverifyKeyTypeTestMldsaOnly) ^
               launder32(kMldsaOnlySecondShareKeyType);
      break;
    case kSigverifyKeyTypeDevMldsaOnly:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeDevMldsaOnly);
      share ^= (launder32(key_type) ^ kSigverifyKeyTypeDevMldsaOnly) ^
               launder32(kMldsaOnlySecondShareKeyType);
      break;
    case kSigverifyKeyTypeProdMldsaOnly:
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProdMldsaOnly);
      share ^= (launder32(key_type) ^ kSigverifyKeyTypeProdMldsaOnly) ^
               launder32(kMldsaOnlySecondShareKeyType);
      break;
    default:
      return kErrorSigverifyBadMldsaKey;
  }

  // 3. Life cycle check: bind (lc_state, key_type) against the allowed matrix.
  switch (launder32(lc_state)) {
    case kLcStateTest:
      HARDENED_CHECK_EQ(lc_state, kLcStateTest);
      share ^= (launder32(lc_state) ^ kLcStateTest) ^
               launder32(kMldsaOnlySecondShareLc);
      break;
    case kLcStateDev:
      HARDENED_CHECK_EQ(lc_state, kLcStateDev);
      if (launder32(key_type) == kSigverifyKeyTypeDevMldsaOnly) {
        HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeDevMldsaOnly);
        share ^= (launder32(lc_state) ^ kLcStateDev) ^
                 (launder32(key_type) ^ kSigverifyKeyTypeDevMldsaOnly) ^
                 launder32(kMldsaOnlySecondShareLc);
      } else if (launder32(key_type) == kSigverifyKeyTypeProdMldsaOnly) {
        HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProdMldsaOnly);
        share ^= (launder32(lc_state) ^ kLcStateDev) ^
                 (launder32(key_type) ^ kSigverifyKeyTypeProdMldsaOnly) ^
                 launder32(kMldsaOnlySecondShareLc);
      } else {
        return kErrorSigverifyBadMldsaKey;
      }
      break;
    case kLcStateProd:
      HARDENED_CHECK_EQ(lc_state, kLcStateProd);
      if (launder32(key_type) != kSigverifyKeyTypeProdMldsaOnly) {
        return kErrorSigverifyBadMldsaKey;
      }
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProdMldsaOnly);
      share ^= (launder32(lc_state) ^ kLcStateProd) ^
               (launder32(key_type) ^ kSigverifyKeyTypeProdMldsaOnly) ^
               launder32(kMldsaOnlySecondShareLc);
      break;
    case kLcStateProdEnd:
      HARDENED_CHECK_EQ(lc_state, kLcStateProdEnd);
      if (launder32(key_type) != kSigverifyKeyTypeProdMldsaOnly) {
        return kErrorSigverifyBadMldsaKey;
      }
      HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeProdMldsaOnly);
      share ^= (launder32(lc_state) ^ kLcStateProdEnd) ^
               (launder32(key_type) ^ kSigverifyKeyTypeProdMldsaOnly) ^
               launder32(kMldsaOnlySecondShareLc);
      break;
    case kLcStateRma:
      HARDENED_CHECK_EQ(lc_state, kLcStateRma);
      share ^= (launder32(lc_state) ^ kLcStateRma) ^
               launder32(kMldsaOnlySecondShareLc);
      break;
    default:
      HARDENED_TRAP();
      OT_UNREACHABLE();
  }

  // 4. ML-DSA-only allow gate check: `TestMldsaOnly` is allowed in
  // `TEST_UNLOCKED*` even if the OTP gate is unset; all other ML-DSA-only
  // combinations require `CREATOR_SW_CFG_SIGVERIFY_SPX_EN == 0x8d6c8c17`,
  // verified indirectly via `share ^ gate == kMldsaOnlySecondShareGate`.
  if (launder32(lc_state) == kLcStateTest &&
      launder32(key_type) == kSigverifyKeyTypeTestMldsaOnly) {
    HARDENED_CHECK_EQ(lc_state, kLcStateTest);
    HARDENED_CHECK_EQ(key_type, kSigverifyKeyTypeTestMldsaOnly);
    share ^= (launder32(lc_state) ^ kLcStateTest) ^
             (launder32(key_type) ^ kSigverifyKeyTypeTestMldsaOnly) ^
             launder32(kMldsaOnlySecondShareGate);
  } else {
    uint32_t gate =
        otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_SIGVERIFY_SPX_EN_OFFSET);
    uint32_t gate_diff = (launder32(share) ^ launder32(gate)) ^
                         launder32(kMldsaOnlySecondShareGate);
    if (launder32(gate_diff) != 0) {
      return kErrorSigverifyBadMldsaKey;
    }
    HARDENED_CHECK_EQ(gate_diff, 0);
    gate_diff |= ~gate_diff + 1;
    gate_diff |= ~(gate_diff >> 31) + 1;
    share ^= launder32(kMldsaOnlySecondShareGate) | gate_diff;
  }

  if (launder32(sigverify_spx_success_to_ok(share)) != kErrorOk) {
    return kErrorSigverifyBadMldsaKey;
  }
  HARDENED_CHECK_EQ(sigverify_spx_success_to_ok(share), kErrorOk);
  *share_out = share;
  return kErrorOk;
}

rom_error_t sigverify_mldsa_key_get(
    const sigverify_otp_key_ctx_t *sigverify_ctx,
    const sigverify_mldsa87_key_t *manifest_mldsa_key,
    const sigverify_spx_key_t *manifest_spx_key, lifecycle_state_t lc_state,
    uint32_t *tr, const sigverify_rom_mldsa_key_t **key,
    uint32_t *second_share) {
  if (key != NULL) {
    *key = NULL;
  }
  if (second_share != NULL) {
    *second_share = 0;
  }
  if (sigverify_ctx == NULL || manifest_mldsa_key == NULL || tr == NULL ||
      key == NULL || second_share == NULL) {
    return kErrorSigverifyBadMldsaKey;
  }

  uint32_t alg_id = (manifest_spx_key != NULL) ? kSigverifyMldsa87AlgHybrid
                                               : kSigverifyMldsa87AlgOnly;

  hmac_sha384_digest_t commitment;
  hardened_memshred(commitment.digest, kSigverifyMldsa87KeyDigestWords);

  rom_error_t err = sigverify_mldsa87_compute_commitment(
      kSigverifyRootCommitmentDomain, alg_id, manifest_mldsa_key,
      manifest_spx_key, &commitment);
  if (launder32(err) != kErrorOk) {
    err = kErrorSigverifyBadMldsaKey;
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  const sigverify_rom_key_header_t *rom_key = NULL;
  err = sigverify_otp_keys_get(
      (sigverify_otp_keys_get_params_t){
          .key_id = commitment.digest[0],
          .lc_state = lc_state,
          .expected_alg_id = alg_id,
          .key_array =
              (const sigverify_rom_key_header_t *)(sigverify_ctx->keys.keys),
          .key_cnt = kSigVerifyOtpKeysCount,
          .key_size = sizeof(sigverify_rom_mldsa_key_t),
          .key_states = (uint32_t *)&sigverify_ctx->states.keys[0],
          .extra_digest = commitment.digest,
          .extra_digest_offset =
              offsetof(sigverify_rom_mldsa_key_t, entry.key.digest),
          .extra_digest_words = kSigverifyMldsa87KeyDigestWords,
      },
      &rom_key);

  if (launder32(err) != kErrorOk) {
    err = kErrorSigverifyBadMldsaKey;
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);
  HARDENED_CHECK_NE(rom_key, NULL);

  const sigverify_rom_mldsa_key_t *cand_key =
      (const sigverify_rom_mldsa_key_t *)rom_key;
  uintptr_t base_addr = (uintptr_t)&sigverify_ctx->keys.keys[0];
  uintptr_t cand_addr = (uintptr_t)cand_key;
  if (launderw(cand_addr) < base_addr ||
      ((cand_addr - base_addr) % sizeof(sigverify_rom_mldsa_key_t)) != 0) {
    err = kErrorSigverifyBadMldsaKey;
    goto cleanup;
  }
  size_t slot_idx = (cand_addr - base_addr) / sizeof(sigverify_rom_mldsa_key_t);
  if (launderw(slot_idx) >= kSigVerifyOtpKeysCount) {
    err = kErrorSigverifyBadMldsaKey;
    goto cleanup;
  }
  HARDENED_CHECK_LT(slot_idx, kSigVerifyOtpKeysCount);

  // Separate hardened revocation check (not folded into the boot token).
  if (launder32(sigverify_ctx->states.keys[slot_idx]) !=
      kSigVerifyKeyAuthStateProvisioned) {
    err = kErrorSigverifyBadMldsaKey;
    goto cleanup;
  }
  HARDENED_CHECK_EQ(sigverify_ctx->states.keys[slot_idx],
                    kSigVerifyKeyAuthStateProvisioned);

  static_assert(
      sizeof(cand_key->entry.key.digest) == kSigverifyMldsa87KeyDigestBytes,
      "Unexpected ML-DSA key commitment size");
  static_assert(sizeof(commitment.digest) == kSigverifyMldsa87KeyDigestBytes,
                "Unexpected SHA-384 key commitment size");
  if (launder32(hardened_memeq(commitment.digest, cand_key->entry.key.digest,
                               kSigverifyMldsa87KeyDigestWords)) !=
      kHardenedBoolTrue) {
    err = kErrorSigverifyBadMldsaKey;
    goto cleanup;
  }
  HARDENED_CHECK_EQ(
      hardened_memeq(commitment.digest, cand_key->entry.key.digest,
                     kSigverifyMldsa87KeyDigestWords),
      kHardenedBoolTrue);

  uint32_t rebuilt_share = 0;
  if (launder32(alg_id) == kSigverifyMldsa87AlgOnly) {
    HARDENED_CHECK_EQ(alg_id, kSigverifyMldsa87AlgOnly);
    HARDENED_CHECK_EQ(manifest_spx_key, NULL);
    err = rebuild_mldsa_only_second_share(&commitment, cand_key, lc_state,
                                          &rebuilt_share);
    if (launder32(err) != kErrorOk) {
      goto cleanup;
    }
    HARDENED_CHECK_EQ(err, kErrorOk);
  } else {
    HARDENED_CHECK_EQ(alg_id, kSigverifyMldsa87AlgHybrid);
    HARDENED_CHECK_NE(manifest_spx_key, NULL);
    sigverify_key_type_t slot_key_type =
        ((const sigverify_rom_mldsa_key_t *)launderw((uintptr_t)cand_key))
            ->entry.key_type;
    switch (launder32(slot_key_type)) {
      case kSigverifyKeyTypeTestHybrid:
        HARDENED_CHECK_EQ(slot_key_type, kSigverifyKeyTypeTestHybrid);
        break;
      case kSigverifyKeyTypeDevHybrid:
        HARDENED_CHECK_EQ(slot_key_type, kSigverifyKeyTypeDevHybrid);
        break;
      case kSigverifyKeyTypeProdHybrid:
        HARDENED_CHECK_EQ(slot_key_type, kSigverifyKeyTypeProdHybrid);
        break;
      default:
        err = kErrorSigverifyBadMldsaKey;
        goto cleanup;
    }
    rebuilt_share = 0;
  }

  err = mldsa87_compute_tr(manifest_mldsa_key, tr);
  if (launder32(err) != kErrorOk) {
    goto cleanup;
  }
  HARDENED_CHECK_EQ(err, kErrorOk);

  *key = cand_key;
  *second_share = rebuilt_share;
  err = kErrorOk;

cleanup:
  hardened_memshred(commitment.digest, kSigverifyMldsa87KeyDigestWords);
  return err;
}
