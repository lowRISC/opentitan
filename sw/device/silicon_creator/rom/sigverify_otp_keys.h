// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_SIGVERIFY_OTP_KEYS_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_SIGVERIFY_OTP_KEYS_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/sigverify/ecdsa_p256_key.h"
#include "sw/device/silicon_creator/rom/sigverify_key_types.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

enum {
  /** Maximum number of unified 52-byte root key commitment slots in OTP. */
  kSigVerifyOtpKeysRootCount = 4,
  /**
   * Number of 32-bit reserved words in `ROT_CREATOR_AUTH_CODESIGN` (224 B)
   * preserving the 464-byte hardware partition size.
   */
  kSigVerifyOtpKeysReservedWords = 56,
  /**
   * Number of 32-bit reserved words in `ROT_CREATOR_AUTH_STATE` (16 B)
   * preserving the 32-byte hardware partition size.
   */
  kSigVerifyOtpKeyStatesReservedWords = 4,
  /** Length in bytes of the canonical domain prefix `"OT-ROOT-v1\0\0"`. */
  kSigVerifyOtpRootPrefixLen = 12,
  /** Length in bytes of `pq_anchor_48` in the 128-byte `H_root` preimage. */
  kSigVerifyOtpRootPqAnchorBytes = 48,
};

/**
 * Single unified 52-byte OTP Root Key commitment slot.
 *
 * Commits an atomic (algorithm, ECDSA P-256 root PK, optional PQ root anchor)
 * tuple via SHA-384 while preserving the 32-bit sparse `key_type` (HD >= 15)
 * for life cycle policy enforcement.
 */
typedef struct sigverify_otp_root_key_slot {
  /**
   * Hardened life cycle key type (`sigverify_key_type_t`).
   */
  sigverify_key_type_t key_type;
  /**
   * 48-byte SHA-384 commitment `H_root` in natural FIPS 180-4 byte order
   * matching `hmac_sha384()`.
   */
  hmac_sha384_digest_t key_commit;
} sigverify_otp_root_key_slot_t;

OT_ASSERT_MEMBER_OFFSET(sigverify_otp_root_key_slot_t, key_type, 0);
OT_ASSERT_MEMBER_OFFSET(sigverify_otp_root_key_slot_t, key_commit, 4);
OT_ASSERT_SIZE(sigverify_otp_root_key_slot_t, 52);

/**
 * SRAM representation of the OTP `ROT_CREATOR_AUTH_CODESIGN` partition (464 B).
 *
 * The data is loaded into SRAM via `sigverify_otp_keys_init()` and its
 * integrity is verified by `sigverify_otp_keys_check()` before use.
 *
 * Static assertions verify that this struct matches the exact hardware
 * partition size (excluding the 8-byte OTP hardware digest).
 */
typedef struct sigverify_otp_keys {
  /**
   * Unified 52-byte root key commitment slots (4 * 52 B = 208 B).
   */
  sigverify_otp_root_key_slot_t slots[kSigVerifyOtpKeysRootCount];
  /**
   * Zero-filled reclaimed reserved space (224 B).
   */
  uint32_t reserved[kSigVerifyOtpKeysReservedWords];
  /**
   * SHA-256 integrity digest over the preceding 432 bytes.
   */
  hmac_digest_t integrity_measurement;
} sigverify_otp_keys_t;

OT_ASSERT_MEMBER_OFFSET(sigverify_otp_keys_t, slots, 0);
OT_ASSERT_MEMBER_OFFSET(sigverify_otp_keys_t, reserved, 208);
OT_ASSERT_MEMBER_OFFSET(sigverify_otp_keys_t, integrity_measurement, 432);
OT_ASSERT_SIZE(sigverify_otp_keys_t, 464);

/**
 * SRAM representation of the OTP `ROT_CREATOR_AUTH_STATE` partition (32 B).
 *
 * Static assertions verify that this struct matches the exact hardware
 * partition size (excluding the 8-byte OTP hardware digest).
 */
typedef struct sigverify_otp_key_states {
  /**
   * Provisioning state of each unified root key slot (4 * 4 B = 16 B).
   */
  uint32_t root[kSigVerifyOtpKeysRootCount];
  /**
   * Zero-filled reclaimed reserved space (16 B).
   */
  uint32_t reserved[kSigVerifyOtpKeyStatesReservedWords];
} sigverify_otp_key_states_t;

OT_ASSERT_MEMBER_OFFSET(sigverify_otp_key_states_t, root, 0);
OT_ASSERT_MEMBER_OFFSET(sigverify_otp_key_states_t, reserved, 16);
OT_ASSERT_SIZE(sigverify_otp_key_states_t, 32);

/**
 * Context for OTP root key commitments loaded into SRAM.
 */
typedef struct sigverify_otp_key_ctx {
  /**
   * Unified root key commitment slots and integrity measurement.
   */
  sigverify_otp_keys_t keys;
  /**
   * Unified root key provisioning states.
   */
  sigverify_otp_key_states_t states;
} sigverify_otp_key_ctx_t;

/**
 * Initializes the OTP keys context by reading `ROT_CREATOR_AUTH_CODESIGN` and
 * `ROT_CREATOR_AUTH_STATE` into SRAM and checking the block SHA-256 digest.
 *
 * @param ctx Context for OTP keys loaded into SRAM.
 * @return The result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sigverify_otp_keys_init(sigverify_otp_key_ctx_t *ctx);

/**
 * Verifies the SHA-256 block integrity measurement of the OTP keys in SRAM.
 *
 * @param ctx Context for OTP keys loaded into SRAM.
 * @return `kErrorOk` on match, `kErrorSigverifyBadAuthPartition` otherwise.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sigverify_otp_keys_check(sigverify_otp_key_ctx_t *ctx);

/**
 * Computes the canonical 48-byte SHA-384 root key commitment `H_root`:
 *   `SHA-384("OT-ROOT-v1\0\0" [12 B] || alg_id [4 B LE] ||
 *            ecdsa_key [64 B LE] || pq_anchor [48 B])`
 *
 * If `pq_anchor` is `NULL`, 48 zero bytes are hashed (`ECDSA_ONLY`).
 *
 * @param alg_id Root key algorithm identifier (`ownership_key_alg_t`).
 * @param ecdsa_key Tier-0 ECDSA P-256 public key in SRAM (little-endian).
 * @param pq_anchor Optional 48-byte PQC anchor, or `NULL` for ECDSA-only.
 * @param[out] commit Computed 48-byte SHA-384 digest.
 */
void sigverify_otp_root_key_commit_compute(
    uint32_t alg_id, const ecdsa_p256_public_key_t *ecdsa_key,
    const uint8_t pq_anchor[kSigVerifyOtpRootPqAnchorBytes],
    hmac_sha384_digest_t *commit);

/**
 * Authenticates a candidate Tier-0 root key `(alg_id, ecdsa_key, pq_anchor)`
 * against the unified 52-byte OTP commitment slots in `ctx`.
 *
 * Uses randomized slot traversal, dual forward/backward loop counters,
 * constant-time `hardened_memeq()` comparison, and a redundant second
 * verification pass. Checks slot provisioning state and commitment match
 * before inspecting `key_type` so blank/revoked slots never trap.
 *
 * @param ctx Initialized and integrity-checked OTP keys context.
 * @param lc_state Hardware life cycle state of the device.
 * @param alg_id Root key algorithm identifier (`ownership_key_alg_t`).
 * @param ecdsa_key Candidate Tier-0 ECDSA P-256 public key in SRAM.
 * @param pq_anchor Optional 48-byte PQC anchor, or `NULL` for ECDSA-only.
 * @param[out] out_slot_index Optional matched slot index (`0..3`).
 * @param[out] out_key_type Optional matched hardened `sigverify_key_type_t`.
 * @return `kErrorOk` if authenticated and valid in `lc_state`,
 *         `kErrorSigverifyBadEcdsaKey` otherwise.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sigverify_otp_root_key_verify(
    const sigverify_otp_key_ctx_t *ctx, lifecycle_state_t lc_state,
    uint32_t alg_id, const ecdsa_p256_public_key_t *ecdsa_key,
    const uint8_t pq_anchor[kSigVerifyOtpRootPqAnchorBytes],
    size_t *out_slot_index, sigverify_key_type_t *out_key_type);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_SIGVERIFY_OTP_KEYS_H_
