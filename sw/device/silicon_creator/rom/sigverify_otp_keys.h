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
#include "sw/device/silicon_creator/rom/sigverify_key_types.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

enum {
  /** Maximum number of unified ML-DSA-87 / Hybrid root key slots in OTP. */
  kSigVerifyOtpKeysCount = 8,
  /**
   * Value in `CREATOR_SW_CFG_SIGVERIFY_SPX_EN` that allows ML-DSA-only root
   * key slots. Any other value (including blank / 0) permits Hybrid slots only,
   * except `kSigverifyKeyTypeTestMldsaOnly` in `TEST_UNLOCKED*` states.
   */
  kSigverifyMldsaOnlyAllowGate = 0x8d6c8c17,
};

/**
 * SRAM representation of the OTP `ROT_CREATOR_AUTH_CODESIGN` partition.
 *
 * The data is loaded into SRAM via `sigverify_otp_keys_init()` and its
 * integrity is verified by `sigverify_otp_keys_check()` before use.
 *
 * Static assertions are used inside the implementation to ensure that the size
 * of the data structure matches the size of the OTP partition.
 */
typedef struct sigverify_otp_keys {
  /**
   * Unified ML-DSA-87 / Hybrid root key slots (4 B key_type + 48 B commitment).
   */
  sigverify_rom_mldsa_key_t keys[kSigVerifyOtpKeysCount];
  /**
   * Big-endian SHA-384 digest of all 8 root key slots (416 B).
   */
  hmac_sha384_digest_t integrity_measurement;
} sigverify_otp_keys_t;

/**
 * SRAM representation of the OTP `ROT_CREATOR_AUTH_STATE` partition.
 *
 * The data is loaded into SRAM via `sigverify_otp_keys_init()` and its
 * integrity is verified by `sigverify_otp_keys_check()` before use.
 *
 * Static assertions are used inside the implementation to ensure that the size
 * of the data structure matches the size of the OTP partition.
 */
typedef struct sigverify_otp_key_states {
  /**
   * Revocation state of each root key slot (`ROT_CREATOR_AUTH_STATE_KEY0..7`).
   */
  uint32_t keys[kSigVerifyOtpKeysCount];
} sigverify_otp_key_states_t;

/**
 * Context for OTP keys loaded into SRAM.
 */
typedef struct sigverify_otp_key_ctx {
  /**
   * Unified ML-DSA-87 / Hybrid root key slots and integrity digest.
   */
  sigverify_otp_keys_t keys;
  /**
   * Key states.
   */
  sigverify_otp_key_states_t states;
} sigverify_otp_key_ctx_t;

/**
 * Input parameters for `sigverify_otp_keys_get()`.
 */
typedef struct sigverify_otp_keys_get_params {
  /**
   * A key ID (first 32-bit word of the commitment).
   */
  uint32_t key_id;
  /**
   * Life cycle state of the device.
   */
  lifecycle_state_t lc_state;
  /**
   * Expected algorithm mode (`kSigverifyMldsa87AlgOnly` or
   * `kSigverifyMldsa87AlgHybrid`) that was hashed into the commitment.
   */
  uint32_t expected_alg_id;
  /**
   * Array in which the requested key is searched for.
   */
  const sigverify_rom_key_header_t *key_array;

  /**
   * Number of keys in `key_array`.
   */
  size_t key_cnt;
  /**
   * Size of each entry in `key_array`.
   */
  size_t key_size;

  uint32_t *key_states;
  /**
   * Optional extended digest to disambiguate colliding `key_id` entries (e.g.,
   * 48 B ML-DSA SHA-384 key digest). Ignored when `extra_digest_words == 0`.
   */
  const uint32_t *extra_digest;
  /**
   * Byte offset of the extended digest within each entry of `key_array`.
   */
  size_t extra_digest_offset;
  /**
   * Number of 32-bit words in `extra_digest` (0 to skip extended matching).
   */
  size_t extra_digest_words;
} sigverify_otp_keys_get_params_t;

/**
 * Initializes the OTP keys context.
 *
 * @param ctx Context for OTP keys loaded into SRAM.
 * @return The result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sigverify_otp_keys_init(sigverify_otp_key_ctx_t *ctx);

/**
 * Verifies the integrity of the OTP keys.
 *
 * @param ctx Context for OTP keys loaded into SRAM.
 * @return The result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sigverify_otp_keys_check(sigverify_otp_key_ctx_t *ctx);

/**
 * Gets a key from the OTP keys array.
 *
 * @param params Input parameters.
 * @param[out] key A pointer to the requested key.
 * @return The result of the operation.
 */
rom_error_t sigverify_otp_keys_get(sigverify_otp_keys_get_params_t params,
                                   const sigverify_rom_key_header_t **key);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_SIGVERIFY_OTP_KEYS_H_
