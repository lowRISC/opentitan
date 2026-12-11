// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_VERIFY_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_VERIFY_H_

#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"

#ifdef __cplusplus
extern "C" {
#endif

enum {
  /**
   * Non-trivial keyslot 1 constant such that:
   *   `kSigverifyMldsaSuccess ^ kSigverifySpxSuccess == kSigverifyFlashExec`
   *   `kSigverifyMldsaSuccess ^ kSigverifySpxDisabledOtp ==
   * kSigverifyFlashExec`
   */
  kSigverifyMldsaSuccess = 0x2f06b4e0,
};

/**
 * Computes the 48-byte big-endian `SHA-384(pk)` key digest for OTP and
 * ownership key pinning.
 *
 * @param key Pointer to ML-DSA-87 public key.
 * @param[out] digest Output buffer receiving big-endian `SHA-384(pk)`.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sigverify_mldsa87_compute_key_digest(
    const sigverify_mldsa87_key_t *key, hmac_sha384_digest_t *digest);

/**
 * Computes the key ID (first 32-bit word of big-endian `SHA-384(pk)`).
 *
 * @param key Pointer to ML-DSA-87 public key.
 * @param[out] key_id Key ID output buffer.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sigverify_mldsa87_key_id_get(const sigverify_mldsa87_key_t *key,
                                         uint32_t *key_id);

/**
 * Starts ML-DSA-87 signature verification on OTBN (`run_mldsa87`).
 *
 * Validates that the zero-padding byte at offset 4627 is 0x00 without
 * duplicating the signature on the stack. Loads `run_mldsa87` into OTBN;
 * callers are responsible for reloading any other OTBN app (such as `boot.s`)
 * after verification completes.
 *
 * KMAC ownership: OTBN uses the KMAC hardware application interface for SHAKE
 * XOF while `run_mldsa87` executes. Software must not access KMAC between
 * `sigverify_mldsa87_verify_start()` and `sigverify_mldsa87_verify_finish()`.
 *
 * @param key Public key.
 * @param sig Signature.
 * @param mu Precomputed message representative `mu` (16 words).
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sigverify_mldsa87_verify_start(
    const sigverify_mldsa87_key_t *key,
    const sigverify_mldsa87_signature_t *sig, const uint32_t *mu);

/**
 * Finishes ML-DSA-87 signature verification on OTBN.
 *
 * When `double_verify == kHardenedBoolTrue`, poisons DMEM outputs after Pass 1,
 * rewrites `mode` and `sig` without reloading IMEM, executes a second verify
 * pass, and compares both `c_tilde_prime` outputs to mitigate single-branch FI
 * in `mldsa87_verify.s` for standalone (non-hybrid) verification.
 *
 * Wipes OTBN DMEM before returning when OTBN is idle (if OTBN entered
 * `StatusLocked`, hardware already triggers an IMEM/DMEM secure wipe). Does
 * not reload `boot.s`; callers manage OTBN app residency explicitly.
 *
 * @param sig Signature.
 * @param double_verify `kHardenedBoolTrue` to execute redundant Pass 2;
 *                      `kHardenedBoolFalse` for single-pass (hybrid) verify.
 * @param[in,out] flash_exec Flash execution token (`kSigverifyMldsaSuccess` is
 *                           XORed in on valid signature; `UINT32_MAX`
 *                           otherwise).
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sigverify_mldsa87_verify_finish(
    const sigverify_mldsa87_signature_t *sig, hardened_bool_t double_verify,
    uint32_t *flash_exec);

/**
 * Synchronous ML-DSA-87 signature verification entry point.
 *
 * See `sigverify_mldsa87_verify_start()` and
 * `sigverify_mldsa87_verify_finish()` for double-verify semantics, KMAC
 * ownership, and OTBN app residency requirements.
 *
 * @param key Public key.
 * @param sig Signature.
 * @param mu Precomputed message representative `mu` (16 words).
 * @param double_verify `kHardenedBoolTrue` to execute redundant Pass 2;
 *                      `kHardenedBoolFalse` for single-pass (hybrid) verify.
 * @param[in,out] flash_exec Flash execution token.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sigverify_mldsa87_verify(const sigverify_mldsa87_key_t *key,
                                     const sigverify_mldsa87_signature_t *sig,
                                     const uint32_t *mu,
                                     hardened_bool_t double_verify,
                                     uint32_t *flash_exec);

/**
 * Transforms `kSigverifyMldsaSuccess` (`0x2f06b4e0`) into `kErrorOk` (`0x739`).
 *
 * @param v A 32-bit flash_exec share value.
 * @return `kErrorOk` if `v == kSigverifyMldsaSuccess`.
 */
OT_WARN_UNUSED_RESULT
inline uint32_t sigverify_mldsa87_success_to_ok(uint32_t v) {
  return (v << 22 ^ v << 19 ^ v << 3) >> 21;
}

#ifdef __cplusplus
}  // extern "C"
#endif

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_VERIFY_H_
