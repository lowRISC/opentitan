// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_VERIFY_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_VERIFY_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_mu.h"

#ifdef __cplusplus
extern "C" {
#endif

/**
 * Computes the 48-byte big-endian `SHA-384(pk)` key digest for OTP and
 * ownership key pinning.
 *
 * @param key Pointer to ML-DSA-87 public key.
 * @param[out] digest Output buffer receiving big-endian `SHA-384(pk)`.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t mldsa_compute_key_digest(const sigverify_mldsa87_key_t *key,
                                     hmac_digest_sha384_t *digest);

/**
 * Computes public key hash `tr = SHAKE256(pk, 64)` per FIPS 204.
 *
 * @param key Pointer to ML-DSA-87 public key.
 * @param[out] tr 64-byte (16-word) buffer receiving `tr`.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t mldsa_compute_tr(const sigverify_mldsa87_key_t *key, uint32_t *tr);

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
 * duplicating the signature on the stack.
 *
 * @param key Public key.
 * @param sig Signature.
 * @param mu Precomputed message representative `mu` (16 words).
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t mldsa_verify_start(const sigverify_mldsa87_key_t *key,
                               const sigverify_mldsa87_signature_t *sig,
                               const uint32_t *mu);

/**
 * Finishes ML-DSA-87 signature verification on OTBN.
 *
 * Wipes OTBN DMEM whenever OTBN is not locked before returning, on both
 * success and failure paths.
 *
 * @param sig Signature.
 * @param[in,out] flash_exec Flash execution token (`kSigverifyMldsaSuccess` is
 *                           XORed in on valid signature; `UINT32_MAX`
 * otherwise).
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t mldsa_verify_finish(const sigverify_mldsa87_signature_t *sig,
                                uint32_t *flash_exec);

/**
 * Synchronous ML-DSA-87 signature verification entry point.
 *
 * @param key Public key.
 * @param sig Signature.
 * @param mu Precomputed message representative `mu` (16 words).
 * @param[in,out] flash_exec Flash execution token.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t mldsa_verify(const sigverify_mldsa87_key_t *key,
                         const sigverify_mldsa87_signature_t *sig,
                         const uint32_t *mu, uint32_t *flash_exec);

/**
 * Transforms `kSigverifyMldsaSuccess` (`0x8d6c8c17`) into `kErrorOk` (`0x739`).
 *
 * @param v A 32-bit flash_exec share value.
 * @return `kErrorOk` if `v == kSigverifyMldsaSuccess`.
 */
OT_WARN_UNUSED_RESULT
inline uint32_t sigverify_mldsa_success_to_ok(uint32_t v) {
  return (v << 22 ^ v << 8 ^ v << 1) >> 20;
}

#ifdef __cplusplus
}  // extern "C"
#endif

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_VERIFY_H_
