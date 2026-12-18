// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_MU_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_MU_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

/**
 * Computes public key hash `tr = SHAKE256(pk, 64)` per FIPS 204 §5.3 / §6.3.
 *
 * Calls `kmac_shake256_configure()`, which overwrites `KMAC_CFG_SHADOWED` and
 * `KMAC_ENTROPY_CFG_SHADOWED`, clobbering any prior KMAC configuration (such as
 * `kmac_keymgr_configure()` or `ownership_seal`). Callers must ensure no KMAC
 * hardware app interface is active.
 *
 * @param key Pointer to ML-DSA-87 public key.
 * @param[out] tr 64-byte (16-word) buffer receiving `tr`.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t mldsa87_compute_tr(const sigverify_mldsa87_key_t *key,
                               uint32_t *tr);

/**
 * Starts streaming FIPS 204 §5.3 / §6.3 Pure mode message representative `mu`:
 *   mu = SHAKE256(tr || 0x00 || len(ctx) || ctx || ..., 64)
 *
 * Uses the context string defined by `kSigverifyMldsa87ImageContext` and
 * `kSigverifyMldsa87ImageContextSize`. Calls `kmac_shake256_configure()`, which
 * overwrites `KMAC_CFG_SHADOWED` and `KMAC_ENTROPY_CFG_SHADOWED`, clobbering
 * any prior KMAC configuration. Callers must ensure no KMAC hardware app
 * interface is active and invoke `mldsa87_mu_update` zero or more times
 * followed by `mldsa87_mu_final`.
 *
 * @param tr Precomputed 64-byte public key hash `tr` (16 words).
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t mldsa87_mu_init(const uint32_t *tr);

/**
 * Absorbs message bytes into an active `mldsa87_mu_init` session.
 *
 * Calls `kmac_shake256_abort()` before returning an error when `data == NULL`
 * and `len > 0`.
 *
 * @param data Input buffer (must be non-NULL when `len > 0`).
 * @param len Number of bytes to absorb.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t mldsa87_mu_update(const void *data, size_t len);

/**
 * Finalizes the streaming `mu` calculation and reads 64 bytes (16 words).
 *
 * Calls `kmac_shake256_abort()` before returning an error when `mu == NULL`.
 *
 * @param[out] mu 64-byte (16-word) buffer receiving `mu`.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t mldsa87_mu_final(uint32_t *mu);

/**
 * Computes FIPS 204 §5.3 / §6.3 Pure mode message representative:
 *   mu = SHAKE256(tr || 0x00 || len(ctx) || ctx || msg_prefix_1 ||
 *                 msg_prefix_2 || msg, 64)
 *
 * Delegates to `mldsa87_mu_init()`, which reads `kSigverifyMldsa87ImageContext`
 * and `kSigverifyMldsa87ImageContextSize` and overwrites `KMAC_CFG_SHADOWED`
 * and `KMAC_ENTROPY_CFG_SHADOWED`. Callers must ensure no KMAC hardware app
 * interface is active.
 *
 * @param tr Precomputed 64-byte public key hash `tr` (16 words).
 * @param msg_prefix_1 Optional prefix 1 (may be NULL if `msg_prefix_1_len ==
 * 0`).
 * @param msg_prefix_1_len Length of prefix 1 in bytes.
 * @param msg_prefix_2 Optional prefix 2 (may be NULL if `msg_prefix_2_len ==
 * 0`).
 * @param msg_prefix_2_len Length of prefix 2 in bytes.
 * @param msg Optional message buffer (may be NULL if `msg_len == 0`).
 * @param msg_len Length of message in bytes.
 * @param[out] mu 64-byte (16-word) buffer receiving message representative
 * `mu`.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t mldsa87_compute_mu(const uint32_t *tr, const void *msg_prefix_1,
                               size_t msg_prefix_1_len,
                               const void *msg_prefix_2,
                               size_t msg_prefix_2_len, const void *msg,
                               size_t msg_len, uint32_t *mu);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_MU_H_
