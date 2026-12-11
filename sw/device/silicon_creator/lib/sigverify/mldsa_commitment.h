// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_COMMITMENT_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_COMMITMENT_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_key.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

enum {
  /**
   * Size of the domain-separation prefix in bytes (10-byte ASCII label plus
   * two 0x00 pad bytes so the following `LE32(alg_id)` stays 32-bit aligned).
   */
  kSigverifyCommitmentDomainBytes = 12,
};

/**
 * Shared sparse algorithm identifiers hashed into both root (`OT-ROOT-v1`) and
 * owner application (`OT-APPK-v1`) key commitments.
 *
 * Values match `kOwnershipKeyAlgMldsa87Only` and
 * `kOwnershipKeyAlgMldsa87Hybrid` in `datatypes.h`.
 *
 * Encoding generated with:
 * $ ./bazelisk.sh run //util/design:sparse-fsm-encode -- -d 15 -m 2 -n 32 \
 *     -s 2026121602 --language=c
 *
 * Minimum Hamming distance: 16
 * Minimum Hamming weight: 14
 * Maximum Hamming weight: 16
 */
typedef enum sigverify_mldsa87_alg_id {
  /** ML-DSA-87 only (pure mode, no SLH-DSA key). */
  kSigverifyMldsa87AlgOnly = 0x90c76d6c,
  /** Hybrid ML-DSA-87 (pure) + SLH-DSA-SHA2-128s (SHA-384 prehash). */
  kSigverifyMldsa87AlgHybrid = 0x030accaf,
} sigverify_mldsa87_alg_id_t;

/** Domain-separation prefix for OTP root key commitments (`OT-ROOT-v1`). */
extern const uint8_t
    kSigverifyRootCommitmentDomain[kSigverifyCommitmentDomainBytes];

/** Domain-separation prefix for owner APPK commitments (`OT-APPK-v1`). */
extern const uint8_t
    kSigverifyAppkCommitmentDomain[kSigverifyCommitmentDomainBytes];

/**
 * Computes a domain-separated 48-byte big-endian SHA-384 key commitment:
 *
 *   SHA-384(domain[12] || LE32(alg_id) || pk_mldsa [2592 B] || pk_slhdsa)
 *
 * `pk_slhdsa` MUST be NULL for `kSigverifyMldsa87AlgOnly` (0 bytes hashed) and
 * non-NULL for `kSigverifyMldsa87AlgHybrid` (32 bytes hashed).
 *
 * @param domain 12-byte domain prefix (`kSigverifyRootCommitmentDomain` or
 *               `kSigverifyAppkCommitmentDomain`).
 * @param alg_id Sparse 32-bit algorithm identifier
 * (`sigverify_mldsa87_alg_id_t`).
 * @param mldsa_pk ML-DSA-87 public key.
 * @param spx_pk SLH-DSA public key (NULL for ML-DSA-only, non-NULL for Hybrid).
 * @param[out] digest Big-endian 48-byte SHA-384 commitment.
 * @return `kErrorOk` on success, or an error code if arguments are invalid.
 */
OT_WARN_UNUSED_RESULT
rom_error_t sigverify_mldsa87_compute_commitment(
    const uint8_t domain[kSigverifyCommitmentDomainBytes], uint32_t alg_id,
    const sigverify_mldsa87_key_t *mldsa_pk, const sigverify_spx_key_t *spx_pk,
    hmac_sha384_digest_t *digest);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA_COMMITMENT_H_
