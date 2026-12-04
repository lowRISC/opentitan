// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_DICE_MLDSA87_X509_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_DICE_MLDSA87_X509_H_

#include <stdalign.h>
#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/cert/cert.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

enum {
  /** Off-stack TBS scratch buffer capacity (`> 3,103 B` CDI_1 TBS). */
  kDiceMldsa87TbsBufBytes = 3584,
};

/**
 * Non-overlapping off-stack `.bss` workspace shared across ML-DSA-87 DICE
 * certificate construction.
 *
 * The caller separately supplies a word-aligned `cert_buf[8192]` (reusing
 * `imm_cdi0_handoff.cert`), giving zero overlap between:
 *  - `cert_buf`: stages `Parent.pk` before TBS, `sig_2` during DFA comparison,
 *    and receives the final raw DER certificate from `*_build_cert()`.
 *  - `tbs_buf`: holds the TBS certificate bytes across `mu` hashing and
 *    `*_build_cert()`.
 *  - `pk_or_sig`: holds `Child.pk` until TBS finishes, then receives `sig_1`
 *    from `MLDSA87_MODE_SIGN_RND`.
 */
typedef struct dice_mldsa87_workspace {
  alignas(4) uint8_t tbs_buf[kDiceMldsa87TbsBufBytes];
  union {
    sigverify_mldsa87_key_t subject_pubkey;
    sigverify_mldsa87_signature_t sig_1;
  } pk_or_sig;
} dice_mldsa87_workspace_t;

static_assert(sizeof(dice_mldsa87_workspace_t) % sizeof(uint32_t) == 0,
              "dice_mldsa87_workspace_t must be word-sized for shredding");

/**
 * Computes the 20-byte big-endian ML-DSA-87 DICE Key ID
 * `SHA-384(pk_raw)[0..20)`.
 */
void dice_mldsa87_compute_key_id(const sigverify_mldsa87_key_t *pk,
                                 cert_key_id_t *key_id);

/**
 * Builds and signs an RFC 9881 pure ML-DSA-87 X.509 `CDI_0` certificate.
 *
 * Expects `workspace->pk_or_sig.subject_pubkey` to hold `CDI_0.pk` on entry
 * (overwritten in place with the signature during signing). `cert_buf` must
 * not overlap `workspace` and must be at least 8,192 bytes and word-aligned.
 *
 * @param rom_ext_measurement SHA-256 ROM_EXT boot measurement (little-endian).
 * @param rom_ext_security_version ROM_EXT security version.
 * @param cdi0_key_id 20-byte big-endian `SHA-384(CDI_0.pk)[0..20)`.
 * @param parent_slot Hardware DPE slot holding `UDS` (Slot 1).
 * @param[in,out] workspace Off-stack `.bss` workspace holding `CDI_0.pk`.
 * @param[out] cert_buf Output buffer receiving the raw DER `CDI_0` certificate.
 * @param[in,out] cert_size Buffer capacity on entry; exact DER length on exit.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t dice_mldsa87_cdi_0_cert_build(
    const hmac_digest_t *rom_ext_measurement, uint32_t rom_ext_security_version,
    const cert_key_id_t *cdi0_key_id, uint32_t parent_slot,
    dice_mldsa87_workspace_t *workspace, uint8_t *cert_buf, size_t *cert_size);

/**
 * Builds and signs an RFC 9881 pure ML-DSA-87 X.509 `CDI_1` certificate.
 *
 * Expects `workspace->pk_or_sig.subject_pubkey` to hold `CDI_1.pk` on entry
 * (overwritten in place with the signature during signing). `cert_buf` must
 * not overlap `workspace` and must be at least 8,192 bytes and word-aligned.
 *
 * @param owner_measurement SHA-256 BL0 boot measurement (little-endian).
 * @param owner_manifest_measurement SHA-256 owner config measurement (LE).
 * @param owner_history_hash Owner history digest (big-endian).
 * @param owner_security_version Owner BL0 security version.
 * @param key_domain Owner application key domain (non-Prod sets debug flag).
 * @param cdi1_key_id 20-byte big-endian `SHA-384(CDI_1.pk)[0..20)`.
 * @param parent_slot Hardware DPE slot holding `CDI_0`.
 * @param[in,out] workspace Off-stack `.bss` workspace holding `CDI_1.pk`.
 * @param[out] cert_buf Output buffer receiving the raw DER `CDI_1` certificate.
 * @param[in,out] cert_size Buffer capacity on entry; exact DER length on exit.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t dice_mldsa87_cdi_1_cert_build(
    const hmac_digest_t *owner_measurement,
    const hmac_digest_t *owner_manifest_measurement,
    const hmac_digest_t *owner_history_hash, uint32_t owner_security_version,
    owner_app_domain_t key_domain, const cert_key_id_t *cdi1_key_id,
    uint32_t parent_slot, dice_mldsa87_workspace_t *workspace,
    uint8_t *cert_buf, size_t *cert_size);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_DICE_MLDSA87_X509_H_
