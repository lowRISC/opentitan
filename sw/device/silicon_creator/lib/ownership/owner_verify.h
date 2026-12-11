// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_OWNER_VERIFY_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_OWNER_VERIFY_H_

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"
#include "sw/device/silicon_creator/lib/sigverify/ecdsa_p256_key.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_key.h"

/**
 * Verify data using an owner key or owner application key.
 *
 * @param key_alg The key algorithm (i.e.: ownership_key_alg_t).
 * @param key The public key material.
 * @param ecdsa_sig The ECDSA signature to verify (if relevant to key_alg).
 * @param spx_sig The SPX signature to verify (if relevant to key_alg).
 * @param msg_prefix_1 A portion of the SPX+ message to verify (if relevant).
 * @param msg_prefix_1_len The length of msg_prefix_1.
 * @param msg_prefix_2 A portion of the SPX+ message to verify (if relevant).
 * @param msg_prefix_2_len The length of msg_prefix_2.
 * @param msg The SPX+ message to verify (if relevant).
 * @param msg_len The length of the msg.
 * @param digest The SHA256 digest over the data to verify.
 * @param flash_exec[out] The flash_exec password, if the verify succeeds.
 * @return kErrorOk if the verify succeeds, else an error code.
 */
rom_error_t owner_verify(uint32_t key_alg, const owner_keydata_t *key,
                         const ecdsa_p256_signature_t *ecdsa_sig,
                         const sigverify_spx_signature_t *spx_sig,
                         const void *msg_prefix_1, size_t msg_prefix_1_len,
                         const void *msg_prefix_2, size_t msg_prefix_2_len,
                         const void *msg, size_t msg_len,
                         const hmac_digest_t *digest, uint32_t *flash_exec);

/**
 * Verify data using an owner application key (`owner_application_key_t`).
 *
 * Dispatches strictly from the trusted 32-bit `app_key->key_alg` in the
 * keyring. For `kOwnershipKeyAlgMldsa87Only`, verifies the 48-byte big-endian
 * `OT-APPK-v1` commitment against `app_key->data.commitment`, computes `tr`
 * and `mu`, runs ML-DSA-87 verification with double-verify enabled, and
 * reconstructs the second boot-token share from the hardened commitment and
 * algorithm checks. For `kOwnershipKeyAlgMldsa87Hybrid`, verifies the 48-byte
 * `OT-APPK-v1` commitment binding both `mldsa_pk` and `spx_pk`, computes
 * `SHA-384(M)` in standard big-endian byte order, and runs ML-DSA-87
 * (`double_verify = false`) and SHA-384 prehash SLH-DSA in randomized order.
 * Legacy ECDSA and hybrid ECDSA+SPX algorithms delegate to `owner_verify()`.
 *
 * @param app_key Trusted application key entry from the owner keyring.
 * @param ecdsa_sig ECDSA signature to verify (if relevant to
 * `app_key->key_alg`).
 * @param spx_pk SLH-DSA public key from manifest extension (required for
 * `kOwnershipKeyAlgMldsa87Hybrid`, must be NULL for
 * `kOwnershipKeyAlgMldsa87Only`).
 * @param spx_sig SPHINCS+/SLH-DSA signature to verify (if relevant to
 * `app_key->key_alg`).
 * @param mldsa_pk ML-DSA-87 public key from manifest extension (if ML-DSA).
 * @param mldsa_sig ML-DSA-87 signature from manifest extension (if ML-DSA).
 * @param msg_prefix_1 Optional message prefix 1 for SPX+/SLH-DSA and `mu`.
 * @param msg_prefix_1_len Length of prefix 1 in bytes.
 * @param msg_prefix_2 Optional message prefix 2 for SPX+/SLH-DSA and `mu`.
 * @param msg_prefix_2_len Length of prefix 2 in bytes.
 * @param msg Start of the message.
 * @param msg_len Length of the message.
 * @param digest Precomputed SHA-256 digest of the message (for legacy algs).
 * @param[out] flash_exec Flash execution token on success.
 * @return `kErrorOk` if verification succeeds, else an error code.
 */
OT_WARN_UNUSED_RESULT
rom_error_t owner_verify_app(const owner_application_key_t *app_key,
                             const ecdsa_p256_signature_t *ecdsa_sig,
                             const sigverify_spx_key_t *spx_pk,
                             const sigverify_spx_signature_t *spx_sig,
                             const sigverify_mldsa87_key_t *mldsa_pk,
                             const sigverify_mldsa87_signature_t *mldsa_sig,
                             const void *msg_prefix_1, size_t msg_prefix_1_len,
                             const void *msg_prefix_2, size_t msg_prefix_2_len,
                             const void *msg, size_t msg_len,
                             const hmac_digest_t *digest, uint32_t *flash_exec);

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_OWNER_VERIFY_H_
