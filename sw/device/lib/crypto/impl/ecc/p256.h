// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_ECC_P256_H_
#define OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_ECC_P256_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/crypto/drivers/otbn.h"
#include "sw/device/lib/crypto/impl/ecc/nist_curve.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

enum {
  /**
   * Length of a P-256 curve point coordinate in bits (modulo p).
   */
  kP256CoordBits = 256,
  /**
   * Length of a P-256 curve point coordinate in bytes.
   */
  kP256CoordBytes = kP256CoordBits / 8,
  /**
   * Length of a P-256 curve point coordinate in words.
   */
  kP256CoordWords = kP256CoordBytes / sizeof(uint32_t),
  /**
   * Length of an ECDH/P-256 shared secret in bytes.
   */
  kP256SharedSecretBytes = 2 * kP256CoordBytes,
  /**
   * Length of an ECDH/P-256 shared secret in words.
   */
  kP256SharedSecretWords = kP256SharedSecretBytes / sizeof(uint32_t),
  /**
   * Length of an element in the P-256 scalar field (modulo the curve order n).
   */
  kP256ScalarBits = 256,
  /**
   * Length of a secret scalar share in bytes.
   */
  kP256ScalarBytes = kP256ScalarBits / 8,
  /**
   * Length of secret scalar share in words.
   */
  kP256ScalarWords = kP256ScalarBytes / sizeof(uint32_t),
  /**
   * Length of a masked secret scalar share.
   *
   * This implementation uses extra redundant bits for side-channel protection.
   */
  kP256MaskedScalarShareBits = kP256ScalarBits + 64,
  /**
   * Length of a masked secret scalar share in bytes.
   */
  kP256MaskedScalarShareBytes = kP256MaskedScalarShareBits / 8,
  /**
   * Length of masked secret scalar share in words.
   */
  kP256MaskedScalarShareWords = kP256MaskedScalarShareBytes / sizeof(uint32_t),
  /**
   * Number of shares for the scalar.
   */
  kP256MaskedScalarNumShares = 2,
  /**
   * Length of the full masked secret scalar share in bits.
   */
  kP256MaskedScalarTotalShareBits =
      kP256MaskedScalarNumShares * kP256MaskedScalarShareBits,
  /**
   * Length of the full masked secret scalar share in bytes.
   */
  kP256MaskedScalarTotalShareBytes =
      kP256MaskedScalarNumShares * kP256MaskedScalarShareBytes,
  /**
   * Length of the full masked secret scalar share in words.
   */
  kP256MaskedScalarTotalShareWords =
      kP256MaskedScalarNumShares * kP256MaskedScalarShareWords,
  /**
   * Maximum length of the attestation seed for the CDI key.
   */
  kDiceAttestationMaxSeedLength = kP256MaskedScalarShareWords,
};

/**
 * A type that holds a masked value from the P-256 scalar field.
 *
 * This struct is used to represent secret keys, which are integers modulo n.
 * The key d is represented in two 320-bit shares, d0 and d1, such that d = (d0
 * + d1) mod n. Mathematically, d0 and d1 could also be reduced modulo n, but
 * the extra bits provide side-channel protection.
 */
typedef struct p256_masked_scalar {
  /**
   * First share of the secret scalar.
   */
  uint32_t share0[kP256MaskedScalarShareWords];
  /**
   * Second share of the secret scalar.
   */
  uint32_t share1[kP256MaskedScalarShareWords];
  /**
   * Checksum over share0.
   */
  uint32_t checksum;
} p256_masked_scalar_t;

/**
 * A type that holds a P-256 curve point.
 */
typedef struct p256_point {
  /**
   * Affine x-coordinate.
   */
  uint32_t x[kP256CoordWords];
  /**
   * Affine y-coordinate.
   */
  uint32_t y[kP256CoordWords];
} p256_point_t;

/**
 * A type that holds an ECDSA/P-256 signature.
 *
 * The signature consists of two integers r and s, computed modulo n.
 */
typedef struct p256_ecdsa_signature_t {
  uint32_t r[kP256ScalarWords];
  uint32_t s[kP256ScalarWords];
} p256_ecdsa_signature_t;

/**
 * A type that holds a blinded ECDH shared secret key.
 *
 * The key is boolean-masked (XOR of the two shares).
 */
typedef struct p256_ecdh_shared_key {
  uint32_t x_share0[kP256CoordWords];
  uint32_t x_share1[kP256CoordWords];
  uint32_t y_share0[kP256CoordWords];
  uint32_t y_share1[kP256CoordWords];
  // Checksum over x_share0 and y_share0.
  uint32_t checksum;
} p256_ecdh_shared_key_t;

/**
 * Compute the checksum of an p256 masked scalar.
 *
 * Call this routine after creating or modifying the p256 scalar structure.
 *
 * @param scalar p256 masked scalar.
 * @returns Checksum value.
 */
uint32_t p256_masked_scalar_checksum(const p256_masked_scalar_t *scalar);

/**
 * Perform an integrity check on the p256 masked scalar.
 *
 * Returns `kHardenedBoolTrue` if the check passed and `kHardenedBoolFalse`
 * otherwise.
 *
 * @param key p256 masked scalar.
 * @returns Whether the integrity check passed.
 */
OT_WARN_UNUSED_RESULT
hardened_bool_t p256_masked_scalar_checksum_check(
    const p256_masked_scalar_t *scalar);

/**
 * Compute the checksum of an p256 ecdh key.
 *
 * Call this routine after creating or modifying the p256 key structure.
 *
 * @param key p256 ecdh shared key.
 * @returns Checksum value.
 */
uint32_t p256_ecdh_shared_key_checksum(const p256_ecdh_shared_key_t *key);

/**
 * Perform an integrity check on the p256 ecdh key.
 *
 * Returns `kHardenedBoolTrue` if the check passed and `kHardenedBoolFalse`
 * otherwise.
 *
 * @param key p256 ecdh shared key.
 * @returns Whether the integrity check passed.
 */
OT_WARN_UNUSED_RESULT
hardened_bool_t p256_ecdh_shared_key_checksum_check(
    const p256_ecdh_shared_key_t *key);

/**
 * Start an async P-256 keypair generation operation on OTBN.
 *
 * Appropriate for both ECDSA and ECDH; the key-generation process is the same.
 *
 * Returns an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_keygen_start(void);

/**
 * Finish an async P-256 keypair generation operation on OTBN.
 *
 * Blocks until OTBN is idle.
 *
 * @param[out] private_key Generated private key.
 * @param[out] public_key Generated public key.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_keygen_finalize(p256_masked_scalar_t *private_key,
                              p256_point_t *public_key);

/**
 * Start an async P-256 sideloaded keypair generation operation on OTBN.
 *
 * Appropriate for both ECDSA and ECDH; the key-generation process is the same.
 *
 * Expects a sideloaded key from keymgr to be already loaded on OTBN. Returns
 * an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_sideload_keygen_start(void);

/**
 * Start an async P-256 sideloaded keypair generation operation with the CDI
 * secret on OTBN.
 *
 * Expects a sideloaded key from keymgr to be already loaded on OTBN. Returns
 * an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param attestation_seed The additional per-chip fixed entropy.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_sideload_attestation_keygen_start(
    const otcrypto_const_word32_buf_t *attestation_seed);

/**
 * Finish an async P-256 sideloaded keypair generation operation on OTBN.
 *
 * This routine will only read back the public key, instead of both public and
 * private as with `p256_ecdsa_keygen_finalize`. Blocks until OTBN is idle.
 *
 * @param[out] public_key Public key.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_sideload_keygen_finalize(p256_point_t *public_key);

/**
 * Start an async ECDSA/P-256 signature generation operation on OTBN.
 *
 * This function allows for configuration of the secret scalar k.
 * KATs for FIPS CMVP compliance require ECDSA implementations to receive
 * non-random selected ephemeral k as input (see p.82 bottom in Implementation
 * Guidance for FIPS 140-3 and the Cryptographic Module Validation Program).
 * https://csrc.nist.gov/csrc/media/Projects/cryptographic-module-validation-program/documents/fips%20140-3/FIPS%20140-3%20IG.pdf
 *
 * Note that the provided secret scalar k is not re-blinded before signature
 * generation. This is inline with the strict recommendation that every secret
 * scalar in ECDSA is strictly only ever used once. The scalar is provided as
 * 320b which includes implicit blinding, and in arithmetic shares.
 *
 * Returns an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param digest Digest of the message to sign.
 * @param private_key Secret key to sign the message with.
 * @param secret_scalar Secret scalar k.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_ecdsa_sign_config_k_start(const uint32_t digest[kP256ScalarWords],
                                        p256_masked_scalar_t *private_key,
                                        p256_masked_scalar_t *secret_scalar);

/**
 * Start an async ECDSA/P-256 signature generation operation on OTBN.
 *
 * Returns an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param digest Digest of the message to sign.
 * @param private_key Secret key to sign the message with.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_ecdsa_sign_start(const uint32_t digest[kP256ScalarWords],
                               p256_masked_scalar_t *private_key);

/**
 * Start an async ECDSA/P-256 signature generation operation on OTBN.
 *
 * Expects a sideloaded key from keymgr to be already loaded on OTBN. Returns
 * an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param digest Digest of the message to sign.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_ecdsa_sideload_sign_start(
    const uint32_t digest[kP256ScalarWords]);

/**
 * Start an async ECDSA/P-256 signature generation operation on OTBN with the
 * CDI key.
 *
 * Expects a sideloaded key from keymgr to be already loaded on OTBN. Returns
 * an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param digest Digest of the message to sign.
 * @param attestation_seed The additional per-chip fixed entropy.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_sideload_attestation_sign_start(
    const uint32_t digest[kP256ScalarWords],
    const otcrypto_const_word32_buf_t *attestation_seed);

/**
 * Finish an async ECDSA/P-256 signature generation operation on OTBN.
 *
 * See the documentation of `p256_ecdsa_sign` for details.
 *
 * Blocks until OTBN is idle.
 *
 * @param[out] result Buffer in which to store the generated signature.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_ecdsa_sign_finalize(p256_ecdsa_signature_t *result);

/**
 * Start an async ECDSA/P-256 signature verification operation on OTBN.
 *
 * See the documentation of `p256_ecdsa_verify` for details.
 *
 * Returns an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param signature Signature to be verified.
 * @param digest Digest of the message to check the signature against.
 * @param public_key Key to check the signature against.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_ecdsa_verify_start(const p256_ecdsa_signature_t *signature,
                                 const uint32_t digest[kP256ScalarWords],
                                 const p256_point_t *public_key);

/**
 * Finish an async ECDSA/P-256 signature verification operation on OTBN.
 *
 * See the documentation of `p256_ecdsa_verify` for details.
 *
 * Blocks until OTBN is idle.
 *
 * If the signature is valid, writes `kHardenedBoolTrue` to `result`;
 * otherwise, writes `kHardenedBoolFalse`.
 *
 * Note: the caller must check the `result` buffer in order to determine if a
 * signature passed verification. If a signature is invalid, but nothing goes
 * wrong during computation (e.g. hardware errors, failed preconditions), the
 * status will be OK but `result` will be `kHardenedBoolFalse`.
 *
 * @param signature Signature to be verified.
 * @param[out] result Output buffer (true if signature is valid, false
 * otherwise)
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_ecdsa_verify_finalize(const p256_ecdsa_signature_t *signature,
                                    hardened_bool_t *result);

/**
 * Start an async ECDH/P-256 shared key generation operation on OTBN.
 *
 * Returns an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param private_key Private key (d).
 * @param public_key Public key (Q).
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_ecdh_start(p256_masked_scalar_t *private_key,
                         const p256_point_t *public_key);

/**
 * Finish an async ECDH/P-256 shared key generation operation on OTBN.
 *
 * Blocks until OTBN is idle. May be used after either `p256_ecdh_start` or
 * `p256_sideload_ecdh_start`; the operation is the same.
 *
 * @param[out] shared_key Shared secret key (x- and y-coordinates of d*Q).
 * @param[out] is_sideloaded Whether the operation used a sideloaded key.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_ecdh_finalize(p256_ecdh_shared_key_t *shared_key,
                            hardened_bool_t *is_sideloaded);

/**
 * Start an async ECDH/P-256 shared key generation operation on OTBN.
 *
 * Uses a private key generated from a key manager seed. The key manager should
 * already have sideloaded the key into OTBN before this operation is called.
 *
 * Returns an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param public_key Public key (Q).
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_sideload_ecdh_start(const p256_point_t *public_key);

/**
 * Conducts a point is on curve check operation on OTBN.
 *
 * Checks if the provided point in the affine form is on the P-256 curve.
 *
 * Returns an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param point The point to check.
 * @param[out] result True if point is valid, false otherwise.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_point_on_curve_check(const p256_point_t *point,
                                   hardened_bool_t *result);

/**
 * Calculate a base point multiplication.
 *
 * This function can be used to compute the public-key coordinate from a
 * private key scalar.
 *
 * @param private_key The private key that is multiplied with the base point.
 * @param[out] public_key The resulting public key of the multiplication.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_base_point_mult(p256_masked_scalar_t *private_key,
                              p256_point_t *public_key);

/**
 * Generate a secret key arithmetic sharing.
 *
 * The input can either be an unshared raw key (two 320-bit shares d0, d1 with
 * the upper 64 bits of d0 being 0 and d1 being 0) or a Boolean-shared key (two
 * 320 bit shares).
 *
 * @param boolean_private_key The key that is being arithmetically shared.
 * @param arithmetic_private_key The resulting arithmetically shared key.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p256_arith_share_private_key(p256_masked_scalar_t *boolean_private_key,
                                      p256_masked_scalar_t *arith_private_key);

/**
 * Returns the runtime OTBN curve descriptor for P-256.
 */
nist_curve_desc_t p256_get_curve_desc(void);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_ECC_P256_H_
