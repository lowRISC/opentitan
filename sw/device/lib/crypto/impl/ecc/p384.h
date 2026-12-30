// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_ECC_P384_H_
#define OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_ECC_P384_H_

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
   * Length of a P-384 curve point coordinate in bits (modulo p).
   */
  kP384CoordBits = 384,
  /**
   * Length of a P-384 curve point coordinate in bytes.
   */
  kP384CoordBytes = kP384CoordBits / 8,
  /**
   * Length of a P-384 curve point coordinate in words.
   */
  kP384CoordWords = kP384CoordBytes / sizeof(uint32_t),
  /**
   * Length of an ECDH/P-384 shared secret in bytes.
   */
  kP384SharedSecretBytes = 2 * kP384CoordBytes,
  /**
   * Length of an ECDH/P-384 shared secret in words.
   */
  kP384SharedSecretWords = kP384SharedSecretBytes / sizeof(uint32_t),
  /**
   * Length of an element in the P-384 scalar field (modulo the curve order n).
   */
  kP384ScalarBits = 384,
  /**
   * Length of a secret scalar share in bytes.
   */
  kP384ScalarBytes = kP384ScalarBits / 8,
  /**
   * Length of secret scalar share in words.
   */
  kP384ScalarWords = kP384ScalarBytes / sizeof(uint32_t),
  /**
   * Length of a masked secret scalar share.
   *
   * This implementation uses extra redundant bits for side-channel protection.
   */
  kP384MaskedScalarShareBits = kP384ScalarBits + 64,
  /**
   * Length of a masked secret scalar share in bytes.
   */
  kP384MaskedScalarShareBytes = kP384MaskedScalarShareBits / 8,
  /**
   * Length of masked secret scalar share in words.
   */
  kP384MaskedScalarShareWords = kP384MaskedScalarShareBytes / sizeof(uint32_t),
  /**
   * Number of shares for the scalar.
   */
  kP384MaskedScalarNumShares = 2,
  /**
   * Length of the full masked secret scalar share in bits.
   */
  kP384MaskedScalarTotalShareBits =
      kP384MaskedScalarNumShares * kP384MaskedScalarShareBits,
  /**
   * Length of the full masked secret scalar share in bytes.
   */
  kP384MaskedScalarTotalShareBytes =
      kP384MaskedScalarNumShares * kP384MaskedScalarShareBytes,
  /**
   * Length of the full masked secret scalar share in words.
   */
  kP384MaskedScalarTotalShareWords =
      kP384MaskedScalarNumShares * kP384MaskedScalarShareWords,
};

/**
 * A type that holds a masked value from the P-384 scalar field.
 *
 * This struct is used to represent secret keys, which are integers modulo n.
 * The key d is represented in two 448-bit shares, d0 and d1, such that d = (d0
 * + d1) mod n. Mathematically, d0 and d1 could also be reduced modulo n, but
 * the extra bits provide side-channel protection.
 */
typedef struct p384_masked_scalar {
  /**
   * First share of the secret scalar.
   */
  uint32_t share0[kP384MaskedScalarShareWords];
  /**
   * Second share of the secret scalar.
   */
  uint32_t share1[kP384MaskedScalarShareWords];
  /**
   * Checksum over share0.
   */
  uint32_t checksum;
} p384_masked_scalar_t;

/**
 * A type that holds a P-384 curve point.
 */
typedef struct p384_point {
  /**
   * Affine x-coordinate.
   */
  uint32_t x[kP384CoordWords];
  /**
   * Affine y-coordinate.
   */
  uint32_t y[kP384CoordWords];
} p384_point_t;

/**
 * A type that holds an ECDSA/P-384 signature.
 *
 * The signature consists of two integers r and s, computed modulo n.
 */
typedef struct p384_ecdsa_signature_t {
  uint32_t r[kP384ScalarWords];
  uint32_t s[kP384ScalarWords];
} p384_ecdsa_signature_t;

/**
 * A type that holds a blinded ECDH shared secret key.
 *
 * The key is boolean-masked (XOR of the two shares).
 */
typedef struct p384_ecdh_shared_key {
  uint32_t x_share0[kP384CoordWords];
  uint32_t x_share1[kP384CoordWords];
  uint32_t y_share0[kP384CoordWords];
  uint32_t y_share1[kP384CoordWords];
  // Checksum over x_share0 and y_share0.
  uint32_t checksum;
} p384_ecdh_shared_key_t;

/**
 * Compute the checksum of an p384 masked scalar.
 *
 * Call this routine after creating or modifying the p384 scalar structure.
 *
 * @param scalar p384 masked scalar.
 * @returns Checksum value.
 */
uint32_t p384_masked_scalar_checksum(const p384_masked_scalar_t *scalar);

/**
 * Perform an integrity check on the p384 masked scalar.
 *
 * Returns `kHardenedBoolTrue` if the check passed and `kHardenedBoolFalse`
 * otherwise.
 *
 * @param key p384 masked scalar.
 * @returns Whether the integrity check passed.
 */
OT_WARN_UNUSED_RESULT
hardened_bool_t p384_masked_scalar_checksum_check(
    const p384_masked_scalar_t *scalar);

/**
 * Compute the checksum of an p384 ecdh key.
 *
 * Call this routine after creating or modifying the p384 key structure.
 *
 * @param key p384 ecdh shared key.
 * @returns Checksum value.
 */
uint32_t p384_ecdh_shared_key_checksum(const p384_ecdh_shared_key_t *key);

/**
 * Perform an integrity check on the p384 ecdh key.
 *
 * Returns `kHardenedBoolTrue` if the check passed and `kHardenedBoolFalse`
 * otherwise.
 *
 * @param key p384 ecdh shared key.
 * @returns Whether the integrity check passed.
 */
OT_WARN_UNUSED_RESULT
hardened_bool_t p384_ecdh_shared_key_checksum_check(
    const p384_ecdh_shared_key_t *key);

/**
 * Start an async P-384 keypair generation operation on OTBN.
 *
 * Appropriate for both ECDSA and ECDH; the key-generation process is the same.
 *
 * Returns an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p384_keygen_start(void);

/**
 * Finish an async P-384 keypair generation operation on OTBN.
 *
 * Blocks until OTBN is idle.
 *
 * @param[out] private_key Generated private key.
 * @param[out] public_key Generated public key.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p384_keygen_finalize(p384_masked_scalar_t *private_key,
                              p384_point_t *public_key);

/**
 * Start an async P-384 sideloaded keypair generation operation on OTBN.
 *
 * Appropriate for both ECDSA and ECDH; the key-generation process is the same.
 *
 * Expects a sideloaded key from keymgr to be already loaded on OTBN. Returns
 * an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p384_sideload_keygen_start(void);

/**
 * Finish an async P-384 sideloaded keypair generation operation on OTBN.
 *
 * This routine will only read back the public key, instead of both public and
 * private as with `p384_ecdsa_keygen_finalize`. Blocks until OTBN is idle.
 *
 * @param[out] public_key Public key.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p384_sideload_keygen_finalize(p384_point_t *public_key);

/**
 * Start an async ECDSA/P-384 signature generation operation on OTBN.
 *
 * Returns an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param digest Digest of the message to sign.
 * @param private_key Secret key to sign the message with.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p384_ecdsa_sign_start(const uint32_t digest[kP384ScalarWords],
                               p384_masked_scalar_t *private_key);

/**
 * Start an async ECDSA/P-384 signature generation operation on OTBN.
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
 * 448b which includes implicit blinding, and in arithmetic shares.
 *
 * Returns an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param digest Digest of the message to sign.
 * @param private_key Secret key to sign the message with.
 * @param secret_scalar Secret scalar to sign the message with.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p384_ecdsa_sign_config_k_start(const uint32_t digest[kP384ScalarWords],
                                        p384_masked_scalar_t *private_key,
                                        p384_masked_scalar_t *secret_scalar);

/**
 * Start an async ECDSA/P-384 signature generation operation on OTBN.
 *
 * Expects a sideloaded key from keymgr to be already loaded on OTBN. Returns
 * an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param digest Digest of the message to sign.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p384_ecdsa_sideload_sign_start(
    const uint32_t digest[kP384ScalarWords]);

/**
 * Finish an async ECDSA/P-384 signature generation operation on OTBN.
 *
 * See the documentation of `p384_ecdsa_sign` for details.
 *
 * Blocks until OTBN is idle.
 *
 * @param[out] result Buffer in which to store the generated signature.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p384_ecdsa_sign_finalize(p384_ecdsa_signature_t *result);

/**
 * Start an async ECDSA/P-384 signature verification operation on OTBN.
 *
 * See the documentation of `p384_ecdsa_verify` for details.
 *
 * Returns an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param signature Signature to be verified.
 * @param digest Digest of the message to check the signature against.
 * @param public_key Key to check the signature against.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p384_ecdsa_verify_start(const p384_ecdsa_signature_t *signature,
                                 const uint32_t digest[kP384ScalarWords],
                                 const p384_point_t *public_key);

/**
 * Finish an async ECDSA/P-384 signature verification operation on OTBN.
 *
 * See the documentation of `p384_ecdsa_verify` for details.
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
status_t p384_ecdsa_verify_finalize(const p384_ecdsa_signature_t *signature,
                                    hardened_bool_t *result);

/**
 * Start an async ECDH/P-384 shared key generation operation on OTBN.
 *
 * Returns an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param private_key Private key (d).
 * @param public_key Public key (Q).
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p384_ecdh_start(p384_masked_scalar_t *private_key,
                         const p384_point_t *public_key);

/**
 * Finish an async ECDH/P-384 shared key generation operation on OTBN.
 *
 * Blocks until OTBN is idle. May be used after either `p384_ecdh_start` or
 * `p384_sideload_ecdh_start`; the operation is the same.
 *
 * @param[out] shared_key Shared secret key (x- and y-coordinates of d*Q).
 * @param[out] is_sideloaded Whether the operation used a sideloaded key.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p384_ecdh_finalize(p384_ecdh_shared_key_t *shared_key,
                            hardened_bool_t *is_sideloaded);

/**
 * Start an async ECDH/P-384 shared key generation operation on OTBN.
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
status_t p384_sideload_ecdh_start(const p384_point_t *public_key);

/**
 * Conduct a point is on curve check operation on OTBN.
 *
 * Checks if the provided point in the affine form is on the P-384 curve.
 *
 * Returns an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param point The point to check.
 * @param[out] result True if point is valid, false otherwise.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t p384_point_on_curve_check(const p384_point_t *point,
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
status_t p384_base_point_mult(p384_masked_scalar_t *private_key,
                              p384_point_t *public_key);

/**
 * Generate a secret key arithmetic sharing.
 *
 * The input can either be an unshared raw key (two 448-bit shares d0, d1 with
 * the upper 64 bits of d0 being 0 and d1 being 0) or a Boolean-shared key (two
 * 384-bit shares in 448-bit buffers, where the upper 64 bits of each buffer
 * are ignored).
 *
 * @param boolean_private_key The key that is being arithmetically shared.
 * @param arith_private_key The resulting arithmetically shared key.
 * @return Result of the operation (OK or error).
 */
status_t p384_arith_share_private_key(p384_masked_scalar_t *boolean_private_key,
                                      p384_masked_scalar_t *arith_private_key);

/**
 * Returns the runtime OTBN curve descriptor for P-384.
 */
nist_curve_desc_t p384_get_curve_desc(void);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_ECC_P384_H_
