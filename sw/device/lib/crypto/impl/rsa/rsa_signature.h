// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_RSA_RSA_SIGNATURE_H_
#define OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_RSA_RSA_SIGNATURE_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/crypto/impl/rsa/rsa_datatypes.h"
#include "sw/device/lib/crypto/impl/status.h"
#include "sw/device/lib/crypto/include/datatypes.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

/**
 * RSA signature padding scheme.
 *
 * Schemes are defined in IETF RFC 8017:
 *   https://www.rfc-editor.org/rfc/rfc8017
 *
 * In PSS padding mode, the mask generation function (MGF) is MGF1 with the
 * same SHA-1 or SHA-2 hash function used for the message (SHA-3 and XOFs are
 * not supported in PSS mode).
 *
 * Values in this enum should match the top-level `otcrypto_rsa_padding` enum
 * from `sw/device/lib/crypto/include/rsa.h`.
 */
typedef enum rsa_signature_padding {
  // EMSA-PKCS1-v1_5 padding (RFC 8017, section 9.2).
  kRsaSignaturePaddingPkcs1v15 = 0x94e,
  // EMCS-PSS padding (RFC 8017, section 9.1).
  kRsaSignaturePaddingPss = 0x6b1,
  // Unpadded (raw) RSA modular exponentiation.
  kRsaSignaturePaddingNull = 0x137,
} rsa_signature_padding_t;

/**
 * Ensures an RSA key mode matches the requested signature padding mode.
 *
 * @param key_mode RSA key mode.
 * @param padding_mode RSA signature padding scheme.
 * @return Result of the operation (`OTCRYPTO_OK` or `OTCRYPTO_BAD_ARGS`).
 */
OT_WARN_UNUSED_RESULT
status_t rsa_signature_key_mode_padding_check(
    otcrypto_key_mode_t key_mode, const rsa_signature_padding_t padding_mode);

/**
 * Starts generating an RSA signature; returns immediately.
 *
 * Although RSA signing raises the encoded message to the secret exponent
 * `d = d0 ^ d1`, OTBN's constant-time `modexp` uses the Ebeid-Lambert
 * inverse-free base-blinding technique:
 *   M^d = ((M * R^e)^(d - 1)) * (M * R^(e - 1)) mod n
 * which avoids inverting the random blinding factor `R` by relying on
 * `R^(e*d - 1) = 1 mod n`. Consequently, the public exponent `e` associated
 * with `(d0, d1)` must be provided.
 *
 * Returns an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param size RSA size parameter (e.g. 2048, 3072, 4096).
 * @param d0 RSA private exponent share 0.
 * @param d1 RSA private exponent share 1.
 * @param e RSA public exponent associated with `d` (0 for default F4=65537,
 *          or odd >= 3; note that FIPS 186-5 requires e > 2^16).
 * @param n RSA public modulus.
 * @param checksum Checksum over `d0`.
 * @param message_digest Message digest to sign.
 * @param padding_mode Signature padding mode.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t rsa_signature_generate_start(
    rsa_size_t size, otcrypto_key_mode_t key_mode, const uint32_t *d0,
    const uint32_t *d1, uint32_t e, const uint32_t *n, uint32_t checksum,
    const otcrypto_hash_digest_t message_digest,
    const rsa_signature_padding_t padding_mode);

/**
 * Waits for an RSA signature generation to complete.
 *
 * Should be invoked only after `rsa_signature_generate_start`. Blocks until
 * OTBN is done processing.
 *
 * @param size RSA size parameter (e.g. 2048, 3072, 4096).
 * @param[out] signature Generated signature.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t rsa_signature_generate_finalize(rsa_size_t size, uint32_t *signature);

/**
 * Starts verifying an RSA signature; returns immediately.
 *
 * Returns an `OTCRYPTO_ASYNC_INCOMPLETE` error if OTBN is busy.
 *
 * @param size RSA size parameter (e.g. 2048, 3072, 4096).
 * @param e RSA public exponent (0 for default F4=65537, or odd >= 3; note that
 *          FIPS 186-5 requires e > 2^16).
 * @param n RSA public modulus.
 * @param signature Signature to verify.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t rsa_signature_verify_start(rsa_size_t size,
                                    otcrypto_key_mode_t key_mode, uint32_t e,
                                    const uint32_t *n,
                                    const uint32_t *signature);

/**
 * Waits for any RSA signature verification to complete.
 *
 * Should be invoked only after a `rsa_signature_verify_start` call, but
 * can be invoked for any size. Blocks until OTBN is done processing, and then
 * infers the size from the OTBN application mode.
 *
 * The caller must check the `result` parameter to see if the signature passed
 * or failed verification; the return value of this function will always return
 * OK unless there are operational errors while running the verification and
 * reading back the result.
 *
 * @param message_digest Message digest to verify the signature against.
 * @param padding_mode Signature padding mode.
 * @param[out] num_words_out Optional inferred modulus length in 32-bit words.
 * @param[out] verification_result Whether verification succeeded or failed.
 * @return Result of the operation (OK or error).
 */
OT_WARN_UNUSED_RESULT
status_t rsa_signature_verify_finalize(
    const otcrypto_hash_digest_t message_digest,
    const rsa_signature_padding_t padding_mode, size_t *num_words_out,
    hardened_bool_t *verification_result);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_RSA_RSA_SIGNATURE_H_
