// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_CRYPTO_INCLUDE_HMAC_H_
#define OPENTITAN_SW_DEVICE_LIB_CRYPTO_INCLUDE_HMAC_H_

#include "datatypes.h"
#include "sha2.h"

/**
 * @file
 * @brief Message authentication codes for the OpenTitan cryptography library.
 *
 * Supports message authentication based on either HMAC or KMAC.
 */

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

enum {
  /**
   * Size of the HMAC context in words.
   *
   * Holds a security-level word, a primary hmac_ctx_t, and a redundant
   * hmac_ctx_t for medium/high security levels. For the low security
   * configuration only the primary slot is used.
   */
  kOtcryptoHmacCtxStructWords = 1 + 2 * kOtcryptoSha2CtxStructWords,
};

/**
 * Generic hmac context.
 *
 * Representation is internal to the hmac implementation; initialize
 * with #otcrypto_hmac_init.
 */
typedef struct otcrypto_hmac_context {
  /// hmac internal context.
  uint32_t data[kOtcryptoHmacCtxStructWords];
} otcrypto_hmac_context_t;

/**
 * Performs the HMAC function on the input data.
 *
 * This function computes the HMAC function on the `input_message` using the
 * `key` and returns a `tag`. The key should be at least as long as the digest
 * for the chosen hash function. The hash function is determined by the key
 * mode. Only SHA-2 hash functions are supported. Other modes (e.g. SHA-3) are
 * not supported and will result in errors.
 *
 * The caller should allocate the following amount of space for the `tag`
 * buffer, depending on which hash algorithm is used:
 *
 * SHA-256: 32 bytes
 * SHA-384: 48 bytes
 * SHA-512: 64 bytes
 *
 * The caller should also set the `len` field of `tag` to the equivalent number
 * of 32-bit words (e.g. 8 for SHA-256). A smaller `len` of at least 2 words
 * gives a truncated tag.
 *
 * Create `tag` with `OTCRYPTO_MAKE_BUF` from `integrity.h`. If the buffer
 * integrity checks are enabled, a wrong checksum of `tag` causes a trap before
 * the first write to `tag`. An unsupported `len` is reported first.
 *
 * @param key Pointer to the blinded key struct with key shares.
 * @param input_message Input message to be hashed.
 * @param[out] tag Output authentication tag.
 * @return Result of the HMAC operation. Returns `kOtcryptoStatusValueOk` on
 * success, `kOtcryptoStatusValueBadArgs` if arguments, key configuration, or
 * buffer lengths are invalid, or `kOtcryptoStatusValueFatalError` if an
 * internal hardware check fails.
 */
OT_WARN_UNUSED_RESULT
otcrypto_status_t otcrypto_hmac(const otcrypto_blinded_key_t *key,
                                const otcrypto_const_byte_buf_t *input_message,
                                otcrypto_word32_buf_t *tag);

/**
 * Performs the INIT operation for HMAC.
 *
 * Initializes the HMAC context. The key should be at least as long as the
 * digest for the chosen hash function. The hash function is determined by the
 * key mode. Only SHA-2 hash functions are supported. Other modes (e.g. SHA-3)
 * are not supported and will result in errors.
 *
 * Keys shorter than 14 bytes (112 bits) are not FIPS-approved per NIST SP
 * 800-131Ar2 and cause `init`, `update`, and `final` calls on this context to
 * set the CMVP service indicator to `kOtcryptoCmvpNotApprovedService`. To
 * verify that the operation is FIPS-approved, the user should check
 * #otcrypto_cmvp_service_indicator.
 *
 * @param[out] ctx Pointer to the generic HMAC context struct.
 * @param key Pointer to the blinded HMAC key struct.
 * @return Result of the HMAC init operation. Returns `kOtcryptoStatusValueOk`
 * on success, `kOtcryptoStatusValueBadArgs` if key configuration or mode is
 * invalid, or `kOtcryptoStatusValueFatalError` if an internal hardware check
 * fails.
 */
OT_WARN_UNUSED_RESULT
otcrypto_status_t otcrypto_hmac_init(otcrypto_hmac_context_t *ctx,
                                     const otcrypto_blinded_key_t *key);

/**
 * Performs the UPDATE operation for HMAC.
 *
 * The update operation processes the `input_message` using the selected
 * compression function. The intermediate state is stored in the HMAC context
 * `ctx`. Any partial data is stored back in the context and combined with the
 * subsequent bytes.
 *
 * #otcrypto_hmac_init should be called before calling this function.
 *
 * @param ctx Pointer to the generic HMAC context struct.
 * @param input_message Input message to be hashed.
 * @return Result of the HMAC update operation. Returns
 * `kOtcryptoStatusValueOk` on success, `kOtcryptoStatusValueBadArgs` if
 * arguments are invalid, or `kOtcryptoStatusValueFatalError` if an internal
 * hardware check fails.
 */
OT_WARN_UNUSED_RESULT
otcrypto_status_t otcrypto_hmac_update(
    otcrypto_hmac_context_t *const ctx,
    const otcrypto_const_byte_buf_t *input_message);

/**
 * Performs the FINAL operation for HMAC.
 *
 * The final operation processes the remaining partial blocks, computes the
 * final authentication code and copies it to the `tag` parameter.
 *
 * #otcrypto_hmac_update should be called before calling this function.
 *
 * The caller should allocate space for the `tag` buffer, (the length should
 * match the hash function digest size), and set the length of expected output
 * in the `len` field of `tag`. If the user-set length and the output length
 * does not match, `kOtcryptoStatusValueBadArgs` will be returned.
 *
 * @param ctx Pointer to the generic HMAC context struct.
 * @param[out] tag Output authentication tag.
 * @return Result of the HMAC final operation. Returns `kOtcryptoStatusValueOk`
 * on success, `kOtcryptoStatusValueBadArgs` if arguments or buffer lengths are
 * invalid, or `kOtcryptoStatusValueFatalError` if an internal hardware check
 * fails.
 */
OT_WARN_UNUSED_RESULT
otcrypto_status_t otcrypto_hmac_final(otcrypto_hmac_context_t *const ctx,
                                      otcrypto_word32_buf_t *tag);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_LIB_CRYPTO_INCLUDE_HMAC_H_
