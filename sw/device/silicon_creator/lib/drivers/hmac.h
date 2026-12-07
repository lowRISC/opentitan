// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_HMAC_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_HMAC_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/error.h"

#ifdef __cplusplus
extern "C" {
#endif

enum {
  /**
   * Size of a SHA-256 digest in bytes.
   */
  kHmacDigestNumBytes = 32,
  /**
   * Size of a SHA-256 digest in 32-bit words.
   */
  kHmacDigestNumWords = kHmacDigestNumBytes / sizeof(uint32_t),
  /**
   * Size of a SHA-384 digest in bytes.
   */
  kHmacSha384DigestNumBytes = 48,
  /**
   * Size of a SHA-384 digest in 32-bit words.
   */
  kHmacSha384DigestNumWords = kHmacSha384DigestNumBytes / sizeof(uint32_t),
  /**
   * Size of a HMAC-SHA-256 key in bytes.
   */
  kHmacKeyNumBytes = kHmacDigestNumBytes,
  /**
   * Size of a HMAC-SHA-256 key in 32-bit words.
   */
  kHmacKeyNumWords = kHmacDigestNumWords,
};

/**
 * A typed representation of the HMAC digest.
 */
typedef struct hmac_digest {
  uint32_t digest[kHmacDigestNumWords];
} hmac_digest_t;

/**
 * A typed representation of a SHA-384 digest.
 *
 * Words are read in ascending order (`HMAC_DIGEST_0 .. HMAC_DIGEST_11`) with
 * `DIGEST_SWAP = 1`, yielding natural FIPS 180-4 big-endian byte order on
 * little-endian Ibex: `((const uint8_t *)digest)[j] == SHA384[j]`.
 */
typedef struct hmac_sha384_digest {
  uint32_t digest[kHmacSha384DigestNumWords];
} hmac_sha384_digest_t;
OT_ASSERT_SIZE(hmac_sha384_digest_t, 48);

/**
 * A typed representation of the HMAC secret key (for HMAC-SHA256 mode).
 */
typedef struct hmac_key {
  uint32_t key[kHmacDigestNumWords];
} hmac_key_t;

/**
 * Stored SHA256 operation state.
 *
 * Does not store the configuration of the block, so it is important that
 * configuration parameters such as digest endianness match up when the
 * operation is restarted.
 */
typedef struct hmac_context {
  uint32_t msg_len_upper;
  uint32_t msg_len_lower;
  uint32_t digest[kHmacDigestNumWords];
} hmac_context_t;

/**
 * Configure the HMAC block in HMAC-SHA256 mode.
 *
 * This function resets the HMAC module to clear the digest register.
 * It then configures the HMAC block in HMAC mode with digest output
 * in the requested endianness.
 *
 * @param big_endian Whether or not to initialize the peripheral for big-endian
 *                   results.
 */
void sc_hmac_hmac_sha256_configure(bool big_endian_digest, hmac_key_t key);

/**
 * Convenience single-shot function for computing the HMAC-SHA-256 keyed-digest
 * of a contiguous buffer.
 *
 * @param data Buffer to copy data from.
 * @param len Size of the `data` buffer in bytes.
 * @param key Secret key to use.
 * @param big_endian_digest Whether to configure the hardware to produce a
 *                          big-endian digest.
 * @param[out] digest Buffer to copy digest to.
 */
void sc_hmac_hmac_sha256(const void *data, size_t len, hmac_key_t key,
                         bool big_endian_digest, hmac_digest_t *digest);

/**
 * Configure the HMAC block in SHA256 mode.
 *
 * This function resets the HMAC module to clear the digest register.
 * It then configures the HMAC block in SHA256 mode with digest output
 * in the requested endianness.
 *
 * @param big_endian Whether or not to initialize the peripheral for big-endian
 *                   results.
 */
void hmac_sha256_configure(bool big_endian_digest);

/**
 * Starts a new operation on the pre-configured HMAC block.
 *
 * Call `hmac_sha256_configure` first.
 */
void hmac_sha256_start(void);

/**
 * Configures and starts HMAC in SHA256 mode with little-endian output.
 */
#if defined(OT_PLATFORM_RV32) || defined(HMAC_UNIT_TEST_)
inline void hmac_sha256_init(void) {
  hmac_sha256_configure(false);
  hmac_sha256_start();
}
#else
void hmac_sha256_init(void);
#endif

/**
 * Configures and starts HMAC in HMAC mode with little-endian output.
 */
inline void sc_hmac_hmac_sha256_init(hmac_key_t key, bool big_endian_digest) {
  sc_hmac_hmac_sha256_configure(big_endian_digest, key);
  hmac_sha256_start();
}

/**
 * Sends `len` bytes from `data` to the SHA2-256 function.
 *
 * This function does not check for the size of the available HMAC
 * FIFO. Since the this function is meant to run in blocking mode,
 * polling for FIFO status is equivalent to stalling on FIFO write.
 *
 * @param data Buffer to copy data from.
 * @param len Size of the `data` buffer in bytes.
 */
void hmac_sha256_update(const void *data, size_t len);

/**
 * Sends `len` 32-bit words from `data` to the SHA2-256 function.
 *
 * This function does not check for the size of the available HMAC
 * FIFO. Since the this function is meant to run in blocking mode,
 * polling for FIFO status is equivalent to stalling on FIFO write.
 *
 * @param data Buffer to copy data from.
 * @param len Size of the `data` buffer in words.
 */
void hmac_sha256_update_words(const uint32_t *data, size_t len);

/**
 * Begin processing the final digest for HMAC.
 */
void hmac_sha256_process(void);

/**
 * Finalizes SHA256 operation and copies truncated output.
 *
 * Copies only the first `len` 32-bit words of the digest. The caller must
 * ensure enough space is available in the buffer.
 *
 * Note: the caller must call `hmac_sha256_process()` before calling this.
 *
 * @param[out] digest Buffer to copy digest to.
 * @param[out] len Requested word-length.
 */
void hmac_sha256_final_truncated(uint32_t *digest, size_t len);

/**
 * Finalizes SHA256 operation and writes `digest` buffer.
 *
 * Note: the caller must call `hmac_sha256_process()` before calling this.
 *
 * @param[out] digest Buffer to copy digest to.
 */
#if defined(OT_PLATFORM_RV32) || defined(HMAC_UNIT_TEST_)
inline void hmac_sha256_final(hmac_digest_t *digest) {
  hmac_sha256_final_truncated(digest->digest, ARRAYSIZE(digest->digest));
}
#else
void hmac_sha256_final(hmac_digest_t *digest);
#endif

/**
 * Convenience single-shot function for computing the SHA-256 digest of a
 * contiguous buffer.
 *
 * @param data Buffer to copy data from.
 * @param len Size of the `data` buffer in bytes.
 * @param[out] digest Buffer to copy digest to.
 */
void hmac_sha256(const void *data, size_t len, hmac_digest_t *digest);

/**
 * Save an operation's working state for later.
 *
 * This function issues the `stop` command and then waits for HMAC's `done`
 * interrupt.
 *
 * IMPORTANT: the caller must ensure that the amount of message input written
 * between `start` or `restore` and this function is a *nonzero* number of full
 * message blocks (512 bits for SHA256). Otherwise, the hardware will wait for
 * more input before issuing the `done` interrupt, and the computation will
 * spin forever.
 *
 * @param[out] ctx Saved operation state.
 */
void hmac_sha256_save(hmac_context_t *ctx);

/**
 * Restore an operation's working state.
 *
 * Issues the `continue` command after restoring the state. Call
 * `hmac_sha256_configure()` to set the HMAC configuration before calling this
 * function.
 *
 * @param ctx Saved operation state.
 */
void hmac_sha256_restore(const hmac_context_t *ctx);

/**
 * Configure the HMAC block in SHA2-384 mode with big-endian (natural FIPS
 * 180-4) digest output (`ENDIAN_SWAP = 0`, `DIGEST_SWAP = 1`, `KEY_NONE`).
 *
 * This function resets the HMAC module to clear the digest register.
 */
void hmac_sha384_configure(void);

/**
 * Configures and starts HMAC in SHA2-384 mode with natural big-endian output.
 */
void hmac_sha384_init(void);

/**
 * Sends `len` bytes from `data` to the SHA2-384 function.
 *
 * @param data Buffer to copy data from.
 * @param len Size of the `data` buffer in bytes.
 */
void hmac_sha384_update(const void *data, size_t len);

/**
 * Sends `len` 32-bit words from `data` to the SHA2-384 function.
 *
 * @param data Buffer to copy data from.
 * @param len Size of the `data` buffer in words.
 */
void hmac_sha384_update_words(const uint32_t *data, size_t len);

/**
 * Begin processing the final digest for SHA2-384.
 */
void hmac_sha384_process(void);

/**
 * Finalizes SHA2-384 operation and writes all 12 words (`HMAC_DIGEST_0 ..
 * HMAC_DIGEST_11` in ascending order) to `digest`.
 *
 * Note: the caller must call `hmac_sha384_process()` before calling this.
 *
 * @param[out] digest Buffer to copy the 48-byte digest to.
 */
void hmac_sha384_final(hmac_sha384_digest_t *digest);

/**
 * Convenience single-shot function for computing the SHA-384 digest of a
 * contiguous buffer.
 *
 * @param data Buffer to copy data from.
 * @param len Size of the `data` buffer in bytes.
 * @param[out] digest Buffer to copy the 48-byte digest to.
 */
void hmac_sha384(const void *data, size_t len, hmac_sha384_digest_t *digest);

#ifdef __cplusplus
}
#endif

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_HMAC_H_
