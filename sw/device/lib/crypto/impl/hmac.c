// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/include/hmac.h"

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/crypto/drivers/hmac.h"
#include "sw/device/lib/crypto/drivers/rv_core_ibex.h"
#include "sw/device/lib/crypto/impl/cmvp.h"
#include "sw/device/lib/crypto/impl/hash.h"
#include "sw/device/lib/crypto/impl/keyblob.h"
#include "sw/device/lib/crypto/impl/state.h"
#include "sw/device/lib/crypto/impl/status.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/integrity.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('h', 'm', 'c')

/**
 * HMAC cleanup guard.
 */
OT_USED static void hmac_flush_guard(uint32_t *dummy) {
  (void)dummy;
  (void)hmac_fifo_flush();
}

/**
 * Ensure that the HMAC context is large enough. For FI hardening, two redundant
 * contexts are created as well as a word storing the security level.
 */
static_assert(
    sizeof(otcrypto_hmac_context_t) >=
        2 * sizeof(hmac_ctx_t) + sizeof(uint32_t),
    "`otcrypto_hmac_context_t` must hold two `hmac_ctx_t` plus a word.");

/**
 * Ensure that HMAC driver structs are suitable for `hardened_memcpy()` and
 * `hardened_memshred()`.
 */
static_assert(sizeof(hmac_ctx_t) % sizeof(uint32_t) == 0,
              "Size of `hmac_ctx_t` must be a multiple of the word size for "
              "`hardened_memcpy()`");
static_assert(sizeof(hmac_key_t) % sizeof(uint32_t) == 0,
              "Size of `hmac_key_t` must be a multiple of the word size for "
              "`hardened_memshred()`");

/**
 * Ensure kOtcryptoSha2CtxStructWords matches sizeof(hmac_ctx_t) so the
 * context slot offsets below are correct.
 */
static_assert(
    kOtcryptoSha2CtxStructWords == sizeof(hmac_ctx_t) / sizeof(uint32_t),
    "`kOtcryptoSha2CtxStructWords` must equal `sizeof(hmac_ctx_t)` in words.");

enum {
  // Slot 0: security level (bits [15:0]) and hardened short-key flag
  // (`hardened_byte_bool_t` in bits [23:16]).
  kCtxSecurityLevelOffset = 0,
  // Slot 1: primary hmac_ctx_t.
  kCtxPrimaryOffset = 1,
  // Slot 2: redundant hmac_ctx_t (Medium/High only).
  kCtxRedundantOffset = 1 + kOtcryptoSha2CtxStructWords,
};

static_assert(kOtcryptoKeySecurityLevelLow <= UINT16_MAX &&
                  kOtcryptoKeySecurityLevelMedium <= UINT16_MAX &&
                  kOtcryptoKeySecurityLevelHigh <= UINT16_MAX,
              "Security level enum values must fit in 16 bits.");

/**
 * Packs security level and short-key approval metadata into Slot 0.
 *
 * @param security_level Key security level.
 * @param short_key Whether the key length is shorter than 14 bytes.
 * @return Packed metadata word.
 */
static inline uint32_t hmac_ctx_pack_metadata(
    otcrypto_key_security_level_t security_level,
    hardened_byte_bool_t short_key) {
  return ((uint32_t)short_key << 16) | ((uint32_t)security_level & 0xFFFFu);
}

/**
 * Extracts the security level from Slot 0 of an HMAC context.
 *
 * @param ctx Generic HMAC context.
 * @return Key security level.
 */
static inline otcrypto_key_security_level_t hmac_ctx_security_level(
    const otcrypto_hmac_context_t *ctx) {
  return (otcrypto_key_security_level_t)(ctx->data[kCtxSecurityLevelOffset] &
                                         0xFFFFu);
}

/**
 * Extracts the short-key flag from Slot 0 of an HMAC context.
 *
 * @param ctx Generic HMAC context.
 * @return Hardened byte bool indicating whether key_length < 14.
 */
static inline hardened_byte_bool_t hmac_ctx_is_short_key(
    const otcrypto_hmac_context_t *ctx) {
  return (hardened_byte_bool_t)((ctx->data[kCtxSecurityLevelOffset] >> 16) &
                                0xFFu);
}

/**
 * Compute the key block (see FIPS 198-1, Section 4, Steps 1-3) together with
 * its checksum.
 *
 * Adds padding and in some cases pre-hashes the HMAC key to get a value the
 * length of the underlying message block size. This length is then set in
 * the key_len field of hmac_key_t.
 *
 * The caller must ensure that at least `key_block_wordlen` 32-bit words of
 * space is allocated at the destination `key_block` buffer.
 *
 * @param key The blinded input key.
 * @param key_block_wordlen Block size in 32-bit words.
 * @param[out] hmac_key Destination of the HMAC key struct.
 * @return Result of the operation.
 */
static status_t hmac_key_construct(const otcrypto_blinded_key_t *key,
                                   size_t key_block_wordlen,
                                   hmac_key_t *hmac_key) {
  // HMAC HWIP does not support masking, so we need to unmask the key.
  size_t unmasked_key_len = keyblob_share_num_words(key->config);
  if (unmasked_key_len == 0 || unmasked_key_len > kOtcryptoWrappedKeyMaxWords ||
      key_block_wordlen > kHmacMaxBlockWords) {
    return OTCRYPTO_BAD_ARGS;
  }
  uint32_t unmasked_key[kOtcryptoWrappedKeyMaxWords];

  otcrypto_const_byte_buf_t unmasked_key_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t,
                        (unsigned char *)unmasked_key, key->config.key_length);
  HARDENED_TRY(keyblob_key_unmask(key, unmasked_key_len, unmasked_key));

  // Pre-populate with 0s, in order to pad keys smaller than the internal
  // block size, according to FIPS 198-1, Section 4.
  memset(hmac_key->key_block, 0, key_block_wordlen * sizeof(uint32_t));
  // If the key is larger than the internal block size, we need to hash it
  // according to FIPS 198-1, Section 4, Step 2.
  if (launder32(key->config.key_length) >
      key_block_wordlen * sizeof(uint32_t)) {
    otcrypto_hmac_key_mode_t used_key_mode = launder32(0);
    otcrypto_hash_mode_t hash_mode = launder32(0);
    switch (key->config.key_mode) {
      case kOtcryptoKeyModeHmacSha256:
        hash_mode = kOtcryptoHashModeSha256;
        used_key_mode = launder32(used_key_mode) | kOtcryptoKeyModeHmacSha256;
        break;
      case kOtcryptoKeyModeHmacSha384:
        hash_mode = kOtcryptoHashModeSha384;
        used_key_mode = launder32(used_key_mode) | kOtcryptoKeyModeHmacSha384;
        break;
      case kOtcryptoKeyModeHmacSha512:
        hash_mode = kOtcryptoHashModeSha512;
        used_key_mode = launder32(used_key_mode) | kOtcryptoKeyModeHmacSha512;
        break;
      default:
        // COVERAGE (SW ERR) This is an internal function which is given only
        // correct coded inputs.
        return OTCRYPTO_BAD_ARGS;
    }
    HARDENED_CHECK_EQ(used_key_mode, key->config.key_mode);

    if (key->config.security_level != kOtcryptoKeySecurityLevelHigh) {
      HARDENED_TRY(
          sha2_message(hash_mode, &unmasked_key_buf, hmac_key->key_block));
    } else {
      // Create an inverted copy of the input key and run the real sha and
      // inverted one in a random order.
      uint32_t key_copy[kHmacMaxBlockWords];
      uint32_t random_unmasked_key[kOtcryptoWrappedKeyMaxWords];
      otcrypto_const_byte_buf_t random_unmasked_key_buf = OTCRYPTO_MAKE_BUF(
          otcrypto_const_byte_buf_t, (unsigned char *)random_unmasked_key,
          key->config.key_length);
      hardened_memshred(random_unmasked_key, unmasked_key_len);

      bool swap = ibex_rnd32_read() & 0x1;
      if (swap) {
        HARDENED_TRY(
            sha2_message(hash_mode, &random_unmasked_key_buf, key_copy));
        HARDENED_TRY(
            sha2_message(hash_mode, &unmasked_key_buf, hmac_key->key_block));
      } else {
        HARDENED_TRY(
            sha2_message(hash_mode, &unmasked_key_buf, hmac_key->key_block));
        HARDENED_TRY(
            sha2_message(hash_mode, &random_unmasked_key_buf, key_copy));
      }
      hardened_memshred(key_copy, key_block_wordlen);
    }
  } else {
    HARDENED_CHECK_LE(key->config.key_length,
                      key_block_wordlen * sizeof(uint32_t));
    HARDENED_TRY(
        hardened_memcpy(hmac_key->key_block, unmasked_key, unmasked_key_len));
    HARDENED_CHECK_EQ(
        hardened_memeq(unmasked_key, hmac_key->key_block, unmasked_key_len),
        kHardenedBoolTrue);
    // If the key size isn't a multiple of the word size, zero the last few
    // bytes.
    size_t offset = key->config.key_length % sizeof(uint32_t);
    if (offset != 0) {
      unsigned char *key_end_ptr =
          (unsigned char *)(&hmac_key->key_block[unmasked_key_len]);
      size_t num_zero_bytes = sizeof(uint32_t) - offset;
      memset(key_end_ptr - num_zero_bytes, 0, num_zero_bytes);
    }
  }

  // Set the key length to the key block word length.
  hmac_key->key_len = key_block_wordlen;

  // Create the checksum of the key and store it in the key structure.
  hmac_key->checksum = hmac_key_integrity_checksum(hmac_key);

  hardened_memshred(unmasked_key, unmasked_key_len);
  return OTCRYPTO_OK;
}

/**
 * Checks for NULL pointers or invalid settings in the HMAC key.
 *
 * @param key HMAC key.
 * @return OK or error.
 */
static status_t check_key(const otcrypto_blinded_key_t *key) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (key == NULL || key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // The underlying HMAC hardware does not have sideload support.
  if (key->config.hw_backed != kHardenedBoolFalse) {
    // COVERAGE (SW ERR) HMAC does not allow sideloading.
    return OTCRYPTO_BAD_ARGS;
  }

  // Reject zero-length keys and bound the key length to the maximum supported
  // keyblob size.
  if (launder32(key->config.key_length) == 0 ||
      launder32(key->config.key_length) >
          kOtcryptoWrappedKeyMaxWords * sizeof(uint32_t)) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_GT(key->config.key_length, 0);
  HARDENED_CHECK_LE(key->config.key_length,
                    kOtcryptoWrappedKeyMaxWords * sizeof(uint32_t));

  // Check the integrity of the key.
  if (launder32(otcrypto_integrity_blinded_key_check(key)) !=
      kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(otcrypto_integrity_blinded_key_check(key),
                    kHardenedBoolTrue);

  return OTCRYPTO_OK;
}

OT_WARN_UNUSED_RESULT
otcrypto_status_t otcrypto_hmac(const otcrypto_blinded_key_t *key,
                                const otcrypto_const_byte_buf_t *input_message,
                                otcrypto_word32_buf_t *tag) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_HMAC);
  // Check the key for locked state, null pointers, or invalid configurations.
  HARDENED_TRY(check_key(key));
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  // Check for null pointers.
  if (tag == NULL || tag->data == NULL || input_message == NULL ||
      (input_message->data == NULL && input_message->len != 0)) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  if (key->config.key_length < 14) {
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
  }

  uint32_t hw_cleanup_guard __attribute__((cleanup(hmac_flush_guard))) = 1;
  barrier32(hw_cleanup_guard);

  OTCRYPTO_HEALTH_CHECK(key->config.key_mode == kOtcryptoKeyModeHmacSha256
                            ? kTestHmacSha256Bit
                            : kTestHmacSha512Bit);

  // Call the appropriate function from the HMAC driver.
  status_t (*cl_fn)(const hmac_key_t *, const otcrypto_const_byte_buf_t *,
                    otcrypto_word32_buf_t *) = NULL;
  status_t (*redundant_fn)(const hmac_key_t *,
                           const otcrypto_const_byte_buf_t *,
                           otcrypto_word32_buf_t *) = NULL;
  size_t block_words = 0;
  size_t digest_words = 0;
  otcrypto_hmac_key_mode_t key_mode_used = launder32(0);

  switch (key->config.key_mode) {
    case kOtcryptoKeyModeHmacSha256:
      key_mode_used = launder32(key_mode_used) | kOtcryptoKeyModeHmacSha256;
      block_words = kHmacSha256BlockWords;
      digest_words = kHmacSha256DigestWords;
      cl_fn = hmac_hmac_sha256_cl;
      redundant_fn = hmac_hmac_sha256_redundant;
      break;
    case kOtcryptoKeyModeHmacSha384:
      key_mode_used = launder32(key_mode_used) | kOtcryptoKeyModeHmacSha384;
      block_words = kHmacSha384BlockWords;
      digest_words = kHmacSha384DigestWords;
      cl_fn = hmac_hmac_sha384;
      redundant_fn = hmac_hmac_sha384_redundant;
      break;
    case kOtcryptoKeyModeHmacSha512:
      key_mode_used = launder32(key_mode_used) | kOtcryptoKeyModeHmacSha512;
      block_words = kHmacSha512BlockWords;
      digest_words = kHmacSha512DigestWords;
      cl_fn = hmac_hmac_sha512;
      redundant_fn = hmac_hmac_sha512_redundant;
      break;
    default:
      return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(launder32(key_mode_used), key->config.key_mode);

  // Check the digest length (allow truncated tags >= 64 bits / 2 words up to
  // the full digest length).
  if (tag->len < 2 || tag->len > digest_words) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Preload the tag with randomness.
  hardened_memshred(tag->data, tag->len);

  uint32_t full_tag_data[kHmacMaxDigestWords];
  otcrypto_word32_buf_t full_tag =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, full_tag_data, digest_words);

  hmac_key_t hmac_key;
  HARDENED_TRY(hmac_key_construct(key, block_words, &hmac_key));

  if (launder32(key->config.security_level) == kOtcryptoKeySecurityLevelLow) {
    // No protection against FI.
    HARDENED_CHECK_EQ(key->config.security_level, kOtcryptoKeySecurityLevelLow);
    HARDENED_TRY(cl_fn(&hmac_key, input_message, &full_tag));
    HARDENED_TRY(hardened_memcpy(tag->data, full_tag_data, tag->len));
    hardened_memshred((uint32_t *)&hmac_key,
                      sizeof(hmac_key) / sizeof(uint32_t));
    return otcrypto_eval_exit(OTCRYPTO_OK);
  } else if (launder32(key->config.security_level) ==
             kOtcryptoKeySecurityLevelMedium) {
    // Call the HMAC core twice and compare both tags. This serves as a FI
    // countermeasure.
    // First HMAC computation using the HMAC core.
    HARDENED_CHECK_EQ(key->config.security_level,
                      kOtcryptoKeySecurityLevelMedium);
    HARDENED_TRY(cl_fn(&hmac_key, input_message, &full_tag));
    // Second HMAC computation using the HMAC core.
    uint32_t tag_redundant_data[kHmacMaxDigestWords];
    otcrypto_word32_buf_t tag_redundant = OTCRYPTO_MAKE_BUF(
        otcrypto_word32_buf_t, tag_redundant_data, digest_words);
    hmac_key_t hmac_key_redundant;
    HARDENED_TRY(hmac_key_construct(key, block_words, &hmac_key_redundant));
    HARDENED_TRY(cl_fn(&hmac_key_redundant, input_message, &tag_redundant));
    // Comparison of both tags.
    HARDENED_CHECK_EQ(
        hardened_memeq(full_tag_data, tag_redundant_data, digest_words),
        kHardenedBoolTrue);
    HARDENED_TRY(hardened_memcpy(tag->data, full_tag_data, tag->len));
    HARDENED_CHECK_EQ(hardened_memeq(tag->data, tag_redundant_data, tag->len),
                      kHardenedBoolTrue);
    hardened_memshred((uint32_t *)&hmac_key,
                      sizeof(hmac_key) / sizeof(uint32_t));
    hardened_memshred((uint32_t *)&hmac_key_redundant,
                      sizeof(hmac_key_redundant) / sizeof(uint32_t));
    return otcrypto_eval_exit(OTCRYPTO_OK);
  } else {
    // Perform two HMAC operations. The first call uses the HMAC core. The
    // second use uses a HMAC implementation that does not use the HMAC
    // core. This serves as a FI countermeasure.
    HARDENED_CHECK_EQ(launder32(key->config.security_level),
                      kOtcryptoKeySecurityLevelHigh);
    // First HMAC computation using the HMAC core.
    HARDENED_TRY(cl_fn(&hmac_key, input_message, &full_tag));
    // Second HMAC computation without using the HMAC core.
    uint32_t tag_redundant_data[kHmacMaxDigestWords];
    otcrypto_word32_buf_t tag_redundant = OTCRYPTO_MAKE_BUF(
        otcrypto_word32_buf_t, tag_redundant_data, digest_words);
    hmac_key_t hmac_key_redundant;
    HARDENED_TRY(hmac_key_construct(key, block_words, &hmac_key_redundant));
    HARDENED_TRY(
        redundant_fn(&hmac_key_redundant, input_message, &tag_redundant));
    // Comparison of both tags.
    HARDENED_CHECK_EQ(
        hardened_memeq(full_tag_data, tag_redundant_data, digest_words),
        kHardenedBoolTrue);
    HARDENED_TRY(hardened_memcpy(tag->data, full_tag_data, tag->len));
    HARDENED_CHECK_EQ(hardened_memeq(tag->data, tag_redundant_data, tag->len),
                      kHardenedBoolTrue);
    hardened_memshred((uint32_t *)&hmac_key,
                      sizeof(hmac_key) / sizeof(uint32_t));
    hardened_memshred((uint32_t *)&hmac_key_redundant,
                      sizeof(hmac_key_redundant) / sizeof(uint32_t));
    return otcrypto_eval_exit(OTCRYPTO_OK);
  }

  // Should be unreachable.
  // COVERAGE (FI CM) This is unreachable code, it is added for fault
  // protection.
  HARDENED_TRAP();
  return otcrypto_eval_exit(OTCRYPTO_FATAL_ERR);
}

otcrypto_status_t otcrypto_hmac_init(otcrypto_hmac_context_t *ctx,
                                     const otcrypto_blinded_key_t *key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_HMAC_INIT);
  // Check the key for locked state, null pointers, or invalid configurations.
  HARDENED_TRY(check_key(key));
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (ctx == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  hardened_byte_bool_t short_key = kHardenedByteBoolFalse;
  if (launder32(key->config.key_length) < 14) {
    // COVERAGE (MISSING) Short keys (< 14 bytes) in streaming HMAC init are
    // not covered.
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
    short_key = kHardenedByteBoolTrue;
  }

  uint32_t hw_cleanup_guard __attribute__((cleanup(hmac_flush_guard))) = 1;
  barrier32(hw_cleanup_guard);

  OTCRYPTO_HEALTH_CHECK(key->config.key_mode == kOtcryptoKeyModeHmacSha256
                            ? kTestHmacSha256Bit
                            : kTestHmacSha512Bit);

  hmac_ctx_t primary_ctx = {0};
  hmac_ctx_t redundant_ctx = {0};
  hmac_key_t hmac_key = {0};
  otcrypto_hmac_key_mode_t key_mode_used = launder32(0);

  void (*init_fn)(const hmac_key_t *, hmac_ctx_t *) = NULL;
  status_t (*init_redundant_fn)(const hmac_key_t *, hmac_ctx_t *) = NULL;
  size_t block_words = 0;

  switch (launder32(key->config.key_mode)) {
    case kOtcryptoKeyModeHmacSha256:
      key_mode_used = launder32(key_mode_used) | kOtcryptoKeyModeHmacSha256;
      block_words = kHmacSha256BlockWords;
      init_fn = hmac_hmac_sha256_init_cl;
      init_redundant_fn = hmac_hmac_sha256_init_redundant;
      break;
    case kOtcryptoKeyModeHmacSha384:
      key_mode_used = launder32(key_mode_used) | kOtcryptoKeyModeHmacSha384;
      block_words = kHmacSha384BlockWords;
      init_fn = hmac_hmac_sha384_init;
      init_redundant_fn = hmac_hmac_sha384_init_redundant;
      break;
    case kOtcryptoKeyModeHmacSha512:
      key_mode_used = launder32(key_mode_used) | kOtcryptoKeyModeHmacSha512;
      block_words = kHmacSha512BlockWords;
      init_fn = hmac_hmac_sha512_init;
      init_redundant_fn = hmac_hmac_sha512_init_redundant;
      break;
    default:
      return OTCRYPTO_BAD_ARGS;
  }
  // Check if we landed in the correct case statement. Use ORs for this to
  // avoid that multiple cases were executed.
  HARDENED_CHECK_EQ(launder32(key_mode_used), key->config.key_mode);

  HARDENED_TRY(hmac_key_construct(key, block_words, &hmac_key));
  init_fn(&hmac_key, &primary_ctx);

  if (launder32(key->config.security_level) == kOtcryptoKeySecurityLevelLow) {
    HARDENED_CHECK_EQ(launder32(key->config.security_level),
                      kOtcryptoKeySecurityLevelLow);
  } else if (launder32(key->config.security_level) ==
             kOtcryptoKeySecurityLevelMedium) {
    // For a medium security level, call the init function a second time.
    HARDENED_CHECK_EQ(launder32(key->config.security_level),
                      kOtcryptoKeySecurityLevelMedium);
    init_fn(&hmac_key, &redundant_ctx);
  } else {
    // For a high security level, the redundant init is done using a
    // different implementation approach.
    HARDENED_TRY(init_redundant_fn(&hmac_key, &redundant_ctx));
  }

  ctx->data[kCtxSecurityLevelOffset] =
      hmac_ctx_pack_metadata(key->config.security_level, short_key);
  randomized_bytecopy(&ctx->data[kCtxPrimaryOffset], &primary_ctx,
                      sizeof(hmac_ctx_t));
  HARDENED_CHECK_EQ(
      consttime_memeq_byte(&primary_ctx, &ctx->data[kCtxPrimaryOffset],
                           sizeof(hmac_ctx_t)),
      kHardenedBoolTrue);
  if (launder32(key->config.security_level) != kOtcryptoKeySecurityLevelLow) {
    // Check if the redundant init function produced the same context.
    randomized_bytecopy(&ctx->data[kCtxRedundantOffset], &redundant_ctx,
                        sizeof(hmac_ctx_t));
    HARDENED_CHECK_EQ(
        consttime_memeq_byte(&redundant_ctx, &ctx->data[kCtxRedundantOffset],
                             sizeof(hmac_ctx_t)),
        kHardenedBoolTrue);
  }
  hardened_memshred((uint32_t *)&hmac_key, sizeof(hmac_key) / sizeof(uint32_t));
  hardened_memshred((uint32_t *)&primary_ctx,
                    sizeof(primary_ctx) / sizeof(uint32_t));
  hardened_memshred((uint32_t *)&redundant_ctx,
                    sizeof(redundant_ctx) / sizeof(uint32_t));
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

/**
 * Check that the message, digest, partial block, and key sizes in a context
 * are safe.
 *
 * @param hmac_ctx HMAC context object.
 * @return OK or error.
 */
OT_WARN_UNUSED_RESULT
static status_t check_lengths(const hmac_ctx_t *hmac_ctx) {
  if (hmac_ctx->msg_block_wordlen == 0 ||
      hmac_ctx->msg_block_wordlen > kHmacMaxBlockWords ||
      hmac_ctx->digest_wordlen > kHmacMaxDigestWords ||
      hmac_ctx->partial_block_bytelen >=
          hmac_ctx->msg_block_wordlen * sizeof(uint32_t) ||
      hmac_ctx->key.key_len > kHmacMaxBlockWords) {
    return OTCRYPTO_BAD_ARGS;
  }
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_hmac_update(
    otcrypto_hmac_context_t *const ctx,
    const otcrypto_const_byte_buf_t *input_message) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_HMAC_UPDATE);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (ctx == NULL || input_message == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Check for null input message with nonzero length.
  if (input_message->data == NULL && input_message->len != 0) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  uint32_t hw_cleanup_guard __attribute__((cleanup(hmac_flush_guard))) = 1;
  barrier32(hw_cleanup_guard);

  if (launder32(hmac_ctx_is_short_key(ctx)) != kHardenedByteBoolFalse) {
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
  }
  otcrypto_key_security_level_t security_level = hmac_ctx_security_level(ctx);

  hmac_ctx_t primary_ctx;
  HARDENED_TRY(hardened_memcpy((uint32_t *)&primary_ctx,
                               (const uint32_t *)&ctx->data[kCtxPrimaryOffset],
                               sizeof(hmac_ctx_t) / sizeof(uint32_t)));
  HARDENED_TRY(check_lengths(&primary_ctx));
  OTCRYPTO_HEALTH_CHECK(primary_ctx.digest_wordlen == kHmacSha256DigestWords
                            ? kTestHmacSha256Bit
                            : kTestHmacSha512Bit);
  HARDENED_TRY(hmac_update(&primary_ctx, input_message));
  randomized_bytecopy(&ctx->data[kCtxPrimaryOffset], &primary_ctx,
                      sizeof(hmac_ctx_t));
  HARDENED_CHECK_EQ(
      consttime_memeq_byte(&primary_ctx, &ctx->data[kCtxPrimaryOffset],
                           sizeof(hmac_ctx_t)),
      kHardenedBoolTrue);
  hardened_memshred((uint32_t *)&primary_ctx,
                    sizeof(primary_ctx) / sizeof(uint32_t));

  if (launder32(security_level) != kOtcryptoKeySecurityLevelLow) {
    // Perform the update a second time and check if the same context got
    // procuced by both instances.
    hmac_ctx_t redundant_ctx;
    HARDENED_TRY(
        hardened_memcpy((uint32_t *)&redundant_ctx,
                        (const uint32_t *)&ctx->data[kCtxRedundantOffset],
                        sizeof(hmac_ctx_t) / sizeof(uint32_t)));
    HARDENED_TRY(check_lengths(&redundant_ctx));
    HARDENED_TRY(hmac_update(&redundant_ctx, input_message));
    randomized_bytecopy(&ctx->data[kCtxRedundantOffset], &redundant_ctx,
                        sizeof(hmac_ctx_t));
    HARDENED_CHECK_EQ(
        consttime_memeq_byte(&redundant_ctx, &ctx->data[kCtxRedundantOffset],
                             sizeof(hmac_ctx_t)),
        kHardenedBoolTrue);
    hardened_memshred((uint32_t *)&redundant_ctx,
                      sizeof(redundant_ctx) / sizeof(uint32_t));
  }

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_hmac_final(otcrypto_hmac_context_t *const ctx,
                                      otcrypto_word32_buf_t *tag) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_HMAC_FINAL);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (ctx == NULL || tag == NULL || tag->data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  uint32_t hw_cleanup_guard __attribute__((cleanup(hmac_flush_guard))) = 1;
  barrier32(hw_cleanup_guard);

  if (launder32(hmac_ctx_is_short_key(ctx)) != kHardenedByteBoolFalse) {
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
  }
  otcrypto_key_security_level_t security_level = hmac_ctx_security_level(ctx);

  hmac_ctx_t primary_ctx;
  HARDENED_TRY(hardened_memcpy((uint32_t *)&primary_ctx,
                               (const uint32_t *)&ctx->data[kCtxPrimaryOffset],
                               sizeof(hmac_ctx_t) / sizeof(uint32_t)));

  HARDENED_TRY(check_lengths(&primary_ctx));
  OTCRYPTO_HEALTH_CHECK(primary_ctx.digest_wordlen == kHmacSha256DigestWords
                            ? kTestHmacSha256Bit
                            : kTestHmacSha512Bit);

  // Check the digest length.
  if (launderw(tag->len) != launderw(primary_ctx.digest_wordlen)) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(tag->len, primary_ctx.digest_wordlen);

  if (launder32(security_level) == kOtcryptoKeySecurityLevelLow) {
    HARDENED_CHECK_EQ(launder32(security_level), kOtcryptoKeySecurityLevelLow);
    HARDENED_TRY(hmac_final(&primary_ctx, tag));
    hardened_memshred(ctx->data, ARRAYSIZE(ctx->data));
    return otcrypto_eval_exit(OTCRYPTO_OK);
  }

  // For medium and high security levels, finalize both instances.
  HARDENED_TRY(hmac_final(&primary_ctx, tag));

  hmac_ctx_t redundant_ctx;
  HARDENED_TRY(
      hardened_memcpy((uint32_t *)&redundant_ctx,
                      (const uint32_t *)&ctx->data[kCtxRedundantOffset],
                      sizeof(hmac_ctx_t) / sizeof(uint32_t)));
  HARDENED_TRY(check_lengths(&redundant_ctx));

  uint32_t tag_redundant_data[kHmacMaxDigestWords];
  otcrypto_word32_buf_t tag_redundant =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, tag_redundant_data, tag->len);

  if (launder32(security_level) == kOtcryptoKeySecurityLevelMedium) {
    HARDENED_CHECK_EQ(launder32(security_level),
                      kOtcryptoKeySecurityLevelMedium);
    HARDENED_TRY(hmac_final(&redundant_ctx, &tag_redundant));
  } else {
    // For a high security level, the redundant init is done using a
    // different implementation approach.
    HARDENED_CHECK_EQ(launder32(security_level), kOtcryptoKeySecurityLevelHigh);
    switch (launder32(redundant_ctx.digest_wordlen)) {
      case kHmacSha256DigestWords:
        HARDENED_CHECK_EQ(redundant_ctx.digest_wordlen, kHmacSha256DigestWords);
        HARDENED_TRY(
            hmac_hmac_sha256_final_redundant(&redundant_ctx, &tag_redundant));
        break;
      case kHmacSha384DigestWords:
        HARDENED_CHECK_EQ(redundant_ctx.digest_wordlen, kHmacSha384DigestWords);
        HARDENED_TRY(
            hmac_hmac_sha384_final_redundant(&redundant_ctx, &tag_redundant));
        break;
      case kHmacSha512DigestWords:
        HARDENED_CHECK_EQ(redundant_ctx.digest_wordlen, kHmacSha512DigestWords);
        HARDENED_TRY(
            hmac_hmac_sha512_final_redundant(&redundant_ctx, &tag_redundant));
        break;
      default:
        // COVERAGE (FI CM) Unreachable unless redundant_ctx.digest_wordlen was
        // corrupted.
        return OTCRYPTO_BAD_ARGS;
    }
  }

  HARDENED_CHECK_EQ(hardened_memeq(tag->data, tag_redundant.data, tag->len),
                    kHardenedBoolTrue);
  hardened_memshred(ctx->data, ARRAYSIZE(ctx->data));
  return otcrypto_eval_exit(OTCRYPTO_OK);
}
