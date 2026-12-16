// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/include/hkdf.h"

#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/math.h"
#include "sw/device/lib/crypto/drivers/hmac.h"
#include "sw/device/lib/crypto/impl/cmvp.h"
#include "sw/device/lib/crypto/impl/keyblob.h"
#include "sw/device/lib/crypto/impl/state.h"
#include "sw/device/lib/crypto/impl/status.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/hkdf.h"
#include "sw/device/lib/crypto/include/hmac.h"
#include "sw/device/lib/crypto/include/integrity.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('h', 'k', 'd')

enum {
  // Maximum length for the salt in 32-bit words (512 bytes).
  kHkdfMaxSaltWords = 128,
  // Maximum length for the input key material (IKM) in 32-bit words (512
  // bytes).
  kHkdfMaxIkmWords = 128,
};

/**
 * Infer the digest length in 32-bit words for the given hash function.
 *
 * @param key_mode HMAC key mode.
 * @param[out] digest_words Number of words in the hash digest.
 * @return OK or error.
 */
static status_t digest_num_words_from_key_mode(otcrypto_key_mode_t key_mode,
                                               size_t *digest_words) {
  *digest_words = 0;
  size_t digest_words_set = launder32(0);
  switch (launder32(key_mode)) {
    case kOtcryptoKeyModeHmacSha256:
      *digest_words = 256 / 32;
      digest_words_set =
          launder32(digest_words_set) | kOtcryptoKeyModeHmacSha256;
      break;
    case kOtcryptoKeyModeHmacSha384:
      *digest_words = 384 / 32;
      digest_words_set =
          launder32(digest_words_set) | kOtcryptoKeyModeHmacSha384;
      break;
    case kOtcryptoKeyModeHmacSha512:
      *digest_words = 512 / 32;
      digest_words_set =
          launder32(digest_words_set) | kOtcryptoKeyModeHmacSha512;
      break;
    default:
      return OTCRYPTO_BAD_ARGS;
  }
  // Check if we landed in the correct case statement. Use ORs for this to
  // avoid that multiple cases were executed.
  HARDENED_CHECK_EQ(launder32(digest_words_set), key_mode);
  HARDENED_CHECK_NE(*digest_words, 0);
  return OTCRYPTO_OK;
}

/**
 * HMAC context cleanup guard.
 */
OT_USED static void hmac_ctx_shred(otcrypto_hmac_context_t *ctx) {
  hardened_memshred(ctx->data, kOtcryptoHmacCtxStructWords);
}

/**
 * Cleanup guard for one block buffer (tag, previous tag, mask or share).
 */
OT_USED static void key_block_shred(uint32_t (*block)[kHmacMaxDigestWords]) {
  hardened_memshred(*block, kHmacMaxDigestWords);
}

/**
 * Pseudo-random key blob cleanup guard.
 */
OT_USED static void prk_keyblob_shred(
    uint32_t (*keyblob)[kHmacMaxDigestWords * 2]) {
  hardened_memshred(*keyblob, kHmacMaxDigestWords * 2);
}

/**
 * Unmasked input key cleanup guard.
 */
OT_USED static void ikm_shred(uint32_t (*ikm)[kHkdfMaxIkmWords]) {
  hardened_memshred(*ikm, kHkdfMaxIkmWords);
}

/**
 * Runs HKDF-Extract into a pseudo-random key (PRK) blob on the stack, then
 * HKDF-Expand from it.
 *
 * Its cleanup guard wipes the PRK key blob before it returns. It is not
 * inlined, so that the caller checks its status after the wipe.
 *
 * @param ikm Blinded input key material.
 * @param salt Salt value.
 * @param info Context-specific string.
 * @param digest_bytelen Digest length in bytes, which is the PRK length.
 * @param[out] okm Blinded output keying material.
 * @return Result of the operation.
 */
OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t hkdf_extract_expand(
    const otcrypto_blinded_key_t *ikm, const otcrypto_const_byte_buf_t *salt,
    const otcrypto_const_byte_buf_t *info, size_t digest_bytelen,
    otcrypto_blinded_key_t *okm) {
  // Construct a blinded key struct for the intermediate key.
  otcrypto_key_config_t prk_config = {
      .version = otcrypto_lib_version(),
      .key_mode = ikm->config.key_mode,
      .key_length = digest_bytelen,
      .hw_backed = kHardenedBoolFalse,
      .exportable = kHardenedBoolFalse,
      .security_level = ikm->config.security_level,
  };
  size_t keyblob_wordlen = keyblob_num_words(prk_config);
  uint32_t keyblob[kHmacMaxDigestWords * 2]
      __attribute__((cleanup(prk_keyblob_shred)));
  otcrypto_blinded_key_t prk = {
      .config = prk_config,
      .keyblob = keyblob,
      .keyblob_length = keyblob_wordlen * sizeof(uint32_t),
  };

  // Call extract and expand.
  HARDENED_TRY(otcrypto_hkdf_extract(ikm, salt, &prk));
  HARDENED_TRY(otcrypto_hkdf_expand(&prk, info, okm));
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_hkdf(const otcrypto_blinded_key_t *ikm,
                                const otcrypto_const_byte_buf_t *salt,
                                const otcrypto_const_byte_buf_t *info,
                                otcrypto_blinded_key_t *okm) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_HKDF);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (ikm == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  // Infer the digest length.
  size_t digest_wordlen;
  HARDENED_TRY(
      digest_num_words_from_key_mode(ikm->config.key_mode, &digest_wordlen));
  size_t digest_bytelen = digest_wordlen * sizeof(uint32_t);

  HARDENED_TRY(hkdf_extract_expand(ikm, salt, info, digest_bytelen, okm));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

/**
 * Check that an HKDF pseudo-random key is correctly configured.
 *
 * Ensures that the key mode, length, and allocated keyblob length are suitable
 * for an HKDF pseudo-random key (i.e. the input for extract and the output for
 * expand). Does not dereference the keyblob, so it is safe to call this before
 * the keyblob is initialized.
 *
 * @param digest_words Length of the hash digest in 32-bit words.
 * @param prk Pseudo-random key struct to check.
 * @return OK if the PRK is acceptable, otherwise OTCRYPTO_BAD_ARGS.
 */
static status_t hkdf_check_prk(size_t digest_words,
                               const otcrypto_blinded_key_t *prk) {
  if (launder32(prk->config.key_mode) >> 16 != kOtcryptoKeyTypeHmac) {
    // COVERAGE (FI CM) Redundant check; callers already validate
    // prk->config.key_mode via digest_num_words_from_key_mode.
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(prk->config.key_mode >> 16, kOtcryptoKeyTypeHmac);

  // PRK should be the same length as the digest.
  size_t digest_bytelen = digest_words * sizeof(uint32_t);
  if (launder32(prk->config.key_length) != digest_bytelen) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(prk->config.key_length, digest_bytelen);

  // Check the keyblob length.
  size_t keyblob_bytelen = keyblob_num_words(prk->config) * sizeof(uint32_t);
  if (launder32(prk->keyblob_length) != keyblob_bytelen) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(prk->keyblob_length, keyblob_bytelen);

  // Ensure that the PRK is a symmetric key masked with XOR and is not supposed
  // to be hardware-backed.
  return keyblob_ensure_xor_masked(prk->config);
}

/**
 * Computes HMAC(salt, IKM), the unmasked PRK.
 *
 * Its cleanup guard wipes the unmasked input key before it returns. It is not
 * inlined, so that the caller checks its status after the wipe.
 *
 * @param ikm Blinded input key material.
 * @param unmasked_ikm_wordlen Length of one IKM share in 32-bit words.
 * @param salt_aligned_data Salt, zero-padded to whole words.
 * @param salt_bytelen Salt length in bytes.
 * @param salt_wordlen Salt length in 32-bit words.
 * @param[out] tag Destination for the HMAC tag.
 * @return Result of the operation.
 */
OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t hkdf_extract_tag(
    const otcrypto_blinded_key_t *ikm, size_t unmasked_ikm_wordlen,
    const uint32_t *salt_aligned_data, size_t salt_bytelen, size_t salt_wordlen,
    otcrypto_word32_buf_t *tag) {
  // Unmask the input key.
  uint32_t unmasked_ikm_data[kHkdfMaxIkmWords]
      __attribute__((cleanup(ikm_shred)));
  HARDENED_TRY(
      keyblob_key_unmask(ikm, unmasked_ikm_wordlen, unmasked_ikm_data));
  otcrypto_const_byte_buf_t unmasked_ikm = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, (unsigned char *)unmasked_ikm_data,
      ikm->config.key_length);

  // Package the salt value in a blinded key, using an all-zero mask because
  // the salt is not actually secret.
  uint32_t salt_mask[kHkdfMaxSaltWords];
  memset(salt_mask, 0, salt_wordlen * sizeof(uint32_t));
  otcrypto_key_config_t salt_key_config = {
      .version = otcrypto_lib_version(),
      .key_mode = ikm->config.key_mode,
      .key_length = salt_bytelen,
      .hw_backed = kHardenedBoolFalse,
      .exportable = kHardenedBoolFalse,
      .security_level = ikm->config.security_level,
  };
  uint32_t salt_keyblob[keyblob_num_words(salt_key_config)];
  HARDENED_TRY(keyblob_from_key_and_mask(salt_aligned_data, salt_mask,
                                         salt_key_config, salt_keyblob));
  otcrypto_blinded_key_t salt_key = {
      .config = salt_key_config,
      .keyblob = salt_keyblob,
      .keyblob_length = sizeof(salt_keyblob),
  };
  salt_key.checksum = otcrypto_integrity_blinded_checksum(&salt_key);

  // Call HMAC(salt, IKM).
  HARDENED_TRY(otcrypto_hmac(&salt_key, &unmasked_ikm, tag));
  return OTCRYPTO_OK;
}

/**
 * Computes the PRK and writes it, masked, to the PRK key blob.
 *
 * Its cleanup guards wipe the tag and the mask before it returns. It is not
 * inlined, so that the caller checks its status after the wipes.
 *
 * @param ikm Blinded input key material.
 * @param unmasked_ikm_wordlen Length of one IKM share in 32-bit words.
 * @param salt_aligned_data Salt, zero-padded to whole words.
 * @param salt_bytelen Salt length in bytes.
 * @param salt_wordlen Salt length in 32-bit words.
 * @param digest_words Length of the hash digest in 32-bit words.
 * @param[out] prk Pseudo-random key whose key blob receives the result.
 * @return Result of the operation.
 */
OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t hkdf_extract_prk(
    const otcrypto_blinded_key_t *ikm, size_t unmasked_ikm_wordlen,
    const uint32_t *salt_aligned_data, size_t salt_bytelen, size_t salt_wordlen,
    size_t digest_words, otcrypto_blinded_key_t *prk) {
  uint32_t tag_data[kHmacMaxDigestWords]
      __attribute__((cleanup(key_block_shred)));
  uint32_t prk_mask[kHmacMaxDigestWords]
      __attribute__((cleanup(key_block_shred)));

  otcrypto_word32_buf_t tag =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, tag_data, digest_words);
  HARDENED_TRY(hkdf_extract_tag(ikm, unmasked_ikm_wordlen, salt_aligned_data,
                                salt_bytelen, salt_wordlen, &tag));

  // Mask the PRK
  hardened_memshred(prk_mask, digest_words);
  HARDENED_TRY(
      keyblob_from_key_and_mask(tag_data, prk_mask, prk->config, prk->keyblob));
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_hkdf_extract(const otcrypto_blinded_key_t *ikm,
                                        const otcrypto_const_byte_buf_t *salt,
                                        otcrypto_blinded_key_t *prk) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_HKDF_EXTRACT);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  // Check for null pointers.
  if (ikm == NULL || ikm->keyblob == NULL || prk == NULL ||
      prk->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
  if (salt == NULL || (salt->data == NULL && salt->len != 0)) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Check the private key checksum.
  if (launder32(otcrypto_integrity_blinded_key_check(ikm)) !=
      kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Ensure the key modes match.
  if (launder32(prk->config.key_mode) != launder32(ikm->config.key_mode)) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(prk->config.key_mode, ikm->config.key_mode);

  // Infer the digest size. This step also ensures that the key mode is
  // supported.
  size_t digest_words = 0;
  HARDENED_TRY(
      digest_num_words_from_key_mode(ikm->config.key_mode, &digest_words));

  HARDENED_TRY(keyblob_ensure_xor_masked(ikm->config));

  // Validate the PRK configuration.
  HARDENED_TRY(hkdf_check_prk(digest_words, prk));

  // Copy the salt into a 32-bit aligned buffer. If the salt is empty, replace
  // it with a string of `hashLen` zeroes as specified in RFC 5869.
  size_t salt_bytelen =
      (salt->len == 0) ? digest_words * sizeof(uint32_t) : salt->len;
  size_t salt_wordlen = ceil_div(salt_bytelen, sizeof(uint32_t));

  if (salt_wordlen > kHkdfMaxSaltWords) {
    // COVERAGE (MISSING) Oversized salt is not covered.
    return OTCRYPTO_BAD_ARGS;
  }
  uint32_t salt_aligned_data[kHkdfMaxSaltWords];
  memset(salt_aligned_data, 0, salt_wordlen * sizeof(uint32_t));
  if (salt->len > 0) {
    memcpy(salt_aligned_data, salt->data, salt->len);
  }

  // The extract stage uses `salt` as the key and the input key as the message.
  // We therefore need to unmask the key and package the salt in a blinded key
  // struct.
  size_t unmasked_ikm_wordlen = keyblob_share_num_words(ikm->config);
  if (unmasked_ikm_wordlen > kHkdfMaxIkmWords) {
    // COVERAGE (MISSING) Oversized IKM is not covered.
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_TRY(hkdf_extract_prk(ikm, unmasked_ikm_wordlen, salt_aligned_data,
                                salt_bytelen, salt_wordlen, digest_words, prk));

  prk->checksum = otcrypto_integrity_blinded_checksum(prk);
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

/**
 * Computes the HKDF-Expand blocks T(1), T(2), ... and writes them, masked, to
 * the derived key blob.
 *
 * Its cleanup guards wipe the HMAC context and the block buffers before it
 * returns. It is not inlined, so that the caller checks its status after the
 * wipes.
 *
 * @param prk Pseudo-random key.
 * @param info Context and application-specific information.
 * @param digest_words Length of the hash digest in 32-bit words.
 * @param num_iterations Number of blocks.
 * @param okm_wordlen Length of one derived key share in 32-bit words.
 * @param[out] okm Derived key whose key blob receives the result.
 * @return Result of the operation.
 */
OT_NOINLINE OT_WARN_UNUSED_RESULT static status_t hkdf_expand_blocks(
    const otcrypto_blinded_key_t *prk, const otcrypto_const_byte_buf_t *info,
    size_t digest_words, size_t num_iterations, size_t okm_wordlen,
    otcrypto_blinded_key_t *okm) {
  otcrypto_hmac_context_t ctx __attribute__((cleanup(hmac_ctx_shred)));

  // Arrays to hold T(i) and per-iteration intermediates.
  uint32_t prev_t[kHmacMaxDigestWords]
      __attribute__((cleanup(key_block_shred)));
  uint32_t tag_data[kHmacMaxDigestWords]
      __attribute__((cleanup(key_block_shred)));
  uint32_t mask_data[kHmacMaxDigestWords]
      __attribute__((cleanup(key_block_shred)));
  uint32_t share0_data[kHmacMaxDigestWords]
      __attribute__((cleanup(key_block_shred)));

  size_t words_written = 0;
  for (size_t i = 0; i < num_iterations; i++) {
    HARDENED_TRY(otcrypto_hmac_init(&ctx, prk));
    if (launder32(i) != 0) {
      otcrypto_const_byte_buf_t t_bytes =
          OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, (unsigned char *)prev_t,
                            digest_words * sizeof(uint32_t));
      HARDENED_TRY(otcrypto_hmac_update(&ctx, &t_bytes));
    }

    HARDENED_TRY(otcrypto_hmac_update(&ctx, info));

    uint8_t counter_val = (uint8_t)(i + 1);
    otcrypto_const_byte_buf_t counter_buf =
        OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, &counter_val, 1);
    HARDENED_TRY(otcrypto_hmac_update(&ctx, &counter_buf));

    otcrypto_word32_buf_t t_words =
        OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, tag_data, digest_words);
    HARDENED_TRY(otcrypto_hmac_final(&ctx, &t_words));

    memcpy(prev_t, tag_data, digest_words * sizeof(uint32_t));

    size_t words_to_copy = digest_words;
    if (words_written + digest_words > okm_wordlen) {
      words_to_copy = okm_wordlen - words_written;
    }

    hardened_memshred(mask_data, words_to_copy);

    HARDENED_TRY(hardened_xor(tag_data, mask_data, words_to_copy, share0_data));

    HARDENED_TRY(keyblob_write_shares(share0_data, mask_data, words_written,
                                      words_to_copy, okm->config,
                                      okm->keyblob));

    words_written += words_to_copy;
  }
  HARDENED_CHECK_EQ(words_written, okm_wordlen);
  HARDENED_CHECK_GT(words_written, 0);
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_hkdf_expand(const otcrypto_blinded_key_t *prk,
                                       const otcrypto_const_byte_buf_t *info,
                                       otcrypto_blinded_key_t *okm) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_HKDF_EXPAND);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (okm == NULL || okm->keyblob == NULL || prk == NULL ||
      prk->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
  if (info == NULL || (info->data == NULL && info->len != 0)) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Check the private key checksum.
  if (launder32(otcrypto_integrity_blinded_key_check(prk)) !=
      kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Infer the digest size.
  size_t digest_words = 0;
  HARDENED_TRY(
      digest_num_words_from_key_mode(prk->config.key_mode, &digest_words));

  // Check the PRK configuration.
  HARDENED_TRY(hkdf_check_prk(digest_words, prk));

  // Ensure that the derived key is a symmetric key masked with XOR and is not
  // supposed to be hardware-backed.
  HARDENED_TRY(keyblob_ensure_xor_masked(okm->config));

  // Check the keyblob length.
  size_t keyblob_bytelen = keyblob_num_words(okm->config) * sizeof(uint32_t);
  if (launder32(okm->keyblob_length) != keyblob_bytelen) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(okm->keyblob_length, keyblob_bytelen);

  // Check that the unmasked key length is not zero or too large for HKDF (see
  // RFC 5869, section 2.3).
  size_t okm_bytelen = okm->config.key_length;
  if (okm_bytelen == 0) {
    return OTCRYPTO_BAD_ARGS;
  }
  size_t okm_wordlen = ceil_div(okm_bytelen, sizeof(uint32_t));
  size_t num_iterations = ceil_div(okm_wordlen, digest_words);
  if (launder32(num_iterations) > 255) {
    // COVERAGE (FI CM) Redundant check; keyblob_ensure_xor_masked already
    // bounds okm->config.key_length so num_iterations <= 49.
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_LE(num_iterations, 255);

  // Repeatedly call HMAC to generate the derived key (see RFC 5869,
  // section 2.3).
  HARDENED_TRY(hkdf_expand_blocks(prk, info, digest_words, num_iterations,
                                  okm_wordlen, okm));

  // Manually compute and assign the checksum
  okm->checksum = otcrypto_integrity_blinded_checksum(okm);
  return otcrypto_eval_exit(OTCRYPTO_OK);
}
