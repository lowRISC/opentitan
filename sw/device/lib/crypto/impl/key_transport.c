// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/include/key_transport.h"

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/crypto/drivers/aes.h"
#include "sw/device/lib/crypto/drivers/cryptolib_build_info.h"
#include "sw/device/lib/crypto/impl/aes_kwp/aes_kwp.h"
#include "sw/device/lib/crypto/impl/cmvp.h"
#include "sw/device/lib/crypto/impl/config_internal.h"
#include "sw/device/lib/crypto/impl/keyblob.h"
#include "sw/device/lib/crypto/impl/state.h"
#include "sw/device/lib/crypto/impl/status.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/drbg.h"
#include "sw/device/lib/crypto/include/integrity.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('k', 't', 'r')

otcrypto_status_t otcrypto_symmetric_keygen(
    const otcrypto_const_byte_buf_t *perso_string,
    otcrypto_blinded_key_t *key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_SYMMETRIC_KEYGEN);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (key == NULL || key->keyblob == NULL) {
    // COVERAGE (MISSING) We do not cover null inputs
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Ensure that the key lengths are >= 112 bits.
  if (key->config.key_length < 14) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Ensure that the key material is masked with XOR; this will fail on
  // hardware-backed or non-symmetric keys.
  HARDENED_TRY(keyblob_ensure_xor_masked(key->config));

  // Override the CMVP service indicator for non-approved symmetric key modes
  // (TDES and HMAC-SHA-1).
  if ((key->config.key_mode >> 16) == kOtcryptoKeyTypeTdes ||
      key->config.key_mode == kOtcryptoKeyModeHmacSha1) {
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
  }

  // Get pointers to the shares within the keyblob. Fails if the key length
  // doesn't match the mode.
  uint32_t *share0;
  uint32_t *share1;
  HARDENED_TRY(keyblob_to_shares(key, &share0, &share1));

  // Construct a buffer to direct the DRBG output into the keyblob.
  otcrypto_word32_buf_t keyblob_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_word32_buf_t, key->keyblob, keyblob_num_words(key->config));

  // Randomize the memory before writing the shares.
  hardened_memshred(keyblob_buf.data, keyblob_buf.len);

  // Construct an empty buffer for the "additional input" to the DRBG generate
  // function.
  otcrypto_const_byte_buf_t empty =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);

  // Generate both shares of the key in a single contiguous DRBG generate call.
  HARDENED_TRY(otcrypto_drbg_instantiate(perso_string));
  HARDENED_TRY(otcrypto_drbg_generate(&empty, &keyblob_buf));

  // Populate the checksum and return.
  key->checksum = otcrypto_integrity_blinded_checksum(key);
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_hw_backed_key(uint32_t version,
                                         const uint32_t salt[8],
                                         otcrypto_blinded_key_t *key) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (key == NULL || key->keyblob == NULL || salt == NULL) {
    // COVERAGE (MISSING) We do not cover null inputs
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  if ((key->keyblob_length != kKeyblobHwBackedBytes &&
       key->keyblob_length != kSwKeyblobHwBackedBytes) ||
      key->config.hw_backed != kHardenedBoolTrue) {
    // COVERAGE (MISSING) We do not cover bad length/hw_backed inputs
    return OTCRYPTO_BAD_ARGS;
  }

  // Get the key type from the top 16 bits of the full mode and ensure that it
  // is not RSA. All other key types are acceptable for hardware-backed keys.
  otcrypto_key_type_t key_type =
      (otcrypto_key_type_t)(key->config.key_mode >> 16);
  if (key_type == kOtcryptoKeyTypeRsa) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Store the diversification struct directly in the opaque keyblob buffer.
  static_assert(
      kSwKeyblobHwBackedBytes >= sizeof(keymgr_diversification_t),
      "SW HW-backed keyblob must fit the incoming diversification struct");
  keymgr_diversification_t diversification;
  memcpy(diversification.salt, salt, sizeof(diversification.salt));
  diversification.version = version;
  memset(key->keyblob, 0, key->keyblob_length);
  memcpy(key->keyblob, &diversification, sizeof(diversification));

  // Set the checksum.
  key->checksum = otcrypto_integrity_blinded_checksum(key);

  return eval_exit_non_service(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_hw_backed_keygen(hardened_bool_t attestation,
                                            otcrypto_blinded_key_t *key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_HW_BACKED_KEYGEN);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (key == NULL || key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  if (otcrypto_integrity_blinded_key_check(key) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }

  if (launder32(attestation) != kHardenedBoolTrue &&
      launder32(attestation) != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Ensure the allocated share size, keyblob length, and post-morph software
  // keyblob size fit within the key manager output buffer.
  size_t share_words = keyblob_share_num_words(key->config);
  if (launder32(share_words) != kKeymgrOutputShareNumWords ||
      launder32(key->keyblob_length) != kSwKeyblobHwBackedBytes) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(key->keyblob_length, kSwKeyblobHwBackedBytes);

  otcrypto_key_config_t morphed_cfg = key->config;
  morphed_cfg.hw_backed = kHardenedBoolFalse;
  size_t morphed_words = keyblob_num_words(morphed_cfg);
  if (morphed_words == 0 || morphed_words > kSwKeyblobHwBackedWords) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Extract the diversification data.
  keymgr_diversification_t diversification;
  HARDENED_TRY(keyblob_to_keymgr_diversification(key, &diversification));

  // Generate the key.
  keymgr_output_t output;
  HARDENED_TRY(keymgr_generate_key_sw(diversification, attestation, &output));

  // Morph the key into a software-backed key.
  key->config.hw_backed = kHardenedBoolFalse;

  // Extract pointers to the shares.
  uint32_t *share0;
  uint32_t *share1;
  HARDENED_TRY(keyblob_to_shares(key, &share0, &share1));

  // Preload the target key shares with randomness.
  hardened_memshred(share0, share_words);
  hardened_memshred(share1, share_words);

  HARDENED_TRY(hardened_memcpy(share0, output.share0, share_words));
  HARDENED_TRY(hardened_memcpy(share1, output.share1, share_words));

  // Wipe the sensitive key material.
  hardened_memshred(output.share0, kKeymgrOutputShareNumWords);
  hardened_memshred(output.share1, kKeymgrOutputShareNumWords);

  key->checksum = otcrypto_integrity_blinded_checksum(key);

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_wrapped_key_len(const otcrypto_key_config_t config,
                                           size_t *wrapped_num_words) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (wrapped_num_words == NULL) {
    // COVERAGE (MISSING) We do not cover null inputs
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  // Check that the total wrapped key length will fit in 32 bits.
  size_t config_num_words = sizeof(otcrypto_key_config_t) / sizeof(uint32_t);
  if (keyblob_num_words(config) > UINT32_MAX - config_num_words - 5) {
    // COVERAGE (SW ERR) Since config.key_length is a uint32_t,
    // keyblob_num_words(config) is at most 0xc0000001 and cannot exceed this
    // bound.
    return OTCRYPTO_BAD_ARGS;
  }

  // A wrapped key includes:
  //   - The full key configuration
  //   - The key checksum (32 bits)
  //   - The keyblob length (in words) as a 32-bit word
  //   - The keyblob
  *wrapped_num_words = config_num_words + 2 + keyblob_num_words(config);

  // We need to add 64 bits for the AES-KWP prefix.
  *wrapped_num_words += 2;

  // The number of words needs to be rounded up to the next multiple of 64 bits.
  if (*wrapped_num_words % 2 == 1) {
    *wrapped_num_words += 1;
  }

  return OTCRYPTO_OK;
}

/**
 * Extract an AES-KWP key encryption key from the blinded key struct.
 *
 * Also checks the key's integrity and mode.
 *
 * @param key_kek Blinded key encryption key.
 * @param[out] aes_key Destination AES key struct.
 * @return Result of the operation.
 */
static status_t aes_kwp_key_construct(const otcrypto_blinded_key_t *key_kek,
                                      aes_key_t *aes_key) {
  // Key integrity check.
  if (launder32(otcrypto_integrity_blinded_key_check(key_kek)) !=
      kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(otcrypto_integrity_blinded_key_check(key_kek),
                    kHardenedBoolTrue);

  // Check the key mode.
  if (launder32((uint32_t)key_kek->config.key_mode) != kOtcryptoKeyModeAesKwp) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(key_kek->config.key_mode, kOtcryptoKeyModeAesKwp);

  // Set the mode of the underlying AES key to ECB (since this is the
  // underlying block cipher mode for KWP).
  aes_key->mode = kAesCipherModeEcb;
  aes_key->sideload = key_kek->config.hw_backed;
  aes_key->key_len = keyblob_share_num_words(key_kek->config);

  if (key_kek->config.hw_backed == kHardenedBoolTrue) {
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
    // Call keymgr to sideload the key into AES.
    keymgr_diversification_t diversification;
    HARDENED_TRY(keyblob_to_keymgr_diversification(key_kek, &diversification));
    HARDENED_TRY(keymgr_generate_key_aes(diversification));
    aes_key->key_shares[0] = NULL;
    aes_key->key_shares[1] = NULL;
  } else if (key_kek->config.hw_backed == kHardenedBoolFalse) {
    // Get pointers to the individual shares.
    uint32_t *share0;
    uint32_t *share1;
    HARDENED_TRY(keyblob_to_shares(key_kek, &share0, &share1));
    aes_key->key_shares[0] = share0;
    aes_key->key_shares[1] = share1;
  } else {
    return OTCRYPTO_BAD_ARGS;
  }

  // Create the checksum of the key and store it in the key structure.
  aes_key->checksum = aes_key_integrity_checksum(aes_key);

  return OTCRYPTO_OK;
}

/**
 * Hardware cleanup guard.
 */
OT_USED static void hw_wipe_guard(uint32_t *dummy) {
  (void)dummy;
  OT_DISCARD(aes_clear().value);
  OT_DISCARD(keymgr_sideload_clear_aes().value);
}

/**
 * Checks that `hw_backed` is a valid hardened boolean and software-backed keys
 * have a non-zero share word count.
 */
static bool is_valid_keyblob_config(const otcrypto_key_config_t config) {
  if (config.hw_backed == kHardenedBoolTrue) {
    return true;
  }
  if (config.hw_backed == kHardenedBoolFalse) {
    return keyblob_share_num_words(config) != 0;
  }
  return false;
}

otcrypto_status_t otcrypto_key_wrap(const otcrypto_blinded_key_t *key_to_wrap,
                                    const otcrypto_blinded_key_t *key_kek,
                                    otcrypto_word32_buf_t *wrapped_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_KEY_WRAP);
#ifdef OTCRYPTO_DISABLE_AES_GCM
  OTCRYPTO_HEALTH_CHECK(kTestAesKwp256WrapBit);
  OTCRYPTO_HEALTH_CHECK(kTestAesKwp256UnwrapBit);
#else
  OTCRYPTO_HEALTH_CHECK(kTestAesEcb256DecryptBit);
  OTCRYPTO_HEALTH_CHECK(kTestAesGcm256EncryptBit);
  OTCRYPTO_HEALTH_CHECK(kTestAesGcm256DecryptBit);
#endif
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (key_to_wrap == NULL || key_to_wrap->keyblob == NULL || key_kek == NULL ||
      key_kek->keyblob == NULL || wrapped_key == NULL ||
      wrapped_key->data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Guarantees hw_wipe_guard() is called on exit.
  uint32_t hw_cleanup_guard __attribute__((cleanup(hw_wipe_guard))) = 1;
  barrier32(hw_cleanup_guard);

  // Check the integrity of the key material we are wrapping.
  if (launder32(otcrypto_integrity_blinded_key_check(key_to_wrap)) !=
      kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(otcrypto_integrity_blinded_key_check(key_to_wrap),
                    kHardenedBoolTrue);

  // Check the output buffer length and key configuration bounds.
  size_t exp_len;
  HARDENED_TRY(otcrypto_wrapped_key_len(key_to_wrap->config, &exp_len));
  if (exp_len > kOtcryptoWrappedKeyMaxWords || wrapped_key->len != exp_len ||
      !is_valid_keyblob_config(key_to_wrap->config)) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Check the integrity/lengths/mode of the key encryption key, and construct
  // an internal AES key.
  aes_key_t kek;
  HARDENED_TRY(aes_kwp_key_construct(key_kek, &kek));

  // Check the keyblob length.
  uint32_t keyblob_words = keyblob_num_words(key_to_wrap->config);
  if (key_to_wrap->keyblob_length != keyblob_words * sizeof(uint32_t)) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Check that the configuration is aligned.
  if (misalignment32_of((uintptr_t)&key_to_wrap->config) != 0) {
    // COVERAGE (SW ERR) Struct fields are naturally 32-bit aligned unless an
    // unaligned struct pointer is passed.
    return OTCRYPTO_BAD_ARGS;
  }

  // Create the plaintext by copying the key configuration, checksum, keyblob
  // length, and keyblob into a buffer.
  uint32_t config_words = sizeof(otcrypto_key_config_t) / sizeof(uint32_t);
  size_t plaintext_num_words = config_words + 2 + keyblob_words;
  uint32_t plaintext[plaintext_num_words];
  hardened_memshred(plaintext, ARRAYSIZE(plaintext));
  HARDENED_TRY(hardened_memcpy(plaintext, (uint32_t *)&key_to_wrap->config,
                               config_words));
  plaintext[config_words] = key_to_wrap->checksum;
  plaintext[config_words + 1] = keyblob_words;
  HARDENED_TRY(hardened_memcpy(plaintext + config_words + 2,
                               key_to_wrap->keyblob, keyblob_words));

  // Wrap the key.
  HARDENED_TRY(
      aes_kwp_wrap(kek, plaintext, sizeof(plaintext), wrapped_key->data));
  hardened_memshred(plaintext, ARRAYSIZE(plaintext));
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_key_unwrap(
    const otcrypto_const_word32_buf_t *wrapped_key,
    const otcrypto_blinded_key_t *key_kek, hardened_bool_t *success,
    otcrypto_blinded_key_t *unwrapped_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_KEY_UNWRAP);
#ifdef OTCRYPTO_DISABLE_AES_GCM
  OTCRYPTO_HEALTH_CHECK(kTestAesKwp256WrapBit);
  OTCRYPTO_HEALTH_CHECK(kTestAesKwp256UnwrapBit);
#else
  OTCRYPTO_HEALTH_CHECK(kTestAesEcb256DecryptBit);
  OTCRYPTO_HEALTH_CHECK(kTestAesGcm256EncryptBit);
  OTCRYPTO_HEALTH_CHECK(kTestAesGcm256DecryptBit);
#endif
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (wrapped_key == NULL || wrapped_key->data == NULL || key_kek == NULL ||
      key_kek->keyblob == NULL || success == NULL || unwrapped_key == NULL ||
      unwrapped_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  *success = kHardenedBoolFalse;

  // Guarantees hw_wipe_guard() is called on exit.
  uint32_t hw_cleanup_guard __attribute__((cleanup(hw_wipe_guard))) = 1;
  barrier32(hw_cleanup_guard);

  // Check the integrity/lengths/mode of the key encryption key, and construct
  // an internal AES key.
  aes_key_t kek;
  HARDENED_TRY(aes_kwp_key_construct(key_kek, &kek));

  // Check that the configuration is aligned.
  if (misalignment32_of((uintptr_t)&unwrapped_key->config) != 0) {
    // COVERAGE (SW ERR) Struct fields are naturally 32-bit aligned unless an
    // unaligned struct pointer is passed.
    return OTCRYPTO_BAD_ARGS;
  }

  // Sanitize the length of the key. Maximum bound is currently the size of a
  // RSA 4096 private key, and minimum bound includes the key configuration,
  // checksum, keyblob length, and 64-bit AES-KWP prefix.
  uint32_t config_words = sizeof(otcrypto_key_config_t) / sizeof(uint32_t);
  if (wrapped_key->len > kOtcryptoWrappedKeyMaxWords ||
      wrapped_key->len < config_words + 4) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Unwrap the key.
  uint32_t plaintext[wrapped_key->len];
  hardened_memshred(plaintext, ARRAYSIZE(plaintext));
  size_t plaintext_len;
  HARDENED_TRY(aes_kwp_unwrap(kek, wrapped_key->data,
                              wrapped_key->len * sizeof(uint32_t), success,
                              plaintext, &plaintext_len));

  if (launder32(*success) != kHardenedBoolTrue) {
    *success = kHardenedBoolFalse;
    hardened_memshred(plaintext, ARRAYSIZE(plaintext));
    return otcrypto_eval_exit(OTCRYPTO_OK);
  }
  HARDENED_CHECK_EQ(*success, kHardenedBoolTrue);

  // Set back to false while we check other conditions.
  *success = kHardenedBoolFalse;

  // Extract and validate the unwrapped key on a temporary struct before
  // mutating `unwrapped_key`.
  otcrypto_blinded_key_t candidate = {
      .keyblob = plaintext + config_words + 2,
      .checksum = plaintext[config_words],
  };
  HARDENED_TRY(
      hardened_memcpy((uint32_t *)&candidate.config, plaintext, config_words));

  uint32_t keyblob_words = plaintext[config_words + 1];
  size_t exp_wrapped_len;
  HARDENED_TRY(otcrypto_wrapped_key_len(candidate.config, &exp_wrapped_len));
  if (wrapped_key->len != exp_wrapped_len ||
      !is_valid_keyblob_config(candidate.config) ||
      keyblob_words != keyblob_num_words(candidate.config) ||
      plaintext_len != (config_words + 2 + keyblob_words) * sizeof(uint32_t)) {
    // COVERAGE (SW ERR) A valid wrapped key generated by otcrypto_key_wrap
    // always has a matching keyblob_words field, wrapped length, and
    // authenticated plaintext length.
    hardened_memshred(plaintext, ARRAYSIZE(plaintext));
    return otcrypto_eval_exit(OTCRYPTO_OK);
  }

  if (unwrapped_key->keyblob_length < keyblob_words * sizeof(uint32_t)) {
    hardened_memshred(plaintext, ARRAYSIZE(plaintext));
    return OTCRYPTO_BAD_ARGS;
  }
  candidate.keyblob_length = keyblob_words * sizeof(uint32_t);

  // Check the integrity of the key material before copying to `unwrapped_key`.
  if (launder32(otcrypto_integrity_blinded_key_check(&candidate)) !=
      kHardenedBoolTrue) {
    hardened_memshred(plaintext, ARRAYSIZE(plaintext));
    return otcrypto_eval_exit(OTCRYPTO_OK);
  }

  HARDENED_TRY(hardened_memcpy((uint32_t *)&unwrapped_key->config,
                               (uint32_t *)&candidate.config, config_words));
  unwrapped_key->checksum = candidate.checksum;
  unwrapped_key->keyblob_length = candidate.keyblob_length;
  HARDENED_TRY(hardened_memcpy(unwrapped_key->keyblob, candidate.keyblob,
                               keyblob_words));
  hardened_memshred(plaintext, ARRAYSIZE(plaintext));

  // Re-verify the integrity of the key material copied into `unwrapped_key`.
  *success = otcrypto_integrity_blinded_key_check(unwrapped_key);
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_import_blinded_key(
    const otcrypto_const_word32_buf_t *key_share0,
    const otcrypto_const_word32_buf_t *key_share1,
    otcrypto_blinded_key_t *blinded_key) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (blinded_key == NULL || blinded_key->keyblob == NULL ||
      key_share0 == NULL || key_share0->data == NULL || key_share1 == NULL ||
      key_share1->data == NULL) {
    // COVERAGE (MISSING) We do not cover null inputs
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Ensure the key is symmetric and not hardware-backed.
  HARDENED_TRY(keyblob_ensure_xor_masked(blinded_key->config));

  // Check the lengths of the shares.
  size_t share_words = launder32(keyblob_share_num_words(blinded_key->config));
  if (launder32(key_share0->len) != share_words ||
      launder32(key_share1->len) != share_words) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(key_share0->len,
                    keyblob_share_num_words(blinded_key->config));
  HARDENED_CHECK_EQ(key_share1->len,
                    keyblob_share_num_words(blinded_key->config));

  // Check the length of the keyblob.
  size_t keyblob_words = launder32(keyblob_num_words(blinded_key->config));
  if ((blinded_key->keyblob_length % sizeof(uint32_t) != 0) ||
      (blinded_key->keyblob_length / sizeof(uint32_t) != keyblob_words)) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(blinded_key->keyblob_length,
                    keyblob_words * sizeof(uint32_t));

  // Construct the blinded key.
  HARDENED_TRY(keyblob_from_shares(key_share0->data, key_share1->data,
                                   blinded_key->config, blinded_key->keyblob));
  blinded_key->checksum = otcrypto_integrity_blinded_checksum(blinded_key);
  return eval_exit_non_service(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_export_blinded_key(
    const otcrypto_blinded_key_t *blinded_key,
    otcrypto_word32_buf_t *key_share0, otcrypto_word32_buf_t *key_share1) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (blinded_key == NULL || blinded_key->keyblob == NULL ||
      key_share0 == NULL || key_share0->data == NULL || key_share1 == NULL ||
      key_share1->data == NULL) {
    // COVERAGE (MISSING) We do not cover null inputs
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Check key integrity.
  if (launder32(otcrypto_integrity_blinded_key_check(blinded_key)) !=
      kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(otcrypto_integrity_blinded_key_check(blinded_key),
                    kHardenedBoolTrue);

  // Ensure the key is symmetric and not hardware-backed.
  HARDENED_TRY(keyblob_ensure_xor_masked(blinded_key->config));

  // Check that key is exportable.
  if (launder32(blinded_key->config.exportable) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(blinded_key->config.exportable, kHardenedBoolTrue);

  // Check the lengths of the shares.
  size_t share_words = launder32(keyblob_share_num_words(blinded_key->config));
  if (launder32(key_share0->len) != share_words ||
      launder32(key_share1->len) != share_words) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(key_share0->len,
                    keyblob_share_num_words(blinded_key->config));
  HARDENED_CHECK_EQ(key_share1->len,
                    keyblob_share_num_words(blinded_key->config));

  // Randomize the destination buffers.
  hardened_memshred(key_share0->data, key_share0->len);
  hardened_memshred(key_share1->data, key_share1->len);

  // Check the length of the keyblob.
  size_t keyblob_words = launder32(keyblob_num_words(blinded_key->config));
  if ((blinded_key->keyblob_length % sizeof(uint32_t) != 0) ||
      (blinded_key->keyblob_length / sizeof(uint32_t) != keyblob_words)) {
    // COVERAGE (MISSING) We do not cover bad keyblob length inputs
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(blinded_key->keyblob_length,
                    keyblob_words * sizeof(uint32_t));

  // Get pointers to the internal shares and copy them into output buffers.
  uint32_t *keyblob_share0;
  uint32_t *keyblob_share1;
  HARDENED_TRY(
      keyblob_to_shares(blinded_key, &keyblob_share0, &keyblob_share1));
  HARDENED_TRY(
      hardened_memcpy(key_share0->data, keyblob_share0, key_share0->len));
  HARDENED_TRY(
      hardened_memcpy(key_share1->data, keyblob_share1, key_share1->len));
  return eval_exit_non_service(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_blinded_key_migrate(
    const otcrypto_blinded_key_t *old_key, otcrypto_blinded_key_t *new_key) {
  (void)new_key;
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (old_key == NULL || old_key->keyblob == NULL || new_key == NULL ||
      new_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  if (launder32((uint32_t)old_key->config.version) !=
      (uint32_t)kCryptoLibVersion) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(old_key->config.version, kCryptoLibVersion);

  if (launder32(old_key->config.hw_backed) != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(old_key->config.hw_backed, kHardenedBoolFalse);

  return eval_exit_non_service(OTCRYPTO_OK);
}
