// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_KEYBLOB_H_
#define OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_KEYBLOB_H_

#include "sw/device/lib/crypto/drivers/keymgr_dpe.h"
#include "sw/device/lib/crypto/impl/status.h"
#include "sw/device/lib/crypto/include/datatypes.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

enum {
  /**
   * Number of 32-bit words in a hardware-backed key's keyblob (1-word version
   * plus 8-word salt).
   */
  kKeyblobHwBackedWords = kKeymgrDPESaltNumWords + 1,
  /**
   * Number of bytes in a hardware-backed key's keyblob.
   */
  kKeyblobHwBackedBytes = kKeyblobHwBackedWords * sizeof(uint32_t),
  /**
   * Number of 32-bit words in a software-visible hardware-backed key's keyblob.
   * Must be large enough to hold both the incoming diversification handle
   * (`kKeyblobHwBackedWords`) and the outgoing software key shares.
   */
  kSwKeyblobHwBackedWords = 2 * kKeymgrDPEOutputShareNumWords,
  /**
   * Number of bytes in a software-visible hardware-backed key's keyblob.
   */
  kSwKeyblobHwBackedBytes = kSwKeyblobHwBackedWords * sizeof(uint32_t),
};

/**
 * Get the word-length of the full blinded keyblob for a given key length.
 *
 * @param config Key configuration.
 * @returns Word-length of the blinded keyblob.
 */
size_t keyblob_num_words(const otcrypto_key_config_t config);

/**
 * Get the word-length of a single key share for a given key length.
 *
 * For HMAC and TDES keys, this rounds `config.key_length` up to the next word.
 * For all other key types, `config.key_length` must be a multiple of 32-bit
 * words (and 256 bits for hardware-backed symmetric keys), otherwise 0 is
 * returned.
 *
 * @param config Key configuration.
 * @returns Word-length of one key share (or unblinded key), or 0 if invalid.
 */
size_t keyblob_share_num_words(const otcrypto_key_config_t config);

/**
 * Return pointers to the separate shares within the blinded key.
 *
 * Returns an error if the keyblob length does not match the expectations from
 * the key configuration.
 *
 * @param key Blinded key from which to extract shares.
 * @param[out] share0 Pointer to direct to the first share.
 * @param[out] share1 Pointer to direct to the second share.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
status_t keyblob_to_shares(const otcrypto_blinded_key_t *key, uint32_t **share0,
                           uint32_t **share1);

/**
 * Construct a blinded keyblob from the given shares.
 *
 * The size of each share should be at least `key_len` rounded up to the next
 * word (so if `key_len` is 10 bytes, each share should be 3 words or 12
 * bytes). The size of the destination buffer should be sufficient to fit
 * both shares; if `key_len` is 10 bytes, it must have 6 words, even though
 * 20 bytes would technically fit in 5. This is to preserve word-alignment of
 * the shares.
 *
 * @param share0 First share.
 * @param share1 Second share.
 * @param config Key configuration.
 * @param[out] keyblob Destination buffer.
 */
status_t keyblob_from_shares(const uint32_t *share0, const uint32_t *share1,
                             const otcrypto_key_config_t config,
                             uint32_t *keyblob);

/**
 * Write a chunk of shares into a blinded keyblob at a given word offset.
 *
 * Copies `num_words` words of `share0` and `share1` into the corresponding
 * share positions at `word_offset` within `keyblob`. Randomizes the target
 * keyblob slices before writing and verifies the written words.
 *
 * Returns `OTCRYPTO_BAD_ARGS` if `config.hw_backed` is not
 * `kHardenedBoolFalse`, `num_words` is zero, or `word_offset + num_words`
 * exceeds the share length implied by `config`.
 *
 * @param share0 First share chunk (`num_words` words).
 * @param share1 Second share chunk (`num_words` words).
 * @param word_offset Offset in 32-bit words within each share.
 * @param num_words Number of 32-bit words to write per share.
 * @param config Key configuration.
 * @param[out] keyblob Destination buffer.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
status_t keyblob_write_shares(const uint32_t *share0, const uint32_t *share1,
                              size_t word_offset, size_t num_words,
                              const otcrypto_key_config_t config,
                              uint32_t *keyblob);

/**
 * Construct key manager dpe diversification data from a raw keyblob.
 *
 * The keyblob must be at least `kKeyblobHwBackedWords` (9) 32-bit words long.
 * The first word is the version and subsequent 8 words are the salt. The key
 * mode is XORed into the last word of the salt
 * (`salt[kKeymgrDPESaltNumWords - 1]`) for domain separation across key modes
 * while preserving full 256-bit salt entropy.
 *
 * @param keyblob Pointer to the keyblob.
 * @param keymgr_dpe_src_slot Source DPE context for the key. Must be less than
 * `KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT`.
 * @param mode Key mode to XOR into the last salt word.
 * @param[out] diversification Destination key manager dpe diversification
 * struct.
 * @return OK, or `OTCRYPTO_BAD_ARGS` if `keymgr_dpe_src_slot` is out of range.
 */
OT_WARN_UNUSED_RESULT
status_t keyblob_buffer_to_keymgr_dpe_diversification(
    const uint32_t *keyblob, uint32_t keymgr_dpe_src_slot,
    otcrypto_key_mode_t mode, keymgr_dpe_diversification_t *diversification);

/**
 * Construct key manager dpe diversification data from a blinded key.
 *
 * The keyblob for a hardware-backed key must be `kKeyblobHwBackedBytes` (36
 * bytes) or `kSwKeyblobHwBackedBytes` long and populated by
 * `otcrypto_hw_backed_key`. `key->config.key_mode` is XORed into the last word
 * of the salt (`salt[kKeymgrDPESaltNumWords - 1]`) for domain separation across
 * key modes.
 *
 * If the key configuration states that the key is not hardware-backed, if the
 * keyblob is the wrong length, or if the source slot index is out of range,
 * this function will return an error.
 *
 * @param key Blinded key to use.
 * @param[out] diversification Destination key manager dpe diversification
 * struct.
 */
OT_WARN_UNUSED_RESULT
status_t keyblob_to_keymgr_dpe_diversification(
    const otcrypto_blinded_key_t *key,
    keymgr_dpe_diversification_t *diversification);

/**

 * Checks that the configuration represents a key masked with XOR.
 *
 * Returns false if the key is for an algorithm that uses a different masking
 * method (e.g. arithmetic masking for asymmetric crypto) or if the key is
 * hardware-backed.
 *
 * @param config Key configuration.
 * @return OK if `config` represents an XOR-masked key, BAD_ARGS otherwise.
 */
OT_WARN_UNUSED_RESULT
status_t keyblob_ensure_xor_masked(const otcrypto_key_config_t config);

/**
 * Construct a blinded keyblob from the given key and mask.
 *
 * The size of the key and mask should be `key_len` rounded up to the next
 * word (so if `key_len` is 10 bytes, each share should be 3 words or 12
 * bytes). The size of the destination buffer should be sufficient to fit
 * both shares; if `key_len` is 10 bytes, it must have 6 words, even though
 * 20 bytes would technically fit in 5. This is to preserve word-alignment of
 * the shares.
 *
 * Returns an error if called for an asymmetric key configuration; asymmetric
 * keys are likely to be masked with arithmetic rather than boolean (XOR)
 * schemes, and this function cannot be used for them.
 *
 * @param key Plaintext key.
 * @param mask Blinding value.
 * @param config Key configuration.
 * @param[out] keyblob Destination buffer.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
status_t keyblob_from_key_and_mask(const uint32_t *key, const uint32_t *mask,
                                   const otcrypto_key_config_t config,
                                   uint32_t *keyblob);

/**
 * Incorporate a fresh mask into the blinded key.
 *
 * Returns an error if called for an asymmetric key configuration; asymmetric
 * keys are likely to be masked with arithmetic rather than boolean (XOR)
 * schemes, and this function cannot be used for them.
 *
 * The entropy complex should be up and running when this function is called
 * because of its internal use of hardening primitives like `random_order`.
 *
 * @param key Blinded key to re-mask. Modified in-place.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
status_t keyblob_remask(otcrypto_blinded_key_t *key);

/**
 * Unmask and return the effective key from blinded key struct.
 *
 * This function should be used only for situations where the underlying
 * implementation does not support shared computations (e.g. HMAC HWIP).
 *
 * `key` must not be NULL and must be large enough to accommodate the unmasked
 * key. This function compares `unmasked_key_len` against the key length implied
 * by `key->config`. `unmasked_key_len` is the length of the unmasked key in
 * words.
 *
 * @param key The input blinded key.
 * @param unmasked_key_len The length of `unmasked_key` in words.
 * @param[out] unmasked_key The computed unmasked key.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
status_t keyblob_key_unmask(const otcrypto_blinded_key_t *key,
                            size_t unmasked_key_len, uint32_t *unmasked_key);

/**
 * Calls keymgr dpe to sideload key material into OTBN.
 *
 * This routine should only ever be called on hardware-backed keys.
 *
 * @param key Sideloaded key handle.
 * @return OK or error.
 */
OT_WARN_UNUSED_RESULT
status_t keyblob_sideload_key_otbn(const otcrypto_blinded_key_t *key);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_LIB_CRYPTO_IMPL_KEYBLOB_H_
