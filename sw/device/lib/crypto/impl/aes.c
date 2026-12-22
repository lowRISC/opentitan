// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/include/aes.h"

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/math.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/crypto/drivers/aes.h"
#include "sw/device/lib/crypto/drivers/keymgr.h"
#include "sw/device/lib/crypto/impl/cmvp.h"
#include "sw/device/lib/crypto/impl/keyblob.h"
#include "sw/device/lib/crypto/impl/state.h"
#include "sw/device/lib/crypto/impl/status.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('a', 'e', 's')

// Check that cipher mode enum from AES driver matches the one from the
// top-level API.
OT_ASSERT_ENUM_VALUE(kAesCipherModeEcb, (uint32_t)kOtcryptoAesModeEcb);
OT_ASSERT_ENUM_VALUE(kAesCipherModeCbc, (uint32_t)kOtcryptoAesModeCbc);
OT_ASSERT_ENUM_VALUE(kAesCipherModeCfb, (uint32_t)kOtcryptoAesModeCfb);
OT_ASSERT_ENUM_VALUE(kAesCipherModeOfb, (uint32_t)kOtcryptoAesModeOfb);
OT_ASSERT_ENUM_VALUE(kAesCipherModeCtr, (uint32_t)kOtcryptoAesModeCtr);

/**
 * Extract an AES key from the blinded key struct.
 *
 * Also performs integrity, mode, and null-pointer checks on the key. This
 * function is only for basic AES modes; do not use for AES-GCM or AES-KWP keys
 * since they will fail the mode check.
 *
 * Re-masks the key after checking its integrity. The caller should ensure the
 * entropy complex is up before calling this function.
 *
 * @param blinded_key Blinded key struct.
 * @param aes_mode Block cipher mode.
 * @param[out] aes_key Destination AES key struct.
 * @return Result of the operation.
 */
static status_t aes_key_construct(otcrypto_blinded_key_t *blinded_key,
                                  const otcrypto_aes_mode_t aes_mode,
                                  aes_key_t *aes_key) {
  // Key integrity check.
  if (otcrypto_integrity_blinded_key_check(blinded_key) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }

  if (blinded_key->config.hw_backed == kHardenedBoolTrue) {
    OTCRYPTO_CMVP_OVERRIDE_NOT_APPROVED();
    // Call keymgr to sideload the key into AES.
    keymgr_diversification_t diversification;
    HARDENED_TRY(
        keyblob_to_keymgr_diversification(blinded_key, &diversification));
    HARDENED_TRY(keymgr_generate_key_aes(diversification));
    aes_key->key_shares[0] = NULL;
    aes_key->key_shares[1] = NULL;
  } else if (blinded_key->config.hw_backed == kHardenedBoolFalse) {
    // Remask the key.
    HARDENED_TRY(keyblob_remask(blinded_key));

    // Get pointers to the individual shares.
    uint32_t *share0;
    uint32_t *share1;
    HARDENED_TRY(keyblob_to_shares(blinded_key, &share0, &share1));
    aes_key->key_shares[0] = share0;
    aes_key->key_shares[1] = share1;
  } else {
    // COVERAGE (MISSING) Invalid hw_backed boolean value is not covered.
    return OTCRYPTO_BAD_ARGS;
  }
  aes_key->sideload = blinded_key->config.hw_backed;

  // Set the block cipher mode based on the key mode.
  otcrypto_key_mode_t blinded_key_mode_used = launder32(0);
  switch (blinded_key->config.key_mode) {
    case kOtcryptoKeyModeAesEcb:
      aes_key->mode = kAesCipherModeEcb;
      blinded_key_mode_used =
          launder32(blinded_key_mode_used) | kOtcryptoKeyModeAesEcb;
      break;
    case kOtcryptoKeyModeAesCbc:
      aes_key->mode = launder32(kAesCipherModeCbc);
      blinded_key_mode_used =
          launder32(blinded_key_mode_used) | kOtcryptoKeyModeAesCbc;
      break;
    case kOtcryptoKeyModeAesCfb:
      aes_key->mode = launder32(kAesCipherModeCfb);
      blinded_key_mode_used =
          launder32(blinded_key_mode_used) | kOtcryptoKeyModeAesCfb;
      break;
    case kOtcryptoKeyModeAesOfb:
      aes_key->mode = launder32(kAesCipherModeOfb);
      blinded_key_mode_used =
          launder32(blinded_key_mode_used) | kOtcryptoKeyModeAesOfb;
      break;
    case kOtcryptoKeyModeAesCtr:
      aes_key->mode = launder32(kAesCipherModeCtr);
      blinded_key_mode_used =
          launder32(blinded_key_mode_used) | kOtcryptoKeyModeAesCtr;
      break;
    default:
      // COVERAGE (MISSING) Non-AES key mode input is not covered.
      return OTCRYPTO_BAD_ARGS;
  }
  // Check if we landed in the correct case statement. Use ORs for this to
  // avoid that multiple cases were executed.
  HARDENED_CHECK_EQ(launder32(blinded_key_mode_used),
                    blinded_key->config.key_mode);

  // Check that the key mode matches the requested block cipher mode.
  if (memcmp(&aes_key->mode, &aes_mode, sizeof(aes_key->mode)) != 0) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(aes_key->mode, aes_mode);

  // Set the AES key length (in words).
  aes_key->key_len = keyblob_share_num_words(blinded_key->config);

  // Create the checksum of the key and store it in the key structure.
  aes_key->checksum = aes_key_integrity_checksum(aes_key);

  // Second integrity check of the key we got passed into the cryptolib.
  // This check is placed here to catch any corruptions that might have
  // happen after the first check when assembling the `aes_key`.
  HARDENED_CHECK_EQ(
      launder32(otcrypto_integrity_blinded_key_check(blinded_key)),
      kHardenedBoolTrue);

  return OTCRYPTO_OK;
}

/**
 * Applies the specified mode of AES padding to the block.
 *
 * Modifies only positions on and after index `last_block_len` in the
 * `padded_block`; real input may be written to the initial locations either
 * before or after calling this function.
 *
 * @param padding_mode Padding mode.
 * @param partial_data_len Length of real input in this block (may be 0).
 * @param[out] padded_block Destination padded block.
 * @return Result of the operation.
 */
static status_t aes_padding_apply(otcrypto_aes_padding_t padding_mode,
                                  const size_t partial_data_len,
                                  aes_block_t *block) {
  // Get a byte-sized pointer to the padding start point within the block's
  // data buffer.
  char *padding = ((char *)block->data) + partial_data_len;

  // Pad a full block if the last block is full, otherwise just fill the last
  // block.
  size_t padding_len = kAesBlockNumBytes - partial_data_len;
  otcrypto_aes_padding_t padding_written = launder32(0);
  switch (launder32(padding_mode)) {
    case kOtcryptoAesPaddingPkcs7:
      // Pads with value same as the number of padding bytes.
      memset(padding, (uint8_t)padding_len, padding_len);
      padding_written = launder32(padding_written) | kOtcryptoAesPaddingPkcs7;
      break;
    case kOtcryptoAesPaddingIso9797M2:
      // Pads with 0x80 (0b10000000), followed by zero bytes.
      memset(padding, 0x0, padding_len);
      padding[0] = 0x80;
      padding_written =
          launder32(padding_written) | kOtcryptoAesPaddingIso9797M2;
      break;
    case kOtcryptoAesPaddingNull:
      // Zero-pad the remaining bytes (used for partial final blocks in CTR
      // mode).
      HARDENED_CHECK_NE(launder32(partial_data_len), 0);
      memset(padding, 0x0, padding_len);
      padding_written = launder32(padding_written) | kOtcryptoAesPaddingNull;
      break;
    default:
      // Unrecognized padding mode.
      // COVERAGE (SW ERR) This is an internal routine which is given correct
      // inputs
      return OTCRYPTO_BAD_ARGS;
  }
  // Check if we landed in the correct case statement. Use ORs for this to
  // avoid that multiple cases were executed.
  HARDENED_CHECK_EQ(launder32(padding_written), padding_mode);

  return OTCRYPTO_OK;
}

/**
 * Return the number of blocks for the input and padding mode.
 *
 * @param plaintext_len Length of plaintext in bytes.
 * @param padding Padding mode.
 * @returns Number of AES blocks required.
 */
static status_t num_padded_blocks_get(size_t plaintext_len,
                                      otcrypto_aes_padding_t padding,
                                      size_t *num_blocks) {
  size_t num_full_blocks = plaintext_len / kAesBlockNumBytes;

  otcrypto_aes_padding_t padding_used = launder32(0);
  switch (launder32(padding)) {
    case kOtcryptoAesPaddingPkcs7:
      // For non-null padding modes, we append a full block of padding if the
      // last block is full, so the value is always <full blocks> + 1.
      if (plaintext_len > UINT32_MAX - kAesBlockNumBytes) {
        return OTCRYPTO_BAD_ARGS;
      }
      *num_blocks = num_full_blocks + 1;
      padding_used = launder32(padding_used) | kOtcryptoAesPaddingPkcs7;
      break;
    case kOtcryptoAesPaddingIso9797M2:
      // For non-null padding modes, we append a full block of padding if the
      // last block is full, so the value is always <full blocks> + 1.
      if (plaintext_len > UINT32_MAX - kAesBlockNumBytes) {
        return OTCRYPTO_BAD_ARGS;
      }
      *num_blocks = num_full_blocks + 1;
      padding_used = launder32(padding_used) | kOtcryptoAesPaddingIso9797M2;
      break;
    case kOtcryptoAesPaddingNull:
      // If no padding mode is given, the last block must be full.
      if (num_full_blocks * kAesBlockNumBytes != plaintext_len) {
        return OTCRYPTO_BAD_ARGS;
      }
      *num_blocks = num_full_blocks;
      padding_used = launder32(padding_used) | kOtcryptoAesPaddingNull;
      break;
    default:
      return OTCRYPTO_BAD_ARGS;
  }
  // Check if we landed in the correct case statement. Use ORs for this to
  // avoid that multiple cases were executed.
  HARDENED_CHECK_EQ(launder32(padding_used), padding);

  return OTCRYPTO_OK;
}

/**
 * Return the block at index i for the given input and padding mode.
 *
 * Uses hardening primitives internally that consume entropy; check the entropy
 * complex is up before calling.
 *
 * @param input Input data buffer.
 * @param padding Padding mode.
 * @param index Block index.
 * @param[out] AES block at `index`.
 * @param input_len Length of cipher input in bytes.
 * @param padding Padding mode.
 * @returns Number of AES blocks required.
 */
OT_ALWAYS_INLINE
static status_t get_block(const otcrypto_const_byte_buf_t *input,
                          otcrypto_aes_padding_t padding, size_t index,
                          aes_block_t *block) {
  size_t num_full_blocks = input->len / kAesBlockNumBytes;
  HARDENED_CHECK_EQ(num_full_blocks, launder32(input->len) / kAesBlockNumBytes);

  // The index should never be more than `num_full_blocks` + 1, even including
  // padding.
  HARDENED_CHECK_LE(index, num_full_blocks + 1);

  // Randomize the destination buffer.
  hardened_memshred(block->data, ARRAYSIZE(block->data));

  if (launderw(index) < launderw(num_full_blocks)) {
    HARDENED_CHECK_LT(index, num_full_blocks);
    // No need to worry about padding, just copy the data into the output
    // block.
    // Byte buffers passed as input may not be word-aligned, so we cannot
    // use `hardened_memcpy`.
    // Hence, use `randomized_bytecopy` instead.
    HARDENED_TRY(randomized_bytecopy(block->data,
                                     &input->data[index * kAesBlockNumBytes],
                                     kAesBlockNumBytes));

    // Verify that the plaintext block was copied correctly.
    HARDENED_CHECK_EQ(
        consttime_memeq_byte(block->data,
                             &input->data[launderw(index) * kAesBlockNumBytes],
                             kAesBlockNumBytes),
        kHardenedBoolTrue);

    // Verify input buffer
    HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(input));
    return OTCRYPTO_OK;
  }
  HARDENED_CHECK_GE(index, num_full_blocks);

  // If we get here, this block is the one with padding. It may be a partial
  // block or an empty block that will be entirely filled with padded bytes.
  size_t partial_data_len = input->len % kAesBlockNumBytes;
  HARDENED_TRY(randomized_bytecopy(
      block->data, &input->data[index * kAesBlockNumBytes], partial_data_len));
  HARDENED_CHECK_EQ(
      consttime_memeq_byte(block->data,
                           &input->data[launderw(index) * kAesBlockNumBytes],
                           partial_data_len),
      kHardenedBoolTrue);

  // Apply padding.
  HARDENED_TRY(aes_padding_apply(padding, partial_data_len, block));

  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(input));

  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_aes_padded_plaintext_length(
    size_t plaintext_len, otcrypto_aes_padding_t aes_padding,
    size_t *padded_len) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (padded_len == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  size_t padded_nblocks;
  HARDENED_TRY(
      num_padded_blocks_get(plaintext_len, aes_padding, &padded_nblocks));
  *padded_len = padded_nblocks * kAesBlockNumBytes;
  return OTCRYPTO_OK;
}

/**
 * Hardware cleanup guard.
 */
OT_USED static void hw_wipe_guard(uint32_t *dummy) {
  (void)dummy;
  (void)aes_clear();
  (void)keymgr_sideload_clear_aes();
}

/**
 * Performs the AES operation.
 *
 * @param key Pointer to the blinded key struct with key shares.
 * @param iv Initialization vector, used for CBC, CFB, OFB, CTR modes. May be
 *           NULL if mode is ECB.
 * @param aes_mode Required AES mode of operation.
 * @param aes_operation Required AES operation (encrypt or decrypt).
 * @param cipher_input Input data to be ciphered.
 * @param aes_padding Padding scheme to be used for the data.
 * @param[out] cipher_output Output data after cipher operation.
 * @return The result of the cipher operation.
 */
static inline void block_words_add(aes_block_t *checksum,
                                   const aes_block_t *block) {
  checksum->data[0] += block->data[0];
  checksum->data[1] += block->data[1];
  checksum->data[2] += block->data[2];
  checksum->data[3] += block->data[3];
}

/**
 * Performs the AES operation.
 *
 * @param key Pointer to the blinded key struct with key shares.
 * @param iv Initialization vector, used for CBC, CFB, OFB, CTR modes. May be
 *           NULL if mode is ECB.
 * @param aes_mode Required AES mode of operation.
 * @param aes_operation Required AES operation (encrypt or decrypt).
 * @param cipher_input Input data to be ciphered.
 * @param aes_padding Padding scheme to be used for the data.
 * @param[out] cipher_output Output data after cipher operation. May be NULL.
 * @param[in,out] checksum Checksum accumulator.
 * @return The result of the cipher operation.
 */
static otcrypto_status_t otcrypto_aes_impl(
    otcrypto_blinded_key_t *key, otcrypto_word32_buf_t *iv,
    otcrypto_aes_mode_t aes_mode, otcrypto_aes_operation_t aes_operation,
    const otcrypto_const_byte_buf_t *cipher_input,
    otcrypto_aes_padding_t aes_padding, otcrypto_byte_buf_t *cipher_output,
    aes_block_t *checksum) {
  // Guarantees hw_wipe_guard() is called on exit.
  uint32_t hw_cleanup_guard __attribute__((cleanup(hw_wipe_guard))) = 1;
  barrier32(hw_cleanup_guard);

  // Calculate the number of blocks for the input, including the padding for
  // encryption.
  if (aes_operation != kOtcryptoAesOperationEncrypt &&
      aes_operation != kOtcryptoAesOperationDecrypt) {
    return OTCRYPTO_BAD_ARGS;
  }

  bool ctr_stream = (launder32(aes_mode) == kOtcryptoAesModeCtr &&
                     launder32(aes_padding) == kOtcryptoAesPaddingNull);
  size_t input_nblocks = 0;
  if (ctr_stream) {
    if (cipher_input->len > UINT32_MAX - (kAesBlockNumBytes - 1)) {
      return OTCRYPTO_BAD_ARGS;
    }
    input_nblocks = ceil_div(cipher_input->len, kAesBlockNumBytes);
  } else if (aes_operation == kOtcryptoAesOperationEncrypt) {
    HARDENED_TRY(
        num_padded_blocks_get(cipher_input->len, aes_padding, &input_nblocks));
  } else if (aes_operation == kOtcryptoAesOperationDecrypt) {
    if (launder32(aes_padding) != kOtcryptoAesPaddingPkcs7 &&
        launder32(aes_padding) != kOtcryptoAesPaddingIso9797M2 &&
        launder32(aes_padding) != kOtcryptoAesPaddingNull) {
      return OTCRYPTO_BAD_ARGS;
    }
    // If the operation is decryption, the input length must be divisible by
    // the block size.
    if (launder32(cipher_input->len) % kAesBlockNumBytes != 0) {
      return OTCRYPTO_BAD_ARGS;
    }
    HARDENED_CHECK_EQ(cipher_input->len % kAesBlockNumBytes, 0);
    input_nblocks = cipher_input->len / kAesBlockNumBytes;
  }

  // Check input/output lengths.
  size_t exp_output_len =
      ctr_stream ? cipher_input->len : input_nblocks * kAesBlockNumBytes;
  if (cipher_output != NULL) {
    if (launderw(cipher_output->len) != launderw(exp_output_len)) {
      return OTCRYPTO_BAD_ARGS;
    }
    HARDENED_CHECK_EQ(cipher_output->len, exp_output_len);
  }

  // Construct the IV and check its length. ECB mode will ignore the IV, so in
  // this case it is left uninitialized.
  aes_block_t aes_iv;
  if (launder32(aes_mode) == kOtcryptoAesModeEcb) {
    HARDENED_CHECK_EQ(aes_mode, kOtcryptoAesModeEcb);
  } else {
    HARDENED_CHECK_NE(launder32(aes_mode), kOtcryptoAesModeEcb);

    // The IV must be exactly one block long.
    if (launder32(iv->len) != kAesBlockNumWords) {
      return OTCRYPTO_BAD_ARGS;
    }
    HARDENED_CHECK_EQ(iv->len, kAesBlockNumWords);
    HARDENED_TRY(hardened_memcpy(aes_iv.data, iv->data, kAesBlockNumWords));
  }

  // Parse the AES key.
  aes_key_t aes_key;
  HARDENED_TRY(aes_key_construct(key, aes_mode, &aes_key));

  if (launder32(input_nblocks) == 0) {
    HARDENED_CHECK_EQ(input_nblocks, 0);
    return OTCRYPTO_OK;
  }

  // Start the operation (encryption or decryption).
  otcrypto_aes_operation_t aes_operation_started = launder32(0);
  switch (aes_operation) {
    case kOtcryptoAesOperationEncrypt:
      HARDENED_TRY(aes_encrypt_begin(aes_key, &aes_iv));
      aes_operation_started =
          launder32(aes_operation_started) | kOtcryptoAesOperationEncrypt;
      break;
    case kOtcryptoAesOperationDecrypt:
      HARDENED_TRY(aes_decrypt_begin(aes_key, &aes_iv));
      aes_operation_started =
          launder32(aes_operation_started) | kOtcryptoAesOperationDecrypt;
      break;
    default:
      // COVERAGE (MISSING) The default bad argument input is not covered.
      return OTCRYPTO_BAD_ARGS;
  }
  // Check if we landed in the correct case statement. Use ORs for this to
  // avoid that multiple cases were executed.
  HARDENED_CHECK_EQ(launder32(aes_operation_started), aes_operation);

  // Perform the cipher operation for all full blocks. The input and output are
  // offset by `block_offset` number of blocks, where `block_offset` can be 1
  // or 2. So if unrolled, these loops would look like:
  //
  // - block_offset == 1
  //   aes_update(NULL, input[0]);
  //   aes_update(output[0], input[1]);
  //   aes_update(output[1], input[2]);
  //   aes_update(output[2], NULL);
  //
  // - block_offset == 2
  //   aes_update(NULL, input[0]);
  //   aes_update(NULL, input[1]);
  //   aes_update(output[0], input[2]); // The HW is processing input[1].
  //   aes_update(output[1], input[3]); // The HW is processing input[2].
  //   aes_update(output[2], NULL);
  //   aes_update(output[3], NULL);
  //
  // Using a `block_offset` of 2 allows having 3 blocks in flight which is
  // beneficial from a hardening and performance point of view:
  // - Software retrieves Block x-1 from the data output registers.
  // - Hardware processes Block x.
  // - Software provides  Block x+1 via the data input registers.
  //
  // See the AES driver for details.
  const size_t block_offset = input_nblocks >= 3 ? 2 : 1;
  aes_block_t block_in;
  aes_block_t block_out;
  size_t i;

  aes_block_t local_checksum = *checksum;

  // Provide the first `block_offset` number of input blocks and call the AES
  // cipher.
  for (i = 0; launder32(i) < block_offset; ++i) {
    HARDENED_TRY(get_block(cipher_input, aes_padding, i, &block_in));
    block_words_add(&local_checksum, &block_in);
    HARDENED_TRY(aes_update(/*dest=*/NULL, &block_in));
  }
  // Check that the loop ran for the correct number of iterations.
  HARDENED_CHECK_EQ(i, block_offset);

  // Call the AES cipher while providing new input and copying data to the
  // output buffer.
  for (i = block_offset; launder32(i) < input_nblocks; ++i) {
    HARDENED_TRY(get_block(cipher_input, aes_padding, i, &block_in));
    block_words_add(&local_checksum, &block_in);
    hardened_memshred(block_out.data, ARRAYSIZE(block_out.data));
    HARDENED_TRY(aes_update(&block_out, &block_in));
    block_words_add(&local_checksum, &block_out);
    if (launderw((uintptr_t)cipher_output) != 0) {
      // Byte buffers passed as input may not be word-aligned, so we cannot
      // use `hardened_memcpy`.
      // Hence, use `randomized_bytecopy` instead.
      HARDENED_TRY(randomized_bytecopy(
          &cipher_output->data[(i - block_offset) * kAesBlockNumBytes],
          block_out.data, kAesBlockNumBytes));
    } else {
      // COVERAGE (MISSING) Multi-block redundant execution (>2 blocks with
      // medium/high security level) is not covered.
      HARDENED_CHECK_EQ(cipher_output, NULL);
    }
  }
  // Check that the loop ran for the correct number of iterations.
  HARDENED_CHECK_EQ(i, input_nblocks);

  // Retrieve the output from the final `block_offset` blocks (providing no
  // input).
  for (i = block_offset; launderw(i) > 0; --i) {
    HARDENED_TRY(aes_update(&block_out, /*src=*/NULL));
    size_t out_blk_idx = input_nblocks - i;
    size_t out_blk_bytelen = kAesBlockNumBytes;
    if (ctr_stream &&
        (out_blk_idx + 1) * kAesBlockNumBytes > cipher_input->len) {
      out_blk_bytelen = cipher_input->len - out_blk_idx * kAesBlockNumBytes;
      memset(((uint8_t *)block_out.data) + out_blk_bytelen, 0,
             kAesBlockNumBytes - out_blk_bytelen);
    }
    block_words_add(&local_checksum, &block_out);
    if (launderw((uintptr_t)cipher_output) != 0) {
      // Byte buffers passed as input may not be word-aligned, so we cannot
      // use `hardened_memcpy`.
      // Hence, use `randomized_bytecopy` instead.
      HARDENED_TRY(randomized_bytecopy(
          &cipher_output->data[out_blk_idx * kAesBlockNumBytes], block_out.data,
          out_blk_bytelen));
    } else {
      HARDENED_CHECK_EQ(cipher_output, NULL);
    }
  }
  // Check that the loop ran for the correct number of iterations.
  HARDENED_CHECK_EQ(i, 0);
  HARDENED_CHECK_NE(launderw((uintptr_t)cipher_input),
                    (uintptr_t)cipher_output);

  *checksum = local_checksum;

  // Verify the CTRL and CTRL_AUX registers.

  // Since this is a checking mechanism itself, we do not add extra redundancy
  // to the if loop.
  hardened_bool_t encrypt = kHardenedBoolTrue;
  if (aes_operation == kOtcryptoAesOperationDecrypt)
    encrypt = kHardenedBoolFalse;
  HARDENED_TRY(aes_verify_ctrl_reg(aes_key, encrypt));
  HARDENED_TRY(aes_verify_ctrl_aux_reg());

  // Deinitialize the AES block and update the IV (in ECB mode, skip the IV).
  if (aes_mode == kOtcryptoAesModeEcb) {
    HARDENED_TRY(aes_end(NULL));
  } else {
    HARDENED_TRY(aes_end(&aes_iv));
    HARDENED_TRY(hardened_memcpy(iv->data, aes_iv.data, kAesBlockNumWords));
    HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(iv));
  }

  if (cipher_output != NULL) {
    HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(cipher_output));
  }

  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_aes_padding_strip(
    otcrypto_byte_buf_t *padded_plaintext, otcrypto_aes_padding_t aes_padding,
    size_t *plaintext_len) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (padded_plaintext == NULL || padded_plaintext->data == NULL ||
      plaintext_len == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Input must be a non-zero multiple of the AES block size.
  if (padded_plaintext->len == 0 ||
      padded_plaintext->len % kAesBlockNumBytes != 0) {
    return OTCRYPTO_BAD_ARGS;
  }

  const uint8_t *data = (const uint8_t *)padded_plaintext->data;
  size_t len = padded_plaintext->len;
  const uint8_t *last_block = data + len - kAesBlockNumBytes;

  switch (launder32(aes_padding)) {
    case kOtcryptoAesPaddingPkcs7: {
      // The last byte encodes the number of padding bytes; must be in [1, 16].
      // Use unsigned subtraction: (pad_byte - 1) < 16 covers exactly [1, 16].
      uint8_t pad_byte = last_block[kAesBlockNumBytes - 1];
      uint32_t valid = (uint32_t)((uint8_t)(pad_byte - 1) < kAesBlockNumBytes);

      // Validate all 16 bytes of the last block without early exit to avoid
      // leaking which byte failed (timing side-channel). Byte at position i is
      // a padding byte iff i >= kAesBlockNumBytes - pad_byte; it must equal
      // pad_byte. Accumulate failures into `valid` using bitmask arithmetic.
      for (size_t i = 0; i < kAesBlockNumBytes; i++) {
        uint32_t is_pad = (uint32_t)(i + pad_byte >= kAesBlockNumBytes);
        uint32_t matches = (uint32_t)(last_block[i] == pad_byte);
        // If is_pad: valid &= matches. If not is_pad: valid unchanged.
        valid &= (1u - is_pad) | matches;
      }

      *plaintext_len = len - pad_byte;
      otcrypto_status_t status = OTCRYPTO_OK;
      status.value ^= (int32_t)(((uint32_t)OTCRYPTO_OK.value ^
                                 (uint32_t)OTCRYPTO_BAD_ARGS.value) &
                                (valid - 1));
      return status;
    }
    case kOtcryptoAesPaddingIso9797M2: {
      // Format: [data...][0x80][0x00...0x00]. Scan the entire last block from
      // the end without early exit to avoid leaking the marker position. All
      // bytes trailing the 0x80 marker must be 0x00. Use bitmask arithmetic to
      // accumulate validity and the marker index with no data-dependent
      // branches.
      uint32_t valid = 1;
      uint32_t found_marker = 0;
      uint32_t marker_idx = 0;
      for (size_t i = kAesBlockNumBytes - 1; i < kAesBlockNumBytes; i--) {
        uint8_t byte = last_block[i];
        uint32_t is_zero = (uint32_t)(byte == 0x00);
        uint32_t is_marker = (uint32_t)(byte == 0x80);
        uint32_t searching = (uint32_t)(found_marker == 0);
        // While searching: byte must be 0x00 or 0x80; anything else is invalid.
        valid &= 1u - (searching & (1u - (is_zero | is_marker)));
        // Record the index of the first (rightmost) 0x80 byte found.
        uint32_t record = searching & is_marker;
        uint32_t rec_mask = (uint32_t)(-(int32_t)record);
        marker_idx = (marker_idx & ~rec_mask) | ((uint32_t)i & rec_mask);
        found_marker |= record;
      }
      // A marker must have been found somewhere in the last block.
      valid &= found_marker;
      *plaintext_len = len - kAesBlockNumBytes + marker_idx;
      otcrypto_status_t status = {.value = OTCRYPTO_OK.value};
      status.value ^= (int32_t)(((uint32_t)OTCRYPTO_OK.value ^
                                 (uint32_t)OTCRYPTO_BAD_ARGS.value) &
                                (valid - 1));
      return status;
    }
    case kOtcryptoAesPaddingNull:
      // Null padding adds no bytes; there is nothing to strip.
      return OTCRYPTO_BAD_ARGS;
    default:
      return OTCRYPTO_BAD_ARGS;
  }
}

otcrypto_status_t otcrypto_aes(otcrypto_blinded_key_t *key,
                               otcrypto_word32_buf_t *iv,
                               otcrypto_aes_mode_t aes_mode,
                               otcrypto_aes_operation_t aes_operation,
                               const otcrypto_const_byte_buf_t *cipher_input,
                               otcrypto_aes_padding_t aes_padding,
                               otcrypto_byte_buf_t *cipher_output) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_AES);
#ifdef OTCRYPTO_DISABLE_AES_GCM
  OTCRYPTO_HEALTH_CHECK(kTestAesKwp256WrapBit);
  OTCRYPTO_HEALTH_CHECK(kTestAesKwp256UnwrapBit);
#else
  OTCRYPTO_HEALTH_CHECK(kTestAesEcb256DecryptBit);
  OTCRYPTO_HEALTH_CHECK(kTestAesGcm256EncryptBit);
  OTCRYPTO_HEALTH_CHECK(kTestAesGcm256DecryptBit);
#endif
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  // Check for NULL pointers in input pointers and data buffers.
  if (key == NULL || key->keyblob == NULL ||
      (aes_mode != kOtcryptoAesModeEcb && (iv == NULL || iv->data == NULL)) ||
      (cipher_input == NULL ||
       (cipher_input->data == NULL && cipher_input->len != 0)) ||
      (cipher_output == NULL || cipher_output->data == NULL)) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  aes_block_t checksum_initial = {{0}};
  if (launder32(key->config.security_level) == kOtcryptoKeySecurityLevelLow) {
    HARDENED_CHECK_EQ(key->config.security_level, kOtcryptoKeySecurityLevelLow);
    // No additional FI protection.
    return otcrypto_eval_exit(
        otcrypto_aes_impl(key, iv, aes_mode, aes_operation, cipher_input,
                          aes_padding, cipher_output, &checksum_initial));
  } else {
    HARDENED_CHECK_NE(key->config.security_level, kOtcryptoKeySecurityLevelLow);
    // Protect the AES computation against faults. Recomputes the ciphertext or
    // plaintexts after the actual AES operation and compares it to the input.

    // Copy the IV for the second AES computation.
    // No FI protection with HARDENED_TRY() is needed as this is the redundant
    // IV.
    uint32_t iv_data[kAesBlockNumWords];
    otcrypto_word32_buf_t iv_redundant = {0};
    otcrypto_word32_buf_t *iv_redundant_ptr = NULL;
    if (aes_mode != kOtcryptoAesModeEcb) {
      if (iv->len != kAesBlockNumWords) {
        return OTCRYPTO_BAD_ARGS;
      }
      hardened_memcpy(iv_data, iv->data, kAesBlockNumWords);
      iv_redundant = OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, iv_data, iv->len);
      iv_redundant_ptr = &iv_redundant;
    }

    // First AES operation using the intended AES mode (encryption or
    // decryption).
    aes_block_t checksum1 = {{0}};
    HARDENED_TRY(otcrypto_aes_impl(key, iv, aes_mode, aes_operation,
                                   cipher_input, aes_padding, cipher_output,
                                   &checksum1));

    // Second AES operation using the counterpart of the AES mode (decryption or
    // encryption).
    otcrypto_aes_operation_t aes_operation_inverse;
    if (aes_operation == kOtcryptoAesOperationEncrypt) {
      aes_operation_inverse = kOtcryptoAesOperationDecrypt;
    } else {
      aes_operation_inverse = kOtcryptoAesOperationEncrypt;
    }

    // Create the input buffer that contains the cipher_output of the first AES
    // operation.
    otcrypto_const_byte_buf_t cipher_input_redundant = OTCRYPTO_MAKE_BUF(
        otcrypto_const_byte_buf_t, cipher_output->data, cipher_output->len);

    aes_block_t checksum2 = {{0}};
    // The first output is already whole blocks (it includes any padding), so
    // the inverse operation must not pad it again.
    HARDENED_TRY(otcrypto_aes_impl(
        key, iv_redundant_ptr, aes_mode, aes_operation_inverse,
        &cipher_input_redundant, kOtcryptoAesPaddingNull, NULL, &checksum2));

    // Comparison.
    HARDENED_CHECK_EQ(
        hardened_memeq(checksum1.data, checksum2.data, kAesBlockNumWords),
        kHardenedBoolTrue);
  }

  return otcrypto_eval_exit(OTCRYPTO_OK);
}
