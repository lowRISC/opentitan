// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/include/ecc_curve25519.h"

#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/crypto/drivers/entropy.h"
#include "sw/device/lib/crypto/drivers/hmac.h"
#include "sw/device/lib/crypto/impl/cmvp.h"
#include "sw/device/lib/crypto/impl/config_internal.h"
#include "sw/device/lib/crypto/impl/ecc/curve25519.h"
#include "sw/device/lib/crypto/impl/hash.h"
#include "sw/device/lib/crypto/impl/keyblob.h"
#include "sw/device/lib/crypto/impl/state.h"
#include "sw/device/lib/crypto/impl/status.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/sha2.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('e', '2', '5')

/**
 * Sideload cleanup guard.
 */
OT_USED static void sideload_wipe_guard(hardened_bool_t *should_wipe) {
  if (*should_wipe == kHardenedBoolTrue) {
    (void)keymgr_sideload_clear_otbn();
  }
}

// RFC 8032 dom2(1, "") prefix for Ed25519ph (HashEdDSA)
static const uint8_t kDom2Prefix[34] = {
    'S', 'i', 'g', 'E', 'd', '2', '5', '5', '1', '9', ' ', 'n',
    'o', ' ', 'E', 'd', '2', '5', '5', '1', '9', ' ', 'c', 'o',
    'l', 'l', 'i', 's', 'i', 'o', 'n', 's', 1,   0  // F=1 (Ed25519ph), C_len=0
};

/**
 * Extracts and verifies a Curve25519 masked scalar from a blinded key struct.
 *
 * This safely copies the blinded key material (two shares) from the opaque
 * keyblob into the internal `curve25519_masked_scalar_t` representation.
 *
 * @param key The blinded key containing the raw 256-bit masked scalar shares.
 * @param[out] scalar Destination struct for the extracted shares and checksum.
 * @return OK on success, or an error code if a fault is detected.
 */
OT_WARN_UNUSED_RESULT
static status_t load_private_scalar(const otcrypto_blinded_key_t *key,
                                    curve25519_masked_scalar_t *scalar) {
  // From the key config we have two additional empty words per share in the
  // keyblob Hence we copy from each share individually
  size_t share_words = keyblob_share_num_words(key->config);

  HARDENED_TRY(hardened_memcpy(scalar->share0, key->keyblob,
                               kCurve25519MaskedScalarShareWords));
  HARDENED_TRY(hardened_memcpy(scalar->share1, key->keyblob + share_words,
                               kCurve25519MaskedScalarShareWords));

  // We only verify share0 as one badly copied share due to FI would only leave
  // randomness
  HARDENED_CHECK_EQ(hardened_memeq(key->keyblob, scalar->share0,
                                   kCurve25519MaskedScalarShareWords),
                    kHardenedBoolTrue);

  scalar->checksum = curve25519_masked_scalar_checksum(scalar);
  return OTCRYPTO_OK;
}

/**
 * Check the lengths of private keys for curve 25519.
 *
 * Checks the length of caller-allocated buffers for a 25519 private key.
 *
 * @param private_key Private key struct to check.
 * @return OK if the lengths are correct or BAD_ARGS otherwise.
 */
OT_WARN_UNUSED_RESULT
static status_t curve25519_private_key_length_check(
    const otcrypto_blinded_key_t *private_key,
    otcrypto_key_mode_t expected_mode) {
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key == NULL || private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Check the unmasked length.
  if (launder32(private_key->config.key_length) != kCurve25519KeyBytes) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_length, kCurve25519KeyBytes);

  // Check the key mode.
  if (launder32(private_key->config.key_mode) != expected_mode) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_mode, expected_mode);

  if (launder32(private_key->config.hw_backed) == kHardenedBoolTrue) {
    if (expected_mode != kOtcryptoKeyModeX25519) {
      return OTCRYPTO_BAD_ARGS;
    }
    if (private_key->keyblob_length != kKeyblobHwBackedBytes) {
      return OTCRYPTO_BAD_ARGS;
    }
  } else {
    HARDENED_CHECK_NE(private_key->config.hw_backed, kHardenedBoolTrue);
    if (private_key->config.hw_backed != kHardenedBoolFalse) {
      return OTCRYPTO_BAD_ARGS;
    }
    // Check the keyblob length.
    if (private_key->keyblob_length !=
        keyblob_num_words(private_key->config) * sizeof(uint32_t)) {
      return OTCRYPTO_BAD_ARGS;
    }
  }

  // Check the integrity of the key.
  if (otcrypto_integrity_blinded_key_check(private_key) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(
      launder32(otcrypto_integrity_blinded_key_check(private_key)),
      kHardenedBoolTrue);

  return OTCRYPTO_OK;
}

/**
 * Check the lengths of public keys for curve 25519.
 *
 * This function also does some basic checks on the key struct.
 *
 * Checks the length of caller-allocated buffers for a 25519 unblinded
 * key.
 *
 * @param key Public key struct to check.
 * @return OK if the lengths are correct or BAD_ARGS otherwise.
 */
OT_WARN_UNUSED_RESULT
static status_t curve25519_public_key_length_check(
    const otcrypto_unblinded_key_t *key, otcrypto_key_mode_t expected_mode) {
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (key == NULL || key->key == NULL) {
    // COVERAGE (MISSING) Null public key pointer is not covered.
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  // Check the key struct and key length.
  if (key->key_length != kCurve25519KeyBytes ||
      launder32(key->key_mode) != expected_mode) {
    // COVERAGE (MISSING) Invalid public key length or mode is not covered.
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(key->key_mode, expected_mode);

  // Check the integrity of the key.
  if (otcrypto_integrity_unblinded_key_check(key) != kHardenedBoolTrue) {
    // COVERAGE (MISSING) Corrupted public key checksum is not covered.
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(launder32(otcrypto_integrity_unblinded_key_check(key)),
                    kHardenedBoolTrue);

  return OTCRYPTO_OK;
}

/**
 * Check the length of a signature buffer for EdDSA on Curve25519.
 *
 * This function also does some basic checks on the signature struct.
 *
 * If this check passes on `signature.len`, it is safe to interpret
 * `signature.data` as `curve25519_signature_t *`.
 *
 * @param signature Signature to check.
 * @return OK if the lengths are correct or BAD_ARGS otherwise.
 */
OT_WARN_UNUSED_RESULT
static status_t ed25519_signature_check(otcrypto_word32_buf_t *signature) {
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (signature == NULL || signature->data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  // Check the signature struct and signature length.
  if (signature->len > UINT32_MAX / sizeof(uint32_t) ||
      launder32(signature->len) * sizeof(uint32_t) !=
          sizeof(curve25519_signature_t)) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(signature->len * sizeof(uint32_t),
                    sizeof(curve25519_signature_t));

  // Verify the input buffer
  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(signature));

  return OTCRYPTO_OK;
}

/**
 * Calculate the message prehash.
 *
 * If sign_mode is kOtcryptoEddsaSignModeEddsa, the prehash function is
 * equal to the unity function.
 *
 * If sign_mode is kOtcryptoEddsaSignModeHashEddsa, the prehash function is
 * equal to sha2_512.
 *
 * @param sign_mode The prehash function selection.
 * @param input_message The input message.
 * @param[out] message_ph The message prehash.
 * @param prehash_buffer Prehash buffer.
 * @return OK.
 */
static status_t ed25519_message_prehash(
    otcrypto_eddsa_sign_mode_t sign_mode,
    const otcrypto_const_byte_buf_t *input_message,
    otcrypto_byte_buf_t *message_ph, uint32_t *prehash_buffer) {
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  // Only a message of length zero can have NULL as data.
  if (input_message == NULL ||
      (input_message->data == NULL && input_message->len != 0)) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Instantiate variable for an FI check on the sign mode used.
  otcrypto_eddsa_sign_mode_t sign_mode_used = launder32(0);
  // Use SHA2_512 if the sign mode is kOtcryptoEddsaSignModeHashEddsa.
  if (launder32(sign_mode) == kOtcryptoEddsaSignModeHashEddsa) {
    sign_mode_used =
        launder32(sign_mode_used) | kOtcryptoEddsaSignModeHashEddsa;

    HARDENED_TRY(
        sha2_message(kOtcryptoHashModeSha512, input_message, prehash_buffer));
    *message_ph = OTCRYPTO_MAKE_BUF(
        otcrypto_byte_buf_t, (uint8_t *)prehash_buffer, kCurve25519HashBytes);
    message_ph->data = (uint8_t *)prehash_buffer;
    message_ph->len = kCurve25519HashBytes;

    // Use the unity function if the sign mode is kOtcryptoEddsaSignModeEddsa.
  } else if (launder32(sign_mode) == kOtcryptoEddsaSignModeEddsa) {
    sign_mode_used = launder32(sign_mode_used) | kOtcryptoEddsaSignModeEddsa;
    *message_ph =
        OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, (uint8_t *)input_message->data,
                          input_message->len);
    message_ph->data = (uint8_t *)input_message->data;
    message_ph->len = input_message->len;

    // Return OTCRYPTO_BAD_ARGS if the sign mode is none of the above.
  } else {
    return OTCRYPTO_BAD_ARGS;
  }
  // Check if we landed in the correct if branch.
  HARDENED_CHECK_EQ(launder32(sign_mode_used), sign_mode);

  // Verify the output buffer
  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(message_ph));

  return OTCRYPTO_OK;
}

/**
 * Clamp the lower half of the h digest, to create the scalar s.
 *
 * This function is in accordance with RFC 8032, see Section 5.1.5 Step 2.
 *
 * @param h_hash_low The lower 256 bits of the h digest.
 * @param[out] s, the clamped scalar s.
 * @return OK.
 */
OT_WARN_UNUSED_RESULT
static status_t ed25519_clamp(uint32_t hash_h_low[kCurve25519HalfHashWords]) {
  // Set the lower 3 bits and the MSB to 0, set the MSB-1 to 1.
  hash_h_low[0] &= 0xfffffff8;
  hash_h_low[kCurve25519HalfHashWords - 1] &= 0x7fffffff;
  hash_h_low[kCurve25519HalfHashWords - 1] |= 0x40000000;
  return LAUNDERED_OTCRYPTO_OK;
}

/**
 * Create an arithmetic sharing of a scalar x such that x0 - x1 = x and
 * x0 > x1.
 *
 * Given a scalar of size at most 32 * `scalar_len` bits and a `share_len`
 * with `share_len >= scalar_len`, this function first randonmly chooses a
 * random share x1 of size (32 * `share_len`) - 1 bits, then computes
 * x0 = x + x1. Since the MSB of x1 is unset, we are sure that x0 is of at most
 * 32 * `scalar_len` bits.
 *
 * Importantly, the MSB of x0 is the carry bit of the addition x + x1 which, if
 * observed, leaks the information about the size of x. To alleviate this,
 * `share_len` should be significantly larger than `scalar_len` which reduces
 * the probability that the carry bit is set.
 *
 * @param scalar The scalar to be arithmetically masked.
 * @param scalar_len The size of the scalar in number of 32-bit words.
 * @param[out] share0 The first share of the arithmetic sharing.
 * @param[out] share1 The second share of the arithmetic sharing.
 * @param share_len The size of of the shared scalars in number of 32-bit words.
 * @return OK.
 */
OT_WARN_UNUSED_RESULT
static status_t ed25519_mask_scalar(uint32_t *scalar, size_t scalar_len,
                                    uint32_t *share0, uint32_t *share1,
                                    size_t share_len) {
  // Copy the unmasked share into a larger buffer and set the
  // `share_len - scalar_len` upper words to 0. Since the scalars in Ed25519
  // can be of different sizes, we resort here to a VLA.
  uint32_t buf[share_len];
  memset(buf, 0, share_len << 2);
  hardened_memshred(buf, scalar_len);
  HARDENED_TRY(hardened_memcpy(buf, scalar, scalar_len));

  // Set share1 to a random value and unset its MSB.
  hardened_memshred(share1, share_len);
  share1[share_len - 1] &= 0x7fffffff;

  // Compute share0 = share + share1.
  HARDENED_TRY(hardened_add(buf, share1, share_len, share0));
  hardened_memshred(buf, share_len);

  return OTCRYPTO_OK;
}

/**
 * Unmasks the private key, computes the SHA-512 digest, clamps the lower half,
 * and returns the arithmetically masked scalar 's'.
 *
 * The full key digest is also returned because the upper half is needed as a
 * prefix during the first stage of signature generation.
 *
 * @param private_key The blinded private key.
 * @param[out] key_digest The 512-bit SHA-512 hash of the unmasked key.
 * @param[out] masked_s The clamped and masked scalar 's'.
 * @return OK or error status.
 */
OT_WARN_UNUSED_RESULT
static otcrypto_status_t ed25519_compute_scalar_and_prefix(
    const otcrypto_blinded_key_t *private_key,
    otcrypto_hash_digest_t *key_digest,
    curve25519_masked_scalar_s_t *masked_s) {
  // Compute hash_h.
  if (private_key->config.hw_backed == kHardenedBoolFalse) {
    uint32_t seed_data[kCurve25519KeyBytes / sizeof(uint32_t)];
    uint32_t *share0 = private_key->keyblob;
    uint32_t *share1 =
        private_key->keyblob + keyblob_share_num_words(private_key->config);

    // Unmask the seed using addition modulo 2^256.
    HARDENED_TRY(hardened_add(share0, share1, ARRAYSIZE(seed_data), seed_data));

    otcrypto_const_byte_buf_t key_buf =
        OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t,
                          (const uint8_t *const)seed_data, kCurve25519KeyBytes);
    HARDENED_TRY(
        sha2_message(kOtcryptoHashModeSha512, &key_buf, key_digest->data));

    // Memshred the unmasked seed.
    hardened_memshred(seed_data, ARRAYSIZE(seed_data));
  } else {
    // Hardware backed keys are not possible due to the keys being SHA2 seeds
    // which does not allow sideloading.
    // COVERAGE (SW ERR) Sideloading is not allowed with 25519.
    return OTCRYPTO_BAD_ARGS;
  }

  // Immediately clamp the lower half of hash_h to create the secret scalar s.
  HARDENED_TRY(ed25519_clamp(key_digest->data));

  // Arithmetically mask s before passing it to the OTBN app.
  HARDENED_TRY(ed25519_mask_scalar(key_digest->data, kCurve25519ScalarWords,
                                   masked_s->share0, masked_s->share1,
                                   kCurve25519MaskedScalarSWords));
  hardened_memshred(key_digest->data, kCurve25519ScalarWords);

  return OTCRYPTO_OK;
}

/**
 * Generate a fresh Curve25519 private key in two shares from CSRNG.
 *
 * Validates the private key configuration and keyblob length, zeros the
 * keyblob (so the extra 64 redundant bits per share remain zero), and
 * populates the two 256-bit shares from CSRNG.
 *
 * @param[out] private_key Blinded private key struct to populate.
 * @param expected_mode Expected Curve25519 key mode.
 * @return OK on success, or BAD_ARGS / hardware error otherwise.
 */
OT_WARN_UNUSED_RESULT
static status_t curve25519_csrng_keyblob_generate(
    otcrypto_blinded_key_t *private_key, otcrypto_key_mode_t expected_mode) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key == NULL || private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  if (launder32(private_key->config.hw_backed) != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);

  if (launder32(private_key->config.key_length) != kCurve25519KeyBytes) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_length, kCurve25519KeyBytes);

  if (launder32(private_key->config.key_mode) != expected_mode) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_mode, expected_mode);

  uint32_t *share0;
  uint32_t *share1;
  HARDENED_TRY(keyblob_to_shares(private_key, &share0, &share1));

  // Randomize the keyblob before writing CSRNG output.
  size_t keyblob_words = keyblob_num_words(private_key->config);
  hardened_memshred(private_key->keyblob, keyblob_words);

  // Ensure SW CSRNG is instantiated with TRNG entropy and pull both shares
  // in a single contiguous generate call.
  HARDENED_TRY(entropy_csrng_instantiate(
      /*disable_trng_input=*/kHardenedBoolFalse, /*seed_material=*/NULL));
  HARDENED_TRY(entropy_csrng_generate(/*seed_material=*/NULL,
                                      private_key->keyblob, keyblob_words,
                                      /*fips_check=*/kHardenedBoolTrue));

  // Zero out the 2 extra padding words per share.
  size_t share_words = keyblob_share_num_words(private_key->config);
  size_t pad_words = share_words - kCurve25519MaskedScalarShareWords;
  memset(&share0[kCurve25519MaskedScalarShareWords], 0,
         pad_words * sizeof(uint32_t));
  memset(&share1[kCurve25519MaskedScalarShareWords], 0,
         pad_words * sizeof(uint32_t));

  // Populate the checksum.
  private_key->checksum = otcrypto_integrity_blinded_checksum(private_key);
  return OTCRYPTO_OK;
}

#ifdef FIPS_MODE
static status_t ed25519_pct_lock(void) {
  crypto_state_t *state = NULL;
  if (status_ok(read_state_pointer(&state)) && state != NULL) {
    state->locked_state = kHardenedByteBoolTrue;
  }
  return OTCRYPTO_FATAL_ERR;
}

/**
 * Perform FIPS Pairwise Consistency Test (PCT) for Ed25519 via sign & verify.
 *
 * @param private_key Blinded private key.
 * @param public_key Unblinded public key.
 * @return OK or error.
 */
static status_t ed25519_pct_verify(const otcrypto_blinded_key_t *private_key,
                                   const otcrypto_unblinded_key_t *public_key) {
  // Use a zero-initialized dummy message for sign and verify.
  uint8_t dummy_msg_data[32] = {0};
  otcrypto_const_byte_buf_t dummy_msg = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, dummy_msg_data, sizeof(dummy_msg_data));

  enum {
    kEd25519SigWords = sizeof(curve25519_signature_t) / sizeof(uint32_t),
  };
  uint32_t sig_data[kEd25519SigWords];
  otcrypto_word32_buf_t sig =
      otcrypto_make_word32_buf(sig_data, kEd25519SigWords);

  status_t sign_status = otcrypto_ed25519_sign(
      private_key, &dummy_msg, kOtcryptoEddsaSignModeEddsa, &sig);
  if (launder32((uint32_t)sign_status.value) != kHardenedBoolTrue) {
    // COVERAGE (FI CM) Pairwise consistency check only fails under fault
    // injection.
    return ed25519_pct_lock();
  }
  HARDENED_CHECK_EQ(sign_status.value, kHardenedBoolTrue);

  otcrypto_const_word32_buf_t sig_const =
      otcrypto_make_const_word32_buf(sig_data, kEd25519SigWords);
  hardened_bool_t result = kHardenedBoolFalse;
  status_t verify_status = otcrypto_ed25519_verify(
      public_key, &dummy_msg, kOtcryptoEddsaSignModeEddsa, &sig_const, &result);

  // Lock on any non-OK status (e.g. OTCRYPTO_BAD_ARGS when a faulted A or R
  // fails point decoding, or S >= L), not only a false verification result.
  if (launder32((uint32_t)verify_status.value) != kHardenedBoolTrue ||
      launder32(result) != kHardenedBoolTrue) {
    // COVERAGE (FI CM) Pairwise consistency check only fails under fault
    // injection.
    return ed25519_pct_lock();
  }

  HARDENED_CHECK_EQ(verify_status.value, kHardenedBoolTrue);
  HARDENED_CHECK_EQ(result, kHardenedBoolTrue);
  return OTCRYPTO_OK;
}
#endif

otcrypto_status_t otcrypto_ed25519_keygen(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ED25519_KEYGEN);
  HARDENED_TRY(otcrypto_ed25519_keygen_async_start(private_key));
  HARDENED_TRY(otcrypto_ed25519_keygen_async_finalize(private_key, public_key));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ed25519_public_key_from_private(
    const otcrypto_blinded_key_t *private_key,
    otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ED25519_PUBLIC_KEY_FROM_PRIVATE);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (public_key == NULL || public_key->key == NULL) {
    // COVERAGE (MISSING) Null public key pointer is not covered.
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  if (launder32(public_key->key_mode) != kOtcryptoKeyModeEd25519 ||
      public_key->key_length != kCurve25519KeyBytes) {
    return OTCRYPTO_BAD_ARGS;
  }
  // Start the execution of the key generation.
  HARDENED_TRY(
      otcrypto_ed25519_public_key_from_private_async_start(private_key));
  // Finish the keygen operation and get the public key.
  HARDENED_TRY(
      otcrypto_ed25519_public_key_from_private_async_finalize(public_key));

#ifdef FIPS_MODE
  // Perform FIPS Pairwise Consistency Test (PCT).
  HARDENED_TRY(ed25519_pct_verify(private_key, public_key));
#endif

  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ed25519_sign(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_const_byte_buf_t *input_message,
    otcrypto_eddsa_sign_mode_t sign_mode, otcrypto_word32_buf_t *signature) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ED25519_SIGN);
  OTCRYPTO_HEALTH_CHECK(kTestEd25519SignBit);
  // Validate signature buffer
  HARDENED_TRY(ed25519_signature_check(signature));

  // Allocate the buffers for the shared r scalar.
  uint32_t r0_data[kCurve25519MaskedScalarRWords];
  uint32_t r1_data[kCurve25519MaskedScalarRWords];
  otcrypto_word32_buf_t r0 = OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, r0_data,
                                               kCurve25519MaskedScalarRWords);
  otcrypto_word32_buf_t r1 = OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, r1_data,
                                               kCurve25519MaskedScalarRWords);

  // Allocate the buffers for the shared s scalar.
  uint32_t s0_data[kCurve25519MaskedScalarSWords];
  uint32_t s1_data[kCurve25519MaskedScalarSWords];
  otcrypto_word32_buf_t s0 = OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, s0_data,
                                               kCurve25519MaskedScalarSWords);
  otcrypto_word32_buf_t s1 = OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, s1_data,
                                               kCurve25519MaskedScalarSWords);

  uint32_t prehash_buffer[kCurve25519HashWords];
  otcrypto_byte_buf_t message_ph;
  HARDENED_TRY(ed25519_message_prehash(sign_mode, input_message, &message_ph,
                                       prehash_buffer));

  // From this point on we are using input_message_ph as the message.
  otcrypto_const_byte_buf_t input_message_ph =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t,
                        (const uint8_t *const)message_ph.data, message_ph.len);

  // Start sign part 1 to calculate the public key and the signature commitment
  // R.
  HARDENED_TRY(otcrypto_ed25519_sign_part1_async_start(
      private_key, &input_message_ph, sign_mode, &s0, &s1, &r0, &r1));
  // Start sign part 2 to calculate the signature response S.
  HARDENED_TRY(otcrypto_ed25519_sign_part2_async_start(
      private_key, &input_message_ph, sign_mode, signature, &s0, &s1, &r0,
      &r1));
  // Finish the execution and retrieve the signature.
  HARDENED_TRY(otcrypto_ed25519_sign_async_finalize(signature));
  hardened_memshred(r0_data, ARRAYSIZE(r0_data));
  hardened_memshred(s0_data, ARRAYSIZE(s0_data));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ed25519_verify(
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_const_byte_buf_t *input_message,
    otcrypto_eddsa_sign_mode_t sign_mode,
    const otcrypto_const_word32_buf_t *signature,
    hardened_bool_t *verification_result) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ED25519_VERIFY);
  OTCRYPTO_HEALTH_CHECK(kTestEd25519VerifyBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (verification_result == NULL) {
    // COVERAGE (MISSING) Null verification_result pointer is not covered.
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  *verification_result = kHardenedBoolFalse;

  uint32_t prehash_buffer[kCurve25519HashWords];
  otcrypto_byte_buf_t message_ph;
  HARDENED_TRY(ed25519_message_prehash(sign_mode, input_message, &message_ph,
                                       prehash_buffer));

  otcrypto_const_byte_buf_t input_message_ph =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t,
                        (const uint8_t *const)message_ph.data, message_ph.len);
  // Start the execution of the verification.
  HARDENED_TRY(otcrypto_ed25519_verify_async_start(
      public_key, &input_message_ph, sign_mode, signature));
  // Finish the verification operation and get the result.
  HARDENED_TRY(otcrypto_ed25519_verify_async_finalize(verification_result));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ed25519_point_on_curve(
    const otcrypto_unblinded_key_t *point, hardened_bool_t *check_result) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ED25519_POINT_ON_CURVE);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (point == NULL || point->key == NULL || check_result == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  if (launder32(point->key_length) != kCurve25519PointBytes) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(point->key_length, kCurve25519PointBytes);

  HARDENED_TRY(curve25519_point_on_curve_check(point->key, check_result));

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ed25519_sign_verify(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_const_byte_buf_t *input_message,
    otcrypto_eddsa_sign_mode_t sign_mode, otcrypto_word32_buf_t *signature) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ED25519_SIGN_VERIFY);
  // Signature generation.
  HARDENED_TRY(
      otcrypto_ed25519_sign(private_key, input_message, sign_mode, signature));

  // Verify signature before releasing it.
  otcrypto_const_word32_buf_t signature_check = OTCRYPTO_MAKE_BUF(
      otcrypto_const_word32_buf_t, signature->data, signature->len);
  hardened_bool_t verification_result = kHardenedBoolFalse;
  HARDENED_TRY(otcrypto_ed25519_verify(public_key, input_message, sign_mode,
                                       &signature_check, &verification_result));

  // Trap if signature verification failed.
  HARDENED_CHECK_EQ(verification_result, kHardenedBoolTrue);
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ed25519_keygen_async_start(
    otcrypto_blinded_key_t *private_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ED25519_KEYGEN_ASYNC_START);
  HARDENED_TRY(
      curve25519_csrng_keyblob_generate(private_key, kOtcryptoKeyModeEd25519));
  HARDENED_TRY(
      otcrypto_ed25519_public_key_from_private_async_start(private_key));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ed25519_keygen_async_finalize(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ED25519_KEYGEN_ASYNC_FINALIZE);
  OTCRYPTO_HEALTH_CHECK(kTestEd25519SignBit);
  HARDENED_TRY(curve25519_private_key_length_check(private_key,
                                                   kOtcryptoKeyModeEd25519));
  HARDENED_TRY(
      otcrypto_ed25519_public_key_from_private_async_finalize(public_key));

#ifdef FIPS_MODE
  // Perform FIPS Pairwise Consistency Test (PCT).
  HARDENED_TRY(ed25519_pct_verify(private_key, public_key));
#endif

  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ed25519_public_key_from_private_async_start(
    const otcrypto_blinded_key_t *private_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ED25519_PUBLIC_KEY_FROM_PRIVATE_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK(kTestEd25519SignBit);
  // Check the private key.
  HARDENED_TRY(curve25519_private_key_length_check(private_key,
                                                   kOtcryptoKeyModeEd25519));

  // Instantiate struct to store the secret key digest.
  uint32_t key_digest_data[kCurve25519HashWords];
  otcrypto_hash_digest_t key_digest = {
      .data = key_digest_data,
      .len = ARRAYSIZE(key_digest_data),
  };

  curve25519_masked_scalar_s_t s;

  // Compute the digest and scalar
  HARDENED_TRY(ed25519_compute_scalar_and_prefix(private_key, &key_digest, &s));

  // Start the OTBN keygen app.
  HARDENED_TRY(curve25519_keygen_start(&s));

  hardened_memshred(key_digest_data, ARRAYSIZE(key_digest_data));
  hardened_memshred(s.share0, ARRAYSIZE(s.share0));
  hardened_memshred(s.share1, ARRAYSIZE(s.share1));
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ed25519_public_key_from_private_async_finalize(
    otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_ED25519_PUBLIC_KEY_FROM_PRIVATE_ASYNC_FINALIZE);
  OTCRYPTO_HEALTH_CHECK(kTestEd25519SignBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (public_key == NULL || public_key->key == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  if (launder32(public_key->key_mode) != kOtcryptoKeyModeEd25519 ||
      public_key->key_length != kCurve25519KeyBytes) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(public_key->key_mode, kOtcryptoKeyModeEd25519);
  // Finalize the keygen operation and retrieve the public key.
  HARDENED_TRY_WIPE_DMEM(curve25519_keygen_finalize(public_key->key));
  // Calculate the public key checksum.
  public_key->checksum = otcrypto_integrity_unblinded_checksum(public_key);
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

OT_WARN_UNUSED_RESULT
static status_t ed25519_async_sign_args_check(
    const otcrypto_const_byte_buf_t *input_message_ph,
    const otcrypto_word32_buf_t *s0, const otcrypto_word32_buf_t *s1,
    const otcrypto_word32_buf_t *r0, const otcrypto_word32_buf_t *r1) {
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (input_message_ph == NULL ||
      (input_message_ph->data == NULL && input_message_ph->len != 0) ||
      s0 == NULL || s0->data == NULL || s1 == NULL || s1->data == NULL ||
      r0 == NULL || r0->data == NULL || r1 == NULL || r1->data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  if (s0->len != kCurve25519MaskedScalarSWords ||
      s1->len != kCurve25519MaskedScalarSWords ||
      r0->len != kCurve25519MaskedScalarRWords ||
      r1->len != kCurve25519MaskedScalarRWords) {
    return OTCRYPTO_BAD_ARGS;
  }
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_ed25519_sign_part1_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_const_byte_buf_t *input_message_ph,
    otcrypto_eddsa_sign_mode_t sign_mode, otcrypto_word32_buf_t *s0,
    otcrypto_word32_buf_t *s1, otcrypto_word32_buf_t *r0,
    otcrypto_word32_buf_t *r1) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ED25519_SIGN_PART1_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK(kTestEd25519SignBit);
  HARDENED_TRY(ed25519_async_sign_args_check(input_message_ph, s0, s1, r0, r1));
  // Check the private key.
  HARDENED_TRY(curve25519_private_key_length_check(private_key,
                                                   kOtcryptoKeyModeEd25519));

  // Instantiate struct to store the secret key digest.
  uint32_t key_digest_data[kCurve25519HashWords];
  otcrypto_hash_digest_t key_digest = {
      .data = key_digest_data,
      .len = ARRAYSIZE(key_digest_data),
  };
  curve25519_masked_scalar_s_t s;

  // Compute the digest and scalar
  HARDENED_TRY(ed25519_compute_scalar_and_prefix(private_key, &key_digest, &s));

  HARDENED_TRY(
      hardened_memcpy(s0->data, s.share0, kCurve25519MaskedScalarSWords));
  HARDENED_TRY(
      hardened_memcpy(s1->data, s.share1, kCurve25519MaskedScalarSWords));

  // Compute SHA-512(prefix || PH(M))
  otcrypto_sha2_context_t ctx;
  HARDENED_TRY(otcrypto_sha2_init(kOtcryptoHashModeSha512, &ctx));

  if (sign_mode == kOtcryptoEddsaSignModeHashEddsa) {
    otcrypto_const_byte_buf_t dom2_buf =
        otcrypto_make_const_byte_buf(kDom2Prefix, sizeof(kDom2Prefix));
    HARDENED_TRY(otcrypto_sha2_update(&ctx, &dom2_buf));
  }

  // Compute SHA-512(prefix || PH(M)).
  uint32_t *prefix =
      key_digest.data + kCurve25519ScalarBytes / sizeof(uint32_t);
  otcrypto_const_byte_buf_t prefix_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, (const uint8_t *)prefix,
                        kCurve25519ScalarBytes);
  HARDENED_TRY(otcrypto_sha2_update(&ctx, &prefix_buf));
  HARDENED_TRY(otcrypto_sha2_update(&ctx, input_message_ph));

  // Instantiate struct to store the message digest.
  uint32_t msg_digest_data[kCurve25519HashWords];
  otcrypto_hash_digest_t msg_digest = {
      .data = msg_digest_data,
      .len = ARRAYSIZE(msg_digest_data),
  };
  HARDENED_TRY(otcrypto_sha2_final(&ctx, &msg_digest));

  // Arithmetically mask r before passing it to the OTBN app.
  HARDENED_TRY(ed25519_mask_scalar(msg_digest.data, kCurve25519HashWords,
                                   r0->data, r1->data,
                                   kCurve25519MaskedScalarRWords));

  curve25519_masked_scalar_r_t r;
  HARDENED_TRY(
      hardened_memcpy(r.share0, r0->data, kCurve25519MaskedScalarRWords));
  HARDENED_TRY(
      hardened_memcpy(r.share1, r1->data, kCurve25519MaskedScalarRWords));

  // Start the OTBN sign stage 1 app.
  HARDENED_TRY(curve25519_sign_stage1_start(&r, &s));

  hardened_memshred(key_digest_data, ARRAYSIZE(key_digest_data));
  hardened_memshred(msg_digest_data, ARRAYSIZE(msg_digest_data));
  hardened_memshred(s.share0, ARRAYSIZE(s.share0));
  hardened_memshred(s.share1, ARRAYSIZE(s.share1));
  hardened_memshred(r.share0, ARRAYSIZE(r.share0));
  hardened_memshred(r.share1, ARRAYSIZE(r.share1));
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ed25519_sign_part2_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_const_byte_buf_t *input_message_ph,
    otcrypto_eddsa_sign_mode_t sign_mode, otcrypto_word32_buf_t *signature,
    otcrypto_word32_buf_t *s0, otcrypto_word32_buf_t *s1,
    otcrypto_word32_buf_t *r0, otcrypto_word32_buf_t *r1) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ED25519_SIGN_PART2_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK(kTestEd25519SignBit);
  HARDENED_TRY(ed25519_async_sign_args_check(input_message_ph, s0, s1, r0, r1));
  // Check the signature.
  HARDENED_TRY(ed25519_signature_check(signature));

  // Check the private key.
  HARDENED_TRY(curve25519_private_key_length_check(private_key,
                                                   kOtcryptoKeyModeEd25519));

  // Finalize the signature stage 1 and retrieve the signature commitment R and
  // public key A.
  curve25519_signature_t sig_curve25519;
  uint32_t public_key_buf[kCurve25519PointWords];
  HARDENED_TRY_WIPE_DMEM(
      curve25519_sign_stage1_finalize(&sig_curve25519, public_key_buf));
  HARDENED_TRY(hardened_memcpy(signature->data, sig_curve25519.r,
                               kCurve25519PointWords));

  // Compute SHA512(R || A || PH(M))
  otcrypto_sha2_context_t ctx;
  HARDENED_TRY(otcrypto_sha2_init(kOtcryptoHashModeSha512, &ctx));

  if (sign_mode == kOtcryptoEddsaSignModeHashEddsa) {
    otcrypto_const_byte_buf_t dom2_buf =
        otcrypto_make_const_byte_buf(kDom2Prefix, sizeof(kDom2Prefix));
    HARDENED_TRY(otcrypto_sha2_update(&ctx, &dom2_buf));
  }

  otcrypto_const_byte_buf_t r_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, (const uint8_t *)sig_curve25519.r,
      kCurve25519PointBytes);
  HARDENED_TRY(otcrypto_sha2_update(&ctx, &r_buf));

  otcrypto_const_byte_buf_t pub_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t,
                        (const uint8_t *)public_key_buf, kCurve25519PointBytes);
  HARDENED_TRY(otcrypto_sha2_update(&ctx, &pub_buf));
  HARDENED_TRY(otcrypto_sha2_update(&ctx, input_message_ph));

  uint32_t challenge_digest_data[kCurve25519HashWords];
  otcrypto_hash_digest_t challenge_digest = {
      .data = challenge_digest_data,
      .len = ARRAYSIZE(challenge_digest_data),
  };
  HARDENED_TRY(otcrypto_sha2_final(&ctx, &challenge_digest));

  curve25519_masked_scalar_s_t s;
  HARDENED_TRY(
      hardened_memcpy(s.share0, s0->data, kCurve25519MaskedScalarSWords));
  HARDENED_TRY(
      hardened_memcpy(s.share1, s1->data, kCurve25519MaskedScalarSWords));

  curve25519_masked_scalar_r_t r;
  HARDENED_TRY(
      hardened_memcpy(r.share0, r0->data, kCurve25519MaskedScalarRWords));
  HARDENED_TRY(
      hardened_memcpy(r.share1, r1->data, kCurve25519MaskedScalarRWords));

  // Start the OTBN sign stage 2 app.
  HARDENED_TRY(curve25519_sign_stage2_start(challenge_digest.data, &r, &s));

  hardened_memshred(s.share0, ARRAYSIZE(s.share0));
  hardened_memshred(s.share1, ARRAYSIZE(s.share1));
  hardened_memshred(r.share0, ARRAYSIZE(r.share0));
  hardened_memshred(r.share1, ARRAYSIZE(r.share1));
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ed25519_sign_async_finalize(
    otcrypto_word32_buf_t *signature) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ED25519_SIGN_ASYNC_FINALIZE);
  OTCRYPTO_HEALTH_CHECK(kTestEd25519SignBit);
  // Check the signature.
  HARDENED_TRY(ed25519_signature_check(signature));

  // Finalize the signature stage 1 and retrieve the signature response S.
  curve25519_signature_t sig;
  HARDENED_TRY_WIPE_DMEM(curve25519_sign_stage2_finalize(&sig));
  memcpy(&(signature->data[kCurve25519PointWords]), sig.s,
         kCurve25519ScalarBytes);

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ed25519_verify_async_start(
    const otcrypto_unblinded_key_t *public_key,
    const otcrypto_const_byte_buf_t *input_message_ph,
    otcrypto_eddsa_sign_mode_t sign_mode,
    const otcrypto_const_word32_buf_t *signature) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ED25519_VERIFY_ASYNC_START);
  OTCRYPTO_HEALTH_CHECK(kTestEd25519VerifyBit);
  // Check the public key.
  HARDENED_TRY(
      curve25519_public_key_length_check(public_key, kOtcryptoKeyModeEd25519));

  // Do some signature struct validity checks.
  HARDENED_TRY(ed25519_signature_check((otcrypto_word32_buf_t *)signature));
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (signature->data == NULL) {
    // COVERAGE (FI CM) Redundant check; ed25519_signature_check already
    // verifies signature->data != NULL.
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Compute SHA512(R || A || PH(M)).
  curve25519_signature_t sig_curve25519;
  HARDENED_TRY(hardened_memcpy(sig_curve25519.r, signature->data,
                               kCurve25519PointWords));
  memcpy(sig_curve25519.s, &signature->data[kCurve25519PointWords],
         kCurve25519ScalarBytes);

  // Compute SHA512(R || A || PH(M))
  otcrypto_sha2_context_t ctx;
  HARDENED_TRY(otcrypto_sha2_init(kOtcryptoHashModeSha512, &ctx));

  if (sign_mode == kOtcryptoEddsaSignModeHashEddsa) {
    otcrypto_const_byte_buf_t dom2_buf =
        otcrypto_make_const_byte_buf(kDom2Prefix, sizeof(kDom2Prefix));
    HARDENED_TRY(otcrypto_sha2_update(&ctx, &dom2_buf));
  }

  otcrypto_const_byte_buf_t r_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, (const uint8_t *)sig_curve25519.r,
      kCurve25519PointBytes);
  HARDENED_TRY(otcrypto_sha2_update(&ctx, &r_buf));

  otcrypto_const_byte_buf_t pub_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, (const uint8_t *)public_key->key,
      kCurve25519PointBytes);
  HARDENED_TRY(otcrypto_sha2_update(&ctx, &pub_buf));
  HARDENED_TRY(otcrypto_sha2_update(&ctx, input_message_ph));

  uint32_t challenge_digest_data[kCurve25519HashWords];
  otcrypto_hash_digest_t challenge_digest = {
      .data = challenge_digest_data,
      .len = ARRAYSIZE(challenge_digest_data),
  };
  HARDENED_TRY(otcrypto_sha2_final(&ctx, &challenge_digest));

  // Start the OTBN verify app.
  HARDENED_TRY_WIPE_DMEM(curve25519_verify_start(
      challenge_digest.data, &sig_curve25519, public_key->key));

  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_ed25519_verify_async_finalize(
    hardened_bool_t *verification_result) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_ED25519_VERIFY_ASYNC_FINALIZE);
  OTCRYPTO_HEALTH_CHECK(kTestEd25519VerifyBit);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (verification_result == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  *verification_result = kHardenedBoolFalse;
  // Finalize the verify operation and retrieve the verification result.
  HARDENED_TRY_WIPE_DMEM(curve25519_verify_finalize(verification_result));
  return otcrypto_eval_exit(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_x25519_keygen(otcrypto_blinded_key_t *private_key,
                                         otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_X25519_KEYGEN);
  HARDENED_TRY(otcrypto_x25519_keygen_async_start(private_key));
  HARDENED_TRY(otcrypto_x25519_keygen_async_finalize(private_key, public_key));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_x25519_public_key_from_private(
    const otcrypto_blinded_key_t *private_key,
    otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_X25519_PUBLIC_KEY_FROM_PRIVATE);
  HARDENED_TRY(
      otcrypto_x25519_public_key_from_private_async_start(private_key));
  HARDENED_TRY(
      otcrypto_x25519_public_key_from_private_async_finalize(public_key));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_x25519(const otcrypto_blinded_key_t *private_key,
                                  const otcrypto_unblinded_key_t *public_key,
                                  otcrypto_blinded_key_t *shared_secret) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_X25519);
  HARDENED_TRY(otcrypto_x25519_async_start(private_key, public_key));
  HARDENED_TRY(otcrypto_x25519_async_finalize(shared_secret));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_x25519_keygen_async_start(
    otcrypto_blinded_key_t *private_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_X25519_KEYGEN_ASYNC_START);
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key == NULL || private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  if (launder32(private_key->config.key_mode) != kOtcryptoKeyModeX25519) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.key_mode, kOtcryptoKeyModeX25519);

  if (launder32(private_key->config.hw_backed) == kHardenedBoolFalse) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);
    HARDENED_TRY(
        curve25519_csrng_keyblob_generate(private_key, kOtcryptoKeyModeX25519));
  } else if (launder32(private_key->config.hw_backed) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolTrue);
  } else {
    return OTCRYPTO_BAD_ARGS;
  }

  HARDENED_TRY(
      otcrypto_x25519_public_key_from_private_async_start(private_key));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_x25519_keygen_async_finalize(
    otcrypto_blinded_key_t *private_key, otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_X25519_KEYGEN_ASYNC_FINALIZE);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (private_key == NULL || private_key->keyblob == NULL ||
      public_key == NULL || public_key->key == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  HARDENED_TRY(
      curve25519_private_key_length_check(private_key, kOtcryptoKeyModeX25519));
  HARDENED_TRY(
      otcrypto_x25519_public_key_from_private_async_finalize(public_key));
  otcrypto_cmvp_end_service();
  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_x25519_public_key_from_private_async_start(
    const otcrypto_blinded_key_t *private_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_X25519_PUBLIC_KEY_FROM_PRIVATE_ASYNC_START);
  OTCRYPTO_LOCKED_STATE_CHECK();
  // Check the private key.
  HARDENED_TRY(
      curve25519_private_key_length_check(private_key, kOtcryptoKeyModeX25519));

  if (launder32(private_key->config.hw_backed) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolTrue);
    hardened_bool_t should_wipe __attribute__((cleanup(sideload_wipe_guard))) =
        kHardenedBoolTrue;

    HARDENED_TRY(keyblob_sideload_key_otbn(private_key));
    HARDENED_TRY(curve25519_x25519_keygen_sideload_start());
    should_wipe = kHardenedBoolFalse;
    return otcrypto_eval_exit(OTCRYPTO_OK);
  } else if (private_key->config.hw_backed == kHardenedBoolFalse) {
    curve25519_masked_scalar_t private_scalar;
    HARDENED_TRY(load_private_scalar(private_key, &private_scalar));

    HARDENED_TRY(curve25519_x25519_keygen_start(&private_scalar));

    hardened_memshred((uint32_t *)&private_scalar,
                      kCurve25519MaskedScalarTotalShareWords);

    return otcrypto_eval_exit(OTCRYPTO_OK);
  }

  // COVERAGE (MISSING) Invalid hw_backed boolean value is not covered.
  return OTCRYPTO_BAD_ARGS;
}

otcrypto_status_t otcrypto_x25519_public_key_from_private_async_finalize(
    otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(
      OTCRYPTO_FUNCTION_X25519_PUBLIC_KEY_FROM_PRIVATE_ASYNC_FINALIZE);
  OTCRYPTO_LOCKED_STATE_CHECK();
  hardened_bool_t should_wipe __attribute__((cleanup(sideload_wipe_guard))) =
      kHardenedBoolTrue;
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (public_key == NULL || public_key->key == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  if (launder32(public_key->key_mode) != kOtcryptoKeyModeX25519 ||
      public_key->key_length != kCurve25519KeyBytes) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(public_key->key_mode, kOtcryptoKeyModeX25519);

  HARDENED_TRY_WIPE_DMEM(curve25519_x25519_keygen_finalize(public_key->key));
  public_key->checksum = otcrypto_integrity_unblinded_checksum(public_key);
  should_wipe = kHardenedBoolFalse;
  // Clear the OTBN sideload slot (in case the seed was sideloaded).
  return otcrypto_eval_exit(keymgr_sideload_clear_otbn());
}

otcrypto_status_t otcrypto_x25519_async_start(
    const otcrypto_blinded_key_t *private_key,
    const otcrypto_unblinded_key_t *public_key) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_X25519_ASYNC_START);
  OTCRYPTO_LOCKED_STATE_CHECK();
  // Check the private key.
  HARDENED_TRY(
      curve25519_private_key_length_check(private_key, kOtcryptoKeyModeX25519));
  // Check the public key.
  HARDENED_TRY(
      curve25519_public_key_length_check(public_key, kOtcryptoKeyModeX25519));

  if (launder32(private_key->config.hw_backed) == kHardenedBoolTrue) {
    HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolTrue);
    hardened_bool_t should_wipe __attribute__((cleanup(sideload_wipe_guard))) =
        kHardenedBoolTrue;

    HARDENED_TRY(keyblob_sideload_key_otbn(private_key));
    HARDENED_TRY(curve25519_x25519_sideload_start(public_key->key));
    should_wipe = kHardenedBoolFalse;
    return otcrypto_eval_exit(OTCRYPTO_OK);
  } else if (private_key->config.hw_backed == kHardenedBoolFalse) {
    curve25519_masked_scalar_t private_scalar;
    HARDENED_TRY(load_private_scalar(private_key, &private_scalar));

    HARDENED_TRY(curve25519_x25519_start(&private_scalar, public_key->key));

    hardened_memshred((uint32_t *)&private_scalar,
                      kCurve25519MaskedScalarTotalShareWords);

    return otcrypto_eval_exit(OTCRYPTO_OK);
  }

  // COVERAGE (MISSING) Invalid hw_backed boolean value is not covered.
  return OTCRYPTO_BAD_ARGS;
}

otcrypto_status_t otcrypto_x25519_async_finalize(
    otcrypto_blinded_key_t *shared_secret) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_X25519_ASYNC_FINALIZE);
  OTCRYPTO_LOCKED_STATE_CHECK();
  hardened_bool_t should_wipe __attribute__((cleanup(sideload_wipe_guard))) =
      kHardenedBoolTrue;
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (shared_secret == NULL || shared_secret->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  if (shared_secret->config.hw_backed != kHardenedBoolFalse ||
      shared_secret->config.key_length != kCurve25519KeyBytes) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_TRY(keyblob_ensure_xor_masked(shared_secret->config));

  uint32_t *share0;
  uint32_t *share1;
  HARDENED_TRY(keyblob_to_shares(shared_secret, &share0, &share1));

  // Randomize the output before computing it.
  hardened_memshred(shared_secret->keyblob,
                    keyblob_num_words(shared_secret->config));

  uint32_t shares[kCurve25519MaskedPointWords];
  hardened_memshred(shares, kCurve25519MaskedPointWords);
  HARDENED_TRY_WIPE_DMEM(curve25519_x25519_finalize(shares));

  HARDENED_TRY(hardened_memcpy(share0, shares, kCurve25519PointWords));
  HARDENED_TRY(hardened_memcpy(share1, &shares[kCurve25519PointWords],
                               kCurve25519PointWords));
  HARDENED_CHECK_EQ(hardened_memeq(shares, share0, kCurve25519PointWords),
                    kHardenedBoolTrue);

  shared_secret->checksum = otcrypto_integrity_blinded_checksum(shared_secret);

  hardened_memshred(shares, kCurve25519MaskedPointWords);
  should_wipe = kHardenedBoolFalse;

  // Clear the OTBN sideload slot (in case the seed was sideloaded).
  return otcrypto_eval_exit(keymgr_sideload_clear_otbn());
}

enum {
  // ECC keyblobs allocate 64 extra bits (2 words) per share.
  kCurve25519KeyblobShareWords = kCurve25519MaskedScalarShareWords + 2,
};

otcrypto_status_t otcrypto_curve25519_private_key_import(
    otcrypto_const_word32_buf_t share0, otcrypto_const_word32_buf_t share1,
    otcrypto_blinded_key_t *private_key) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (share0.data == NULL || share1.data == NULL || private_key == NULL ||
      private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  if (share0.len != kCurve25519KeyblobShareWords ||
      share1.len != kCurve25519KeyblobShareWords) {
    return OTCRYPTO_BAD_ARGS;
  }

  if (private_key->config.key_mode != kOtcryptoKeyModeEd25519 &&
      private_key->config.key_mode != kOtcryptoKeyModeX25519) {
    return OTCRYPTO_BAD_ARGS;
  }

  if (launder32(private_key->config.hw_backed) != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);

  if (private_key->config.key_length != kCurve25519KeyBytes ||
      private_key->keyblob_length !=
          keyblob_num_words(private_key->config) * sizeof(uint32_t)) {
    return OTCRYPTO_BAD_ARGS;
  }

  HARDENED_TRY(keyblob_from_shares(share0.data, share1.data,
                                   private_key->config, private_key->keyblob));

  private_key->checksum = otcrypto_integrity_blinded_checksum(private_key);
  return eval_exit_non_service(OTCRYPTO_OK);
}

otcrypto_status_t otcrypto_curve25519_private_key_export(
    const otcrypto_blinded_key_t *private_key, otcrypto_word32_buf_t *share0,
    otcrypto_word32_buf_t *share1) {
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (share0 == NULL || share0->data == NULL || share1 == NULL ||
      share1->data == NULL || private_key == NULL ||
      private_key->keyblob == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  if (share0->len != kCurve25519KeyblobShareWords ||
      share1->len != kCurve25519KeyblobShareWords) {
    return OTCRYPTO_BAD_ARGS;
  }

  if (private_key->config.key_mode != kOtcryptoKeyModeEd25519 &&
      private_key->config.key_mode != kOtcryptoKeyModeX25519) {
    return OTCRYPTO_BAD_ARGS;
  }

  if (launder32(private_key->config.hw_backed) != kHardenedBoolFalse) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.hw_backed, kHardenedBoolFalse);

  if (launder32(private_key->config.exportable) != kHardenedBoolTrue) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_EQ(private_key->config.exportable, kHardenedBoolTrue);

  HARDENED_TRY(curve25519_private_key_length_check(
      private_key, private_key->config.key_mode));

  hardened_memshred(share0->data, kCurve25519KeyblobShareWords);
  hardened_memshred(share1->data, kCurve25519KeyblobShareWords);

  uint32_t *keyblob_share0;
  uint32_t *keyblob_share1;
  HARDENED_TRY(
      keyblob_to_shares(private_key, &keyblob_share0, &keyblob_share1));
  HARDENED_TRY(hardened_memcpy(share0->data, keyblob_share0,
                               kCurve25519KeyblobShareWords));
  HARDENED_TRY(hardened_memcpy(share1->data, keyblob_share1,
                               kCurve25519KeyblobShareWords));

  return eval_exit_non_service(OTCRYPTO_OK);
}
