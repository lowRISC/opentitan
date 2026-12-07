// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/include/drbg.h"

#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/crypto/drivers/entropy.h"
#include "sw/device/lib/crypto/impl/cmvp.h"
#include "sw/device/lib/crypto/impl/state.h"
#include "sw/device/lib/crypto/impl/status.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('r', 'b', 'g')

/**
 * Construct seed material for the CSRNG.
 *
 * Returns `OTCRYPTO_BAD_ARGS` if the provided value is longer than the entropy
 * complex can absorb. If the value is non-empty and shorter, it is right-padded
 * with zeroes to 384 bits.
 *
 * This operation is not constant-time relative to `value.len`.
 *
 * @param value Seed data.
 * @param[out] seed_material Resulting entropy complex seed.
 * @return OK or error.
 */
static status_t seed_material_construct(
    const otcrypto_const_byte_buf_t *value,
    entropy_seed_material_t *seed_material) {
  if (value == NULL) {
    seed_material->len = 0;
    return OTCRYPTO_OK;
  }
  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(value));
  if (value->len == 0) {
    seed_material->len = 0;
    return OTCRYPTO_OK;
  }
  if (value->len > kEntropySeedBytes) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Right-pad with zeroes to a full 384-bit seed per NIST SP 800-90A.
  seed_material->len = kEntropySeedWords;
  size_t zero_bytes = kEntropySeedBytes - value->len;
  memset(seed_material->data, 0, zero_bytes);

  // Copy seed data.
  if (misalignment32_of((uintptr_t)value->data) == 0 &&
      value->len % sizeof(uint32_t) == 0) {
    size_t nwords = value->len / sizeof(uint32_t);
    size_t zero_words = kEntropySeedWords - nwords;
    // The data buffer is word-aligned and the data length is a multiple of the
    // word size. We can use the SCA hardened memcpy.
    HARDENED_TRY(hardened_memcpy(seed_material->data + zero_words,
                                 (const uint32_t *)value->data, nwords));
  } else {
    unsigned char *dest_bytes =
        ((unsigned char *)seed_material->data) + zero_bytes;
    // The data buffer is not word-aligned or not a multiple of the word size.
    // Use randomized_bytecopy to reduce SCA leakage.
    HARDENED_TRY(randomized_bytecopy(dest_bytes, value->data, value->len));
    // Check whether a FI tampered copying the bytes.
    HARDENED_CHECK_EQ(consttime_memeq_byte(value->data, dest_bytes, value->len),
                      kHardenedBoolTrue);
  }

  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(value));
  HARDENED_CHECK_EQ(seed_material->len, kEntropySeedWords);

  return OTCRYPTO_OK;
}

/**
 * XOR the entropy seed with another value.
 *
 * Returns `OTCRYPTO_BAD_ARGS` if the provided value is longer than the seed.
 * If the value is shorter, it is right-padded with zeroes before XORing.
 *
 * This operation is not constant-time relative to `value.len`.
 *
 * @param value Value to XOR with seed data.
 * @param seed_material Entropy complex seed, modified in-place.
 * @return OK or error.
 */
static otcrypto_status_t seed_material_xor(
    const otcrypto_const_byte_buf_t *value,
    entropy_seed_material_t *seed_material) {
  if (value == NULL) {
    return OTCRYPTO_OK;
  }
  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(value));
  if (value->len == 0) {
    return OTCRYPTO_OK;
  }
  if (value->len > kEntropySeedBytes) {
    return OTCRYPTO_BAD_ARGS;
  }

  // Construct right-padded seed material for SCA-hardened word XOR.
  entropy_seed_material_t value_seed;
  HARDENED_TRY(seed_material_construct(value, &value_seed));
  HARDENED_CHECK_EQ(value_seed.len, kEntropySeedWords);
  HARDENED_CHECK_EQ(seed_material->len, kEntropySeedWords);

  // XOR with seed value.
  HARDENED_TRY(hardened_xor_in_place(seed_material->data, value_seed.data,
                                     kEntropySeedWords));
  hardened_memshred(value_seed.data, ARRAYSIZE(value_seed.data));

  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(value));

  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_drbg_instantiate(
    const otcrypto_const_byte_buf_t *perso_string) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_DRBG_INSTANTIATE);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  // Check for NULL pointers or bad length.
  if (perso_string != NULL && perso_string->len != 0 &&
      perso_string->data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  entropy_seed_material_t seed_material;
  hardened_memshred(seed_material.data, ARRAYSIZE(seed_material.data));
  HARDENED_TRY(seed_material_construct(perso_string, &seed_material));

  return otcrypto_eval_exit(entropy_csrng_instantiate(
      /*disable_trng_input=*/kHardenedBoolFalse, &seed_material));
}

otcrypto_status_t otcrypto_drbg_reseed(
    const otcrypto_const_byte_buf_t *additional_input) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_DRBG_RESEED);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  // Check for NULL pointers or bad length.
  if (additional_input == NULL ||
      (additional_input->len != 0 && additional_input->data == NULL)) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  entropy_seed_material_t seed_material;
  hardened_memshred(seed_material.data, ARRAYSIZE(seed_material.data));
  HARDENED_TRY(seed_material_construct(additional_input, &seed_material));

  return otcrypto_eval_exit(entropy_csrng_reseed(
      /*disable_trng_input=*/kHardenedBoolFalse, &seed_material));
}

otcrypto_status_t otcrypto_drbg_manual_instantiate(
    const otcrypto_const_byte_buf_t *entropy,
    const otcrypto_const_byte_buf_t *perso_string) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_DRBG_MANUAL_INSTANTIATE);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  // Check for NULL pointers or bad length.
  if (perso_string == NULL ||
      (perso_string->len != 0 && perso_string->data == NULL)) {
    return OTCRYPTO_BAD_ARGS;
  }
  if (entropy == NULL || entropy->data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  if (entropy->len != kEntropySeedBytes) {
    return OTCRYPTO_BAD_ARGS;
  }

  entropy_seed_material_t seed_material;
  HARDENED_TRY(seed_material_construct(entropy, &seed_material));
  HARDENED_TRY(seed_material_xor(perso_string, &seed_material));

  HARDENED_CHECK_EQ(seed_material.len, kEntropySeedWords);

  return otcrypto_eval_exit(entropy_csrng_instantiate(
      /*disable_trng_input=*/kHardenedBoolTrue, &seed_material));
}

otcrypto_status_t otcrypto_drbg_manual_reseed(
    const otcrypto_const_byte_buf_t *entropy,
    const otcrypto_const_byte_buf_t *additional_input) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_DRBG_MANUAL_RESEED);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  // Check for NULL pointers or bad length.
  if (additional_input == NULL ||
      (additional_input->len != 0 && additional_input->data == NULL)) {
    return OTCRYPTO_BAD_ARGS;
  }
  if (entropy == NULL || entropy->data == NULL) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif
  if (entropy->len != kEntropySeedBytes) {
    return OTCRYPTO_BAD_ARGS;
  }

  entropy_seed_material_t seed_material;
  HARDENED_TRY(seed_material_construct(entropy, &seed_material));
  HARDENED_TRY(seed_material_xor(additional_input, &seed_material));

  HARDENED_CHECK_EQ(seed_material.len, kEntropySeedWords);

  return otcrypto_eval_exit(entropy_csrng_reseed(
      /*disable_trng_input=*/kHardenedBoolTrue, &seed_material));
}

/**
 * Common function for random-bit generation.
 *
 * Used for both `otcrypto_drbg_generate` and `otcrypto_drbg_manual_generate`,
 * which have the same implementation except for one flag that determines
 * whether we check that the flag for FIPS compatibility is true.
 *
 * @param additional_input Additional input to DRBG
 * @param fips_check Whether to check FIPS hardware flags
 * @param[out] drbg_output Buffer for output
 * @return Result status; OK or error
 */
OT_ALWAYS_INLINE
static otcrypto_status_t generate(
    hardened_bool_t fips_check,
    const otcrypto_const_byte_buf_t *additional_input,
    otcrypto_word32_buf_t *drbg_output) {
  if (launder32(drbg_output->len) != 0) {
    entropy_seed_material_t seed_material;
    HARDENED_TRY(seed_material_construct(additional_input, &seed_material));
    HARDENED_TRY(entropy_csrng_generate(&seed_material, drbg_output->data,
                                        drbg_output->len, fips_check));
  } else {
    HARDENED_CHECK_EQ(drbg_output->len, 0);
  }
  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(drbg_output));

  return OTCRYPTO_OK;
}

otcrypto_status_t otcrypto_drbg_generate(
    const otcrypto_const_byte_buf_t *additional_input,
    otcrypto_word32_buf_t *drbg_output) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_DRBG_GENERATE);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (additional_input == NULL || drbg_output == NULL ||
      (additional_input->len != 0 && additional_input->data == NULL) ||
      (drbg_output->len != 0 && drbg_output->data == NULL)) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  // Randomize destination buffer.
  hardened_memshred(drbg_output->data, drbg_output->len);

  return otcrypto_eval_exit(generate(/*fips_check=*/kHardenedBoolTrue,
                                     additional_input, drbg_output));
}

otcrypto_status_t otcrypto_drbg_manual_generate(
    const otcrypto_const_byte_buf_t *additional_input,
    otcrypto_word32_buf_t *drbg_output) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_DRBG_MANUAL_GENERATE);
  OTCRYPTO_LOCKED_STATE_CHECK();
#ifndef OTCRYPTO_DISABLE_NULL_CHECKS
  if (additional_input == NULL || drbg_output == NULL ||
      (additional_input->len != 0 && additional_input->data == NULL) ||
      (drbg_output->len != 0 && drbg_output->data == NULL)) {
    return OTCRYPTO_BAD_ARGS;
  }
#endif

  return otcrypto_eval_exit(generate(/*fips_check=*/kHardenedBoolFalse,
                                     additional_input, drbg_output));
}

otcrypto_status_t otcrypto_drbg_uninstantiate(void) {
  OTCRYPTO_SET_CMVP_INDICATOR(OTCRYPTO_FUNCTION_DRBG_UNINSTANTIATE);
  OTCRYPTO_LOCKED_STATE_CHECK();
  return otcrypto_eval_exit(entropy_csrng_uninstantiate());
}
