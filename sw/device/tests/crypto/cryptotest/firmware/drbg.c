// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/include/drbg.h"

#include "sw/device/lib/base/math.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/ujson_ottf.h"
#include "sw/device/lib/ujson/ujson.h"
#include "sw/device/tests/crypto/cryptotest/json/drbg_commands.h"

enum {
  /**
   * CTR_DRBG (AES-256, no derivation function) seed length in bytes. The
   * CSRNG hardware consumes exactly this many bytes of seed material and all
   * additional inputs are zero-padded to this length (SP 800-90Ar1 10.2.1).
   */
  kDrbgSeedBytes = (256 + 128) / 8,
  kDrbgMaxOutputWords = DRBG_CMD_MAX_OUTPUT_BYTES / sizeof(uint32_t),
};

static_assert(DRBG_CMD_MAX_ENTROPY_BYTES == kDrbgSeedBytes,
              "Entropy buffer must hold exactly one seed.");
static_assert(DRBG_CMD_MAX_PERSONALIZATION_STRING_BYTES <= kDrbgSeedBytes,
              "Personalization string must fit in one seed.");
static_assert(DRBG_CMD_MAX_ADDITIONAL_INPUT_BYTES <= kDrbgSeedBytes,
              "Additional input must fit in one seed.");
static_assert(DRBG_CMD_MAX_OUTPUT_BYTES % sizeof(uint32_t) == 0,
              "Output buffer must be a whole number of words.");

/**
 * Converts an SP 800-90A bit string to the CSRNG seed layout.
 *
 * The host sends all DRBG inputs in ACVP/NIST order (most significant byte
 * first). Values shorter than the seed length are zero-padded on the right
 * (SP 800-90Ar1 10.2.1.3.1 / 10.2.1.4.1 / 10.2.1.5.1), then the whole seed is
 * byte-reversed because the CSRNG seed/adata words are consumed least
 * significant word first (see `entropy_csrng_kat()`).
 *
 * @param in Input bit string, `in_len` bytes, MSB first.
 * @param in_len Length of `in`; must be at most `kDrbgSeedBytes`.
 * @param[out] out Seed-sized buffer in CSRNG layout.
 */
static status_t to_csrng_seed(const uint8_t *in, size_t in_len,
                              uint8_t out[kDrbgSeedBytes]) {
  if (in_len > kDrbgSeedBytes) {
    LOG_ERROR("DRBG input too long: %d bytes", (uint32_t)in_len);
    return INVALID_ARGUMENT();
  }
  memset(out, 0, kDrbgSeedBytes);
  for (size_t i = 0; i < in_len; ++i) {
    out[kDrbgSeedBytes - 1 - i] = in[i];
  }
  return OK_STATUS();
}

/**
 * Prepares an additional-input buffer for reseed/generate.
 *
 * An empty additional input must stay empty (length 0) so the CSRNG skips the
 * optional pre-generate Update, exactly as SP 800-90Ar1 10.2.1.5.1 step 2
 * does for a Null additional input; a non-empty one is padded to seedlen.
 *
 * @param in Input bit string, `in_len` bytes, MSB first.
 * @param in_len Length of `in`.
 * @param[out] buf Seed-sized buffer in CSRNG layout.
 * @param[out] buf_len Number of bytes of `buf` to pass to the cryptolib.
 */
static status_t prep_additional_input(const uint8_t *in, size_t in_len,
                                      uint8_t buf[kDrbgSeedBytes],
                                      size_t *buf_len) {
  TRY(to_csrng_seed(in, in_len, buf));
  *buf_len = in_len == 0 ? 0 : kDrbgSeedBytes;
  return OK_STATUS();
}

status_t handle_drbg(ujson_t *uj) {
  cryptotest_drbg_input_t uj_input;
  // Deserialize test arguments from UART
  TRY(ujson_deserialize_cryptotest_drbg_input_t(uj, &uj_input));

  // SP 800-90Ar1 CTR_DRBG without a derivation function takes exactly seedlen
  // bits of entropy input (no nonce).
  if (uj_input.entropy_len != kDrbgSeedBytes ||
      (uj_input.reseed && uj_input.reseed_entropy_len != kDrbgSeedBytes)) {
    LOG_ERROR("DRBG entropy input must be %d bytes", kDrbgSeedBytes);
    return INVALID_ARGUMENT();
  }
  if (uj_input.output_len == 0 ||
      uj_input.output_len > DRBG_CMD_MAX_OUTPUT_BYTES) {
    LOG_ERROR("Unsupported DRBG output length: %d",
              (uint32_t)uj_input.output_len);
    return INVALID_ARGUMENT();
  }

  // Entropy input, personalization string (instantiate).
  uint8_t entropy_buf[kDrbgSeedBytes];
  TRY(to_csrng_seed(uj_input.entropy, uj_input.entropy_len, entropy_buf));
  otcrypto_const_byte_buf_t entropy = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, entropy_buf, sizeof(entropy_buf));
  // The personalization string is XORed into the seed, so zero padding is a
  // no-op and the full padded buffer can always be passed.
  uint8_t perso_buf[kDrbgSeedBytes];
  TRY(to_csrng_seed(uj_input.personalization_string,
                    uj_input.personalization_string_len, perso_buf));
  otcrypto_const_byte_buf_t perso_string = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, perso_buf, sizeof(perso_buf));

  // Entropy input and additional input (reseed).
  uint8_t reseed_entropy_buf[kDrbgSeedBytes];
  memset(reseed_entropy_buf, 0, sizeof(reseed_entropy_buf));
  if (uj_input.reseed) {
    TRY(to_csrng_seed(uj_input.reseed_entropy, uj_input.reseed_entropy_len,
                      reseed_entropy_buf));
  }
  otcrypto_const_byte_buf_t reseed_entropy =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, reseed_entropy_buf,
                        sizeof(reseed_entropy_buf));
  uint8_t reseed_addl_buf[kDrbgSeedBytes];
  size_t reseed_addl_len;
  TRY(prep_additional_input(uj_input.reseed_additional_input,
                            uj_input.reseed_additional_input_len,
                            reseed_addl_buf, &reseed_addl_len));
  otcrypto_const_byte_buf_t reseed_addl = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, reseed_addl_buf, reseed_addl_len);

  // Additional inputs for the two generate calls.
  uint8_t addl_1_buf[kDrbgSeedBytes];
  uint8_t addl_2_buf[kDrbgSeedBytes];
  size_t addl_1_len;
  size_t addl_2_len;
  TRY(prep_additional_input(uj_input.additional_input_1,
                            uj_input.additional_input_1_len, addl_1_buf,
                            &addl_1_len));
  TRY(prep_additional_input(uj_input.additional_input_2,
                            uj_input.additional_input_2_len, addl_2_buf,
                            &addl_2_len));
  otcrypto_const_byte_buf_t addl_1 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, addl_1_buf, addl_1_len);
  otcrypto_const_byte_buf_t addl_2 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, addl_2_buf, addl_2_len);

  // Output buffers. The CSRNG returns whole 128-bit blocks; request whole
  // words and truncate when serializing.
  size_t output_words = ceil_div(uj_input.output_len, sizeof(uint32_t));
  uint32_t discard_data[kDrbgMaxOutputWords];
  uint32_t output_data[kDrbgMaxOutputWords];
  otcrypto_word32_buf_t discard =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, discard_data, output_words);
  otcrypto_word32_buf_t output =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, output_data, output_words);

  // Start from a clean SW CSRNG instance; the result is ignored because the
  // instance may legitimately not be instantiated yet.
  (void)otcrypto_drbg_uninstantiate();

  // Instantiate DRBG system. We cannot use the FIPS-compliant APIs
  // because the test vector specifies an entropy string to use.
  TRY(otcrypto_drbg_manual_instantiate(&entropy, &perso_string));

  // Reseed if the test says we need to
  if (uj_input.reseed) {
    TRY(otcrypto_drbg_manual_reseed(&reseed_entropy, &reseed_addl));
  }

  // First generate call: ACVP requires `returnedBitsLen` bits to be generated
  // here, but they are discarded.
  TRY(otcrypto_drbg_manual_generate(&addl_1, &discard));

  // Second generate call: its output is the test result.
  TRY(otcrypto_drbg_manual_generate(&addl_2, &output));

  // Uninstantiate the known-seed instance and re-instantiate the SW instance
  // from the entropy source so later commands get a normally seeded DRBG.
  TRY(otcrypto_drbg_uninstantiate());
  otcrypto_const_byte_buf_t empty =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, perso_buf, 0);
  TRY(otcrypto_drbg_instantiate(&empty));

  // `otcrypto_drbg_manual_generate` returns each word in NIST order (most
  // significant word of each 128-bit block first); serialize every word
  // big-endian so the host receives the ACVP `returnedBits` byte string.
  cryptotest_drbg_output_t uj_output = {
      .output_len = uj_input.output_len,
  };
  for (size_t i = 0; i < uj_input.output_len; ++i) {
    uj_output.output[i] =
        (uint8_t)(output_data[i / sizeof(uint32_t)] >>
                  (8 * (sizeof(uint32_t) - 1 - i % sizeof(uint32_t))));
  }

  // Send output to host via UART
  RESP_OK(ujson_serialize_cryptotest_drbg_output_t, uj, &uj_output);
  return OK_STATUS(0);
}
