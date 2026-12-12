// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdalign.h>
#include <stdbool.h>
#include <stdint.h>

#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/base/status.h"
#include "sw/device/lib/runtime/hart.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/runtime/print.h"
#include "sw/device/lib/testing/hexstr.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/error.h"

#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

// From: http://www.abrahamlincolnonline.org/lincoln/speeches/gettysburg.htm
static alignas(uint32_t) const char kGettysburgPrelude[] =
    "Four score and seven years ago our fathers brought forth on this "
    "continent, a new nation, conceived in Liberty, and dedicated to the "
    "proposition that all men are created equal.";

enum {
  kSha256BlockBits = 512,
  kSha256BlockBytes = kSha256BlockBits / 8,
  kSha384BlockBits = 1024,
  kSha384BlockBytes = kSha384BlockBits / 8,
  kGettysburgPreludeSize = sizeof(kGettysburgPrelude),
};

// The following shell command will produce the sha256sum and convert the
// digest into valid C hexadecimal constants:
//
// $ echo -n "Four score and seven years ago our fathers brought forth on this
// continent, a new nation, conceived in Liberty, and dedicated to the
// proposition that all men are created equal." |
//     sha256sum - | cut -f1 -d' ' | sed -e "s/......../0x&,\n/g" | tac
//
static const uint32_t kGettysburgDigest[] = {
    0x8b8cc7ba, 0xe29f6ac0, 0xeb3dd433, 0x420ec587,
    0x96c324ed, 0x775708a3, 0x0f9034cd, 0x1e6fd403,
};

/*
 * For the big-endian version of the test, we use the unmodified output of
 * sha256sum:
 *
 $ echo -n "Four score and seven years ago our fathers brought forth on this\
 continent, a new nation, conceived in Liberty, and dedicated to the\
 proposition that all men are created equal." | sha256sum -

 1e6fd4030f9034cd775708a396c324ed420ec587eb3dd433e29f6ac08b8cc7ba  -
 */
static const char kGettysburgDigestBigEndian[] =
    "1e6fd4030f9034cd775708a396c324ed420ec587eb3dd433e29f6ac08b8cc7ba";

// The following shell command produces the SHA-384 digest in natural
// FIPS 180-4 big-endian byte order:
//
// $ echo -n "Four score and seven years ago our fathers brought forth on this \
// continent, a new nation, conceived in Liberty, and dedicated to the \
// proposition that all men are created equal." | sha384sum -
static const char kGettysburgSha384DigestBigEndian[] =
    "e374353ec80a030059ff409f94615e3a08d91c90b43efbd1"
    "95875a2b1176711931527cfa83edf30384b22e3da6ca566d";

/**
 * @brief Prints a single word comparison between a computed digest and the
 * expected digest.
 * @param index          The current word index being printed.
 * @param computed_word  The 32-bit word from the calculated digest.
 * @param expected_word  The 32-bit word from the gold standard digest.
 */
static void print_digest_word_mismatch(int index, uint32_t computed_word,
                                       uint32_t expected_word) {
  LOG_INFO("word[%d] = 0x%08x, exp. digest word[%d] = 0x%08x", index,
           computed_word, index, expected_word);
}

rom_error_t hmac_sha256_test(void) {
  hmac_digest_t digest;
  hmac_sha256(kGettysburgPrelude, sizeof(kGettysburgPrelude) - 1, &digest);

  const size_t len = ARRAYSIZE(digest.digest);
  for (int i = 0; i < len; ++i) {
    if (digest.digest[i] != kGettysburgDigest[i]) {
      print_digest_word_mismatch(i, digest.digest[i], kGettysburgDigest[i]);
      return kErrorUnknown;
    }
  }
  return kErrorOk;
}

static const hmac_key_t kHmacKey = {.key = {0x11112222, 0x33334444, 0x55556666,
                                            0x77778888, 0x9999aaaa, 0xbbbbcccc,
                                            0xddddeeee, 0xffff0000}};

// The following shell command will produce the HMAC-SHA256 digest, and convert
// it into valid C hexadecimal constants:
//
// $ echo -n "Four score and seven years ago our fathers brought forth on this
// continent, a new nation, conceived in Liberty, and dedicated to the
// proposition that all men are created equal." | openssl dgst \
//     -sha256 -mac HMAC -macopt \
//     hexkey:111122223333444455556666777788889999aaaabbbbccccddddeeeeffff0000 \
//     | cut -f2 -d' ' | sed -e "s/......../0x&,\n/g" | tac
static const uint32_t kGettysburgHmacSha256Digest[] = {
    0xa63131bc, 0xeb1cb98b, 0xa0888a13, 0x497f2087,
    0xb54e0af5, 0x9d85e15b, 0xa9a3bafe, 0x9d115197,
};

// The unaligned version of the kGettysburgPrelude is used to test
typedef struct unalignedhash {
  char unused;
  const char payload[kGettysburgPreludeSize];
} unalignedhash_t;

// This structure is used to ensure that the kGettysburgPrelude is not aligned
// on a 4-byte boundary
static const alignas(uint32_t) unalignedhash_t kGettysburgPreludeUnaligned = {
    .payload =
        "Four score and seven years ago our fathers brought forth on this "
        "continent, a new nation, conceived in Liberty, and dedicated to the "
        "proposition that all men are created equal.",
};

rom_error_t hmac_hmac_sha256_test(void) {
  hmac_digest_t digest;
  sc_hmac_hmac_sha256(kGettysburgPrelude, sizeof(kGettysburgPrelude) - 1,
                      kHmacKey,
                      /*big_endian_digest=*/false, &digest);
  const size_t len = ARRAYSIZE(digest.digest);
  for (int i = 0; i < len; ++i) {
    if (digest.digest[i] != kGettysburgHmacSha256Digest[i]) {
      print_digest_word_mismatch(i, digest.digest[i],
                                 kGettysburgHmacSha256Digest[i]);
      return kErrorUnknown;
    }
  }
  return kErrorOk;
}

rom_error_t hmac_hmac_sha256_unaligned_test(void) {
  hmac_digest_t digest;
  sc_hmac_hmac_sha256(kGettysburgPreludeUnaligned.payload,
                      sizeof(kGettysburgPreludeUnaligned.payload) - 1, kHmacKey,
                      /*big_endian_digest=*/false, &digest);
  const size_t len = ARRAYSIZE(digest.digest);
  for (int i = 0; i < len; ++i) {
    if (digest.digest[i] != kGettysburgHmacSha256Digest[i]) {
      print_digest_word_mismatch(i, digest.digest[i],
                                 kGettysburgHmacSha256Digest[i]);
      return kErrorUnknown;
    }
  }
  return kErrorOk;
}

rom_error_t hmac_process_nowait_test(void) {
  hmac_digest_t digest;
  hmac_sha256_init();
  hmac_sha256_update(kGettysburgPrelude, sizeof(kGettysburgPrelude) - 1);
  hmac_sha256_process();
  hmac_sha256_final(&digest);

  const size_t len = ARRAYSIZE(digest.digest);
  for (int i = 0; i < len; ++i) {
    if (digest.digest[i] != kGettysburgDigest[i]) {
      print_digest_word_mismatch(i, digest.digest[i], kGettysburgDigest[i]);
      return kErrorUnknown;
    }
  }
  return kErrorOk;
}

rom_error_t hmac_process_wait_test(void) {
  hmac_digest_t digest;
  hmac_sha256_init();
  hmac_sha256_update(kGettysburgPrelude, sizeof(kGettysburgPrelude) - 1);
  hmac_sha256_process();
  // Wait for 1ms (1000 us).
  busy_spin_micros(1000);
  hmac_sha256_final(&digest);

  const size_t len = ARRAYSIZE(digest.digest);
  for (int i = 0; i < len; ++i) {
    if (digest.digest[i] != kGettysburgDigest[i]) {
      print_digest_word_mismatch(i, digest.digest[i], kGettysburgDigest[i]);
      return kErrorUnknown;
    }
  }
  return kErrorOk;
}

rom_error_t hmac_truncated_test(void) {
  uint32_t digest[3];
  hmac_sha256_init();
  hmac_sha256_update(kGettysburgPrelude, sizeof(kGettysburgPrelude) - 1);
  hmac_sha256_process();
  hmac_sha256_final_truncated(digest, ARRAYSIZE(digest));

  const size_t len = ARRAYSIZE(digest);
  for (int i = 0; i < len; ++i) {
    if (digest[i] != kGettysburgDigest[i]) {
      print_digest_word_mismatch(i, digest[i], kGettysburgDigest[i]);
      return kErrorUnknown;
    }
  }
  return kErrorOk;
}

rom_error_t hmac_bigendian_test(void) {
  uint32_t result[8];
  hexstr_decode(&result, sizeof(result), kGettysburgDigestBigEndian);

  hmac_digest_t digest;
  hmac_sha256_configure(true);
  hmac_sha256_start();
  hmac_sha256_update(kGettysburgPrelude, sizeof(kGettysburgPrelude) - 1);
  hmac_sha256_process();
  hmac_sha256_final(&digest);

  const size_t len = ARRAYSIZE(digest.digest);
  for (int i = 0; i < len; ++i) {
    if (digest.digest[i] != result[i]) {
      print_digest_word_mismatch(i, digest.digest[i], result[i]);
      return kErrorUnknown;
    }
  }
  return kErrorOk;
}

rom_error_t hmac_bigendian_truncated_test(void) {
  uint32_t result[8];
  hexstr_decode(&result, sizeof(result), kGettysburgDigestBigEndian);

  hmac_sha256_configure(true);
  hmac_sha256_start();
  hmac_sha256_update(kGettysburgPrelude, sizeof(kGettysburgPrelude) - 1);
  hmac_sha256_process();
  uint32_t digest[3];
  hmac_sha256_final_truncated(digest, ARRAYSIZE(digest));

  const size_t len = ARRAYSIZE(digest);
  for (int i = 0; i < len; ++i) {
    if (digest[i] != result[i]) {
      print_digest_word_mismatch(i, digest[i], result[i]);
      return kErrorUnknown;
    }
  }
  return kErrorOk;
}

static_assert(sizeof(kGettysburgPrelude) - 1 > kSha256BlockBytes,
              "Test assumes that the test message is longer than a SHA-256 "
              "message block.");
rom_error_t hmac_save_restore_test(void) {
  // Start a little-endian computation with the first block of input.
  unsigned char *input = (unsigned char *)kGettysburgPrelude;
  size_t remaining_input_len = sizeof(kGettysburgPrelude) - 1;
  hmac_sha256_init();
  hmac_sha256_update(input, kSha256BlockBytes);
  input += kSha256BlockBytes;
  remaining_input_len -= kSha256BlockBytes;

  // Save the little-endian computation.
  hmac_context_t ctx;
  hmac_sha256_save(&ctx);

  // Do a big-endian computation.
  hmac_sha256_configure(true);
  hmac_sha256_start();
  hmac_sha256_update(kGettysburgPrelude, sizeof(kGettysburgPrelude) - 1);
  hmac_sha256_process();
  hmac_digest_t digest_be;
  hmac_sha256_final(&digest_be);

  // Restore and complete the little-endian computation.
  hmac_sha256_configure(false);
  hmac_sha256_restore(&ctx);
  hmac_sha256_update(input, remaining_input_len);
  hmac_sha256_process();
  hmac_digest_t digest_le;
  hmac_sha256_final(&digest_le);

  // Check that the big-endian result was correct.
  uint32_t expected_digest_be[8];
  hexstr_decode(&expected_digest_be, sizeof(expected_digest_be),
                kGettysburgDigestBigEndian);
  for (int i = 0; i < ARRAYSIZE(digest_be.digest); ++i) {
    if (digest_be.digest[i] != expected_digest_be[i]) {
      print_digest_word_mismatch(i, digest_be.digest[i], expected_digest_be[i]);
      return kErrorUnknown;
    }
  }

  // Check that the little-endian result was correct.
  for (int i = 0; i < ARRAYSIZE(digest_le.digest); ++i) {
    if (digest_le.digest[i] != kGettysburgDigest[i]) {
      print_digest_word_mismatch(i, digest_le.digest[i], kGettysburgDigest[i]);
      return kErrorUnknown;
    }
  }
  return kErrorOk;
}

static_assert(sizeof(kGettysburgPrelude) - 1 > 2 * kSha256BlockBytes,
              "Test assumes that the test message is more than 2x longer than "
              "a SHA-256 message block.");
rom_error_t hmac_save_restore_repeated_test(void) {
  // Start a little-endian computation with the first block of input.
  unsigned char *input = (unsigned char *)kGettysburgPrelude;
  size_t remaining_input_len = sizeof(kGettysburgPrelude) - 1;
  hmac_sha256_init();
  hmac_sha256_update(input, kSha256BlockBytes);
  input += kSha256BlockBytes;
  remaining_input_len -= kSha256BlockBytes;

  // Save the little-endian computation and repeatedly restore it.
  hmac_context_t ctx;
  hmac_sha256_save(&ctx);
  hmac_sha256_restore(&ctx);
  hmac_sha256_update(input, kSha256BlockBytes);
  input += kSha256BlockBytes;
  remaining_input_len -= kSha256BlockBytes;
  hmac_sha256_save(&ctx);
  hmac_sha256_restore(&ctx);
  hmac_sha256_update(input, remaining_input_len);
  hmac_sha256_process();
  hmac_digest_t digest_le;
  hmac_sha256_final(&digest_le);

  // Check that the little-endian result was correct.
  for (int i = 0; i < ARRAYSIZE(digest_le.digest); ++i) {
    if (digest_le.digest[i] != kGettysburgDigest[i]) {
      print_digest_word_mismatch(i, digest_le.digest[i], kGettysburgDigest[i]);
      return kErrorUnknown;
    }
  }
  return kErrorOk;
}

static rom_error_t verify_sha384_gettysburg_digest(
    const hmac_sha384_digest_t *digest) {
  uint32_t expected[kHmacSha384DigestNumWords];
  if (!status_ok(hexstr_decode(&expected, sizeof(expected),
                               kGettysburgSha384DigestBigEndian))) {
    return kErrorUnknown;
  }

  const size_t len = ARRAYSIZE(digest->digest);
  for (size_t i = 0; i < len; ++i) {
    if (digest->digest[i] != expected[i]) {
      print_digest_word_mismatch((int)i, digest->digest[i], expected[i]);
      return kErrorUnknown;
    }
  }
  return kErrorOk;
}

rom_error_t hmac_sha384_test(void) {
  hmac_sha384_digest_t digest;
  hmac_sha384(kGettysburgPrelude, sizeof(kGettysburgPrelude) - 1, &digest);
  return verify_sha384_gettysburg_digest(&digest);
}

static_assert(sizeof(kGettysburgPrelude) - 1 > kSha384BlockBytes,
              "Test assumes that the test message is longer than a SHA-384 "
              "message block.");
rom_error_t hmac_sha384_streaming_test(void) {
  enum {
    kFirstChunkWords = 16,
    kFirstChunkBytes = kFirstChunkWords * sizeof(uint32_t),
    kSecondChunkBytes = 70,
  };
  static_assert(
      kFirstChunkBytes + kSecondChunkBytes > kSha384BlockBytes &&
          kFirstChunkBytes + kSecondChunkBytes < sizeof(kGettysburgPrelude) - 1,
      "Streaming chunks must cross a SHA-384 block boundary.");

  uint32_t first_chunk[kFirstChunkWords];
  memcpy(first_chunk, kGettysburgPrelude, sizeof(first_chunk));

  hmac_sha384_digest_t digest;
  hmac_sha384_init();
  hmac_sha384_update_words(first_chunk, kFirstChunkWords);
  hmac_sha384_update(kGettysburgPreludeUnaligned.payload + kFirstChunkBytes,
                     kSecondChunkBytes);
  hmac_sha384_update(
      kGettysburgPrelude + kFirstChunkBytes + kSecondChunkBytes,
      sizeof(kGettysburgPrelude) - 1 - kFirstChunkBytes - kSecondChunkBytes);
  hmac_sha384_process();
  hmac_sha384_final(&digest);
  return verify_sha384_gettysburg_digest(&digest);
}

rom_error_t hmac_sha384_to_sha256_test(void) {
  RETURN_IF_ERROR(hmac_sha384_test());
  return hmac_sha256_test();
}

OTTF_DEFINE_TEST_CONFIG();

bool test_main(void) {
  status_t result = OK_STATUS();
  EXECUTE_TEST(result, hmac_sha256_test);
  EXECUTE_TEST(result, hmac_hmac_sha256_unaligned_test);
  EXECUTE_TEST(result, hmac_hmac_sha256_test);
  EXECUTE_TEST(result, hmac_process_nowait_test);
  EXECUTE_TEST(result, hmac_process_wait_test);
  EXECUTE_TEST(result, hmac_truncated_test);
  EXECUTE_TEST(result, hmac_bigendian_test);
  EXECUTE_TEST(result, hmac_bigendian_truncated_test);
  EXECUTE_TEST(result, hmac_save_restore_test);
  EXECUTE_TEST(result, hmac_save_restore_repeated_test);
  EXECUTE_TEST(result, hmac_sha384_test);
  EXECUTE_TEST(result, hmac_sha384_streaming_test);
  EXECUTE_TEST(result, hmac_sha384_to_sha256_test);
  return status_ok(result);
}
