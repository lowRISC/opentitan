// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdalign.h>
#include <stdbool.h>
#include <stdint.h>

#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/macros.h"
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
           computed_word, expected_word);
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

// NIST FIPS 180-4 SHA-384 known-answer test vectors.
static const char kNistSha384Msg1[] = "abc";
static const char kNistSha384Digest1BigEndian[] =
    "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded163"
    "1a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7";
static const uint32_t kNistSha384Digest1LittleEndian[12] = {
    0x34c825a7, 0x58baeca1, 0xa1e7cc23, 0x8086072b, 0x43ff5bed, 0x1a8b605a,
    0x0eded163, 0x272c32ab, 0x9ac65007, 0xb5a03d69, 0x45a35e8b, 0xcb00753f,
};

static const char kNistSha384Msg2[] =
    "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
    "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
static const char kNistSha384Digest2BigEndian[] =
    "09330c33f71147e83d192fc782cd1b4753111b173b3b05d2"
    "2fa08086e3b0f712fcc7c71a557e2db966c3e9fa91746039";

rom_error_t hmac_sha384_bigendian_test(void) {
  uint32_t expected[kHmacDigestSha384NumWords];
  hmac_digest_sha384_t digest;

  hexstr_decode(&expected, sizeof(expected), kNistSha384Digest1BigEndian);
  hmac_sha384(kNistSha384Msg1, sizeof(kNistSha384Msg1) - 1,
              /*big_endian_digest=*/true, &digest);
  for (int i = 0; i < ARRAYSIZE(digest.digest); ++i) {
    if (digest.digest[i] != expected[i]) {
      print_digest_word_mismatch(i, digest.digest[i], expected[i]);
      return kErrorUnknown;
    }
  }

  hexstr_decode(&expected, sizeof(expected), kNistSha384Digest2BigEndian);
  hmac_sha384(kNistSha384Msg2, sizeof(kNistSha384Msg2) - 1,
              /*big_endian_digest=*/true, &digest);
  for (int i = 0; i < ARRAYSIZE(digest.digest); ++i) {
    if (digest.digest[i] != expected[i]) {
      print_digest_word_mismatch(i, digest.digest[i], expected[i]);
      return kErrorUnknown;
    }
  }
  return kErrorOk;
}

rom_error_t hmac_sha384_littleendian_test(void) {
  hmac_digest_sha384_t digest;
  hmac_sha384(kNistSha384Msg1, sizeof(kNistSha384Msg1) - 1,
              /*big_endian_digest=*/false, &digest);
  for (int i = 0; i < ARRAYSIZE(digest.digest); ++i) {
    if (digest.digest[i] != kNistSha384Digest1LittleEndian[i]) {
      print_digest_word_mismatch(i, digest.digest[i],
                                 kNistSha384Digest1LittleEndian[i]);
      return kErrorUnknown;
    }
  }
  return kErrorOk;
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
  EXECUTE_TEST(result, hmac_sha384_bigendian_test);
  EXECUTE_TEST(result, hmac_sha384_littleendian_test);
  return status_ok(result);
}
