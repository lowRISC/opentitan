// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA87_KEY_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA87_KEY_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/macros.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

enum {
  /**
   * Size of an ML-DSA-87 public key in bytes and 32-bit words.
   */
  kSigverifyMldsa87PkBytes = 2592,
  kSigverifyMldsa87PkWords = kSigverifyMldsa87PkBytes / sizeof(uint32_t),

  /**
   * Size of an ML-DSA-87 signature. Stored zero-padded to a whole number of
   * 32-bit words (4,628 bytes).
   */
  kSigverifyMldsa87SigBytes = 4627,
  kSigverifyMldsa87SigWords =
      (kSigverifyMldsa87SigBytes + sizeof(uint32_t) - 1) / sizeof(uint32_t),

  /** Size of an ML-DSA-87 public key digest (SHA-384) in words and bytes. */
  kSigverifyMldsa87KeyDigestWords = 12,
  kSigverifyMldsa87KeyDigestBytes = 48,

  /** Size of `c_tilde` in bytes and 32-bit words. */
  kMldsa87CTildeBytes = 64,
  kMldsa87CTildeWords = kMldsa87CTildeBytes / sizeof(uint32_t),

  /** Size of intermediate hashes `mu` and `tr` in 32-bit words (64 bytes). */
  kMldsa87MuWords = 16,
  kMldsa87TrWords = 16,
};

/**
 * Context string of the ML-DSA-87 image signature (FIPS 204, pure mode).
 *
 * Must match `MLDSA87_IMAGE_CONTEXT` in
 * `sw/host/opentitanlib/src/image/manifest.rs`.
 */
extern const uint8_t kSigverifyMldsa87ImageContext[];
extern const size_t kSigverifyMldsa87ImageContextSize;

/**
 * An ML-DSA-87 signature.
 */
typedef struct sigverify_mldsa87_signature {
  uint32_t data[kSigverifyMldsa87SigWords];
} sigverify_mldsa87_signature_t;

/**
 * An ML-DSA-87 public key.
 */
typedef struct sigverify_mldsa87_key {
  uint32_t data[kSigverifyMldsa87PkWords];
} sigverify_mldsa87_key_t;

/**
 * An ML-DSA-87 public key digest (big-endian SHA-384 of the raw public key).
 */
typedef struct sigverify_mldsa87_key_digest {
  uint32_t digest[kSigverifyMldsa87KeyDigestWords];
} sigverify_mldsa87_key_digest_t;

OT_ASSERT_SIZE(sigverify_mldsa87_key_t, 2592);
OT_ASSERT_SIZE(sigverify_mldsa87_signature_t, 4628);
OT_ASSERT_SIZE(sigverify_mldsa87_key_digest_t, 48);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_SIGVERIFY_MLDSA87_KEY_H_
