// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// ACVP Monte Carlo Tests (MCT) for SHA-2, SHA-3 and AES block modes.
//
// Each command runs one outer MCT iteration entirely on the device: the
// 1000-iteration inner loop, the chaining of inputs/IVs and the AES key
// shuffle. The host only copies `next_*` back into the next request.
//
// References: ACVP SHA (draft-celi-acvp-sha) / SHA-3 (draft-celi-acvp-sha3)
// "standard" MCT and ACVP symmetric (draft-celi-acvp-symmetric) AES MCT.

#include "sw/device/tests/crypto/cryptotest/firmware/mct.h"

#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/crypto/include/aes.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/key_transport.h"
#include "sw/device/lib/crypto/include/sha2.h"
#include "sw/device/lib/crypto/include/sha3.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/ujson_ottf.h"
#include "sw/device/lib/ujson/ujson.h"
#include "sw/device/tests/crypto/cryptotest/json/mct_commands.h"
#include "sw/device/tests/crypto/lib/crypto_test_lib.h"

enum {
  kMctInnerIterations = 1000,
  kMctAesBlockBytes = 16,
  kMctAesBlockWords = kMctAesBlockBytes / sizeof(uint32_t),
  kMctAesMaxKeyWords = MCT_CMD_MAX_KEY_BYTES / sizeof(uint32_t),
  kMctMaxDigestWords = MCT_CMD_MAX_DIGEST_BYTES / sizeof(uint32_t),
};

// Arbitrary mask for testing (borrowed from aes_functest.c).
static const uint32_t kMctKeyMask[8] = {
    0x1b81540c, 0x220733c9, 0x8bf85383, 0x05ab50b4,
    0x8acdcb7e, 0x15e76440, 0x8459b2ce, 0xdc2110cc,
};

/**
 * One-shot hash of `msg` with the given MCT SHA mode.
 *
 * @param mode SHA mode.
 * @param msg Message bytes.
 * @param msg_len Message length in bytes.
 * @param[out] digest Digest buffer (at least `kMctMaxDigestWords` words).
 * @param[out] digest_len Digest length in bytes.
 */
static status_t mct_hash(cryptotest_mct_sha_mode_t mode, const uint8_t *msg,
                         size_t msg_len, uint32_t *digest, size_t *digest_len) {
  otcrypto_const_byte_buf_t msg_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, msg, msg_len);
  otcrypto_hash_digest_t d = {.data = digest};
  switch (mode) {
    case kCryptotestMctShaModeSha256:
      d.len = 256 / 32;
      TRY(otcrypto_sha2_256(&msg_buf, &d));
      break;
    case kCryptotestMctShaModeSha384:
      d.len = 384 / 32;
      TRY(otcrypto_sha2_384(&msg_buf, &d));
      break;
    case kCryptotestMctShaModeSha512:
      d.len = 512 / 32;
      TRY(otcrypto_sha2_512(&msg_buf, &d));
      break;
    case kCryptotestMctShaModeSha3_224:
      d.len = 224 / 32;
      TRY(otcrypto_sha3_224(&msg_buf, &d));
      break;
    case kCryptotestMctShaModeSha3_256:
      d.len = 256 / 32;
      TRY(otcrypto_sha3_256(&msg_buf, &d));
      break;
    case kCryptotestMctShaModeSha3_384:
      d.len = 384 / 32;
      TRY(otcrypto_sha3_384(&msg_buf, &d));
      break;
    case kCryptotestMctShaModeSha3_512:
      d.len = 512 / 32;
      TRY(otcrypto_sha3_512(&msg_buf, &d));
      break;
    default:
      LOG_ERROR("Unrecognized MCT SHA mode: %d", mode);
      return INVALID_ARGUMENT();
  }
  *digest_len = d.len * sizeof(uint32_t);
  return OK_STATUS();
}

static size_t mct_sha_digest_bytes(cryptotest_mct_sha_mode_t mode) {
  switch (mode) {
    case kCryptotestMctShaModeSha3_224:
      return 224 / 8;
    case kCryptotestMctShaModeSha256:
    case kCryptotestMctShaModeSha3_256:
      return 256 / 8;
    case kCryptotestMctShaModeSha384:
    case kCryptotestMctShaModeSha3_384:
      return 384 / 8;
    case kCryptotestMctShaModeSha512:
    case kCryptotestMctShaModeSha3_512:
      return 512 / 8;
    default:
      return 0;
  }
}

static bool mct_sha_is_sha3(cryptotest_mct_sha_mode_t mode) {
  return mode == kCryptotestMctShaModeSha3_224 ||
         mode == kCryptotestMctShaModeSha3_256 ||
         mode == kCryptotestMctShaModeSha3_384 ||
         mode == kCryptotestMctShaModeSha3_512;
}

static status_t handle_mct_sha(ujson_t *uj) {
  cryptotest_mct_sha_mode_t mode;
  cryptotest_mct_sha_input_t uj_input;
  TRY(ujson_deserialize_cryptotest_mct_sha_mode_t(uj, &mode));
  TRY(ujson_deserialize_cryptotest_mct_sha_input_t(uj, &uj_input));

  size_t dlen = mct_sha_digest_bytes(mode);
  if (dlen == 0 || uj_input.seed_len != dlen) {
    LOG_ERROR("Bad MCT SHA seed length: %d", uj_input.seed_len);
    return INVALID_ARGUMENT();
  }

  uint32_t digest[kMctMaxDigestWords];
  size_t digest_len = 0;
  if (mct_sha_is_sha3(mode)) {
    // SHA-3 standard MCT: MD[i] = SHA3(MD[i-1]).
    uint8_t md[MCT_CMD_MAX_DIGEST_BYTES];
    memcpy(md, uj_input.seed, dlen);
    for (size_t i = 0; i < kMctInnerIterations; ++i) {
      TRY(mct_hash(mode, md, dlen, digest, &digest_len));
      memcpy(md, digest, dlen);
    }
  } else {
    // SHA-2 standard MCT: MSG = A || B || C; A = B; B = C; C = MD.
    uint8_t buf[3 * MCT_CMD_MAX_DIGEST_BYTES];
    memcpy(buf, uj_input.seed, dlen);
    memcpy(buf + dlen, uj_input.seed, dlen);
    memcpy(buf + 2 * dlen, uj_input.seed, dlen);
    for (size_t i = 0; i < kMctInnerIterations; ++i) {
      TRY(mct_hash(mode, buf, 3 * dlen, digest, &digest_len));
      // A = B; B = C (non-overlapping copies); C = MD.
      memcpy(buf, buf + dlen, dlen);
      memcpy(buf + dlen, buf + 2 * dlen, dlen);
      memcpy(buf + 2 * dlen, digest, dlen);
    }
  }
  if (digest_len != dlen) {
    return INTERNAL();
  }

  cryptotest_mct_sha_output_t uj_output;
  memset(&uj_output, 0, sizeof(uj_output));
  memcpy(uj_output.md, digest, dlen);
  uj_output.md_len = dlen;
  RESP_OK(ujson_serialize_cryptotest_mct_sha_output_t, uj, &uj_output);
  return OK_STATUS();
}

/**
 * Applies the ACVP AES MCT key shuffle.
 *
 * @param key Key bytes, updated in place.
 * @param key_len Key length in bytes (16, 24 or 32).
 * @param out Last inner-loop output (CT[999] / PT[999]).
 * @param prev Second-to-last inner-loop output (CT[998] / PT[998]).
 */
static void mct_aes_key_shuffle(uint8_t *key, size_t key_len,
                                const uint8_t *out, const uint8_t *prev) {
  switch (key_len) {
    case 16:
      for (size_t i = 0; i < 16; ++i) {
        key[i] ^= out[i];
      }
      break;
    case 24:
      for (size_t i = 0; i < 8; ++i) {
        key[i] ^= prev[i + 8];
      }
      for (size_t i = 0; i < 16; ++i) {
        key[i + 8] ^= out[i];
      }
      break;
    case 32:
      for (size_t i = 0; i < 16; ++i) {
        key[i] ^= prev[i];
        key[i + 16] ^= out[i];
      }
      break;
    default:
      break;
  }
}

static status_t handle_mct_aes(ujson_t *uj) {
  cryptotest_mct_aes_mode_t uj_mode;
  cryptotest_mct_aes_operation_t uj_op;
  cryptotest_mct_aes_input_t uj_input;
  TRY(ujson_deserialize_cryptotest_mct_aes_mode_t(uj, &uj_mode));
  TRY(ujson_deserialize_cryptotest_mct_aes_operation_t(uj, &uj_op));
  TRY(ujson_deserialize_cryptotest_mct_aes_input_t(uj, &uj_input));

  otcrypto_aes_mode_t mode;
  otcrypto_key_mode_t key_mode;
  switch (uj_mode) {
    case kCryptotestMctAesModeEcb:
      mode = kOtcryptoAesModeEcb;
      key_mode = kOtcryptoKeyModeAesEcb;
      break;
    case kCryptotestMctAesModeCbc:
      mode = kOtcryptoAesModeCbc;
      key_mode = kOtcryptoKeyModeAesCbc;
      break;
    case kCryptotestMctAesModeCfb128:
      mode = kOtcryptoAesModeCfb;
      key_mode = kOtcryptoKeyModeAesCfb;
      break;
    case kCryptotestMctAesModeOfb:
      mode = kOtcryptoAesModeOfb;
      key_mode = kOtcryptoKeyModeAesOfb;
      break;
    default:
      LOG_ERROR("Unrecognized MCT AES mode: %d", uj_mode);
      return INVALID_ARGUMENT();
  }

  otcrypto_aes_operation_t op;
  switch (uj_op) {
    case kCryptotestMctAesOperationEncrypt:
      op = kOtcryptoAesOperationEncrypt;
      break;
    case kCryptotestMctAesOperationDecrypt:
      op = kOtcryptoAesOperationDecrypt;
      break;
    default:
      LOG_ERROR("Unrecognized MCT AES operation: %d", uj_op);
      return INVALID_ARGUMENT();
  }

  size_t key_len = uj_input.key_len;
  if (key_len != 16 && key_len != 24 && key_len != 32) {
    LOG_ERROR("Bad MCT AES key length: %d", key_len);
    return INVALID_ARGUMENT();
  }
  size_t key_words = key_len / sizeof(uint32_t);

  // Import the key once for the whole inner loop.
  otcrypto_key_security_level_t sec_level;
  TRY(determine_security_level(&sec_level));
  otcrypto_key_config_t config = {
      .version = otcrypto_lib_version(),
      .key_mode = key_mode,
      .key_length = key_len,
      .hw_backed = kHardenedBoolFalse,
      .security_level = sec_level,
  };
  uint32_t key_buf[kMctAesMaxKeyWords];
  memcpy(key_buf, uj_input.key, key_len);
  uint32_t share0[kMctAesMaxKeyWords];
  uint32_t share1[kMctAesMaxKeyWords];
  for (size_t i = 0; i < key_words; ++i) {
    share0[i] = key_buf[i] ^ kMctKeyMask[i];
    share1[i] = kMctKeyMask[i];
  }
  otcrypto_const_word32_buf_t key_share0 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, share0, key_words);
  otcrypto_const_word32_buf_t key_share1 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, share1, key_words);
  uint32_t keyblob[2 * kMctAesMaxKeyWords];
  otcrypto_blinded_key_t key = {
      .config = config,
      .keyblob_length = key_words * 2 * sizeof(uint32_t),
      .keyblob = keyblob,
  };
  TRY(otcrypto_import_blinded_key(&key_share0, &key_share1, &key));

  // The cryptolib updates `iv_state` in place with the mode's chaining value
  // after each call, so consecutive one-block calls continue the mode exactly
  // like a single multi-block operation would.
  uint32_t iv_state[kMctAesBlockWords];
  memcpy(iv_state, uj_input.iv, kMctAesBlockBytes);
  otcrypto_word32_buf_t iv =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, iv_state, kMctAesBlockWords);

  uint8_t in[kMctAesBlockBytes];
  uint8_t out[kMctAesBlockBytes];
  uint8_t prev[kMctAesBlockBytes];
  memcpy(in, uj_input.input, kMctAesBlockBytes);
  memset(out, 0, sizeof(out));
  memset(prev, 0, sizeof(prev));

  otcrypto_const_byte_buf_t in_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, in, kMctAesBlockBytes);
  for (size_t j = 0; j < kMctInnerIterations; ++j) {
    memcpy(prev, out, kMctAesBlockBytes);
    otcrypto_byte_buf_t out_buf =
        OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, out, kMctAesBlockBytes);
    TRY(otcrypto_aes(&key, &iv, mode, op, &in_buf, kOtcryptoAesPaddingNull,
                     &out_buf));
    if (mode == kOtcryptoAesModeEcb) {
      // ECB: PT[j+1] = CT[j] (resp. CT[j+1] = PT[j]).
      memcpy(in, out, kMctAesBlockBytes);
    } else if (j == 0) {
      // CBC/CFB128/OFB: PT[1] = IV[i] (resp. CT[1] = IV[i]).
      memcpy(in, uj_input.iv, kMctAesBlockBytes);
    } else {
      // CBC/CFB128/OFB: PT[j+1] = CT[j-1] (resp. CT[j+1] = PT[j-1]).
      memcpy(in, prev, kMctAesBlockBytes);
    }
  }

  cryptotest_mct_aes_output_t uj_output;
  memset(&uj_output, 0, sizeof(uj_output));
  memcpy(uj_output.output, out, kMctAesBlockBytes);
  memcpy(uj_output.next_key, uj_input.key, key_len);
  mct_aes_key_shuffle(uj_output.next_key, key_len, out, prev);
  uj_output.next_key_len = key_len;
  if (mode == kOtcryptoAesModeEcb) {
    // IV unused; next input is the last output.
    memcpy(uj_output.next_input, out, kMctAesBlockBytes);
  } else {
    // IV[i+1] = CT[999]; PT[0] = CT[998] (resp. with PT for decryption).
    memcpy(uj_output.next_iv, out, kMctAesBlockBytes);
    memcpy(uj_output.next_input, prev, kMctAesBlockBytes);
  }
  RESP_OK(ujson_serialize_cryptotest_mct_aes_output_t, uj, &uj_output);
  return OK_STATUS();
}

status_t handle_mct(ujson_t *uj) {
  cryptotest_mct_subcommand_t cmd;
  TRY(ujson_deserialize_cryptotest_mct_subcommand_t(uj, &cmd));
  switch (cmd) {
    case kCryptotestMctSubcommandSha:
      return handle_mct_sha(uj);
    case kCryptotestMctSubcommandAes:
      return handle_mct_aes(uj);
    default:
      LOG_ERROR("Unrecognized MCT subcommand: %d", cmd);
      return INVALID_ARGUMENT();
  }
  return OK_STATUS();
}
