// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/tests/crypto/cryptotest/firmware/cmac.h"

#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/crypto/include/cmac.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/key_transport.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/rand_testutils.h"
#include "sw/device/lib/testing/test_framework/ujson_ottf.h"
#include "sw/device/lib/ujson/ujson.h"
#include "sw/device/tests/crypto/cryptotest/json/cmac_commands.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('c', 'm', 'c')

enum {
  kCmacMaxKeyWords = CMAC_CMD_MAX_KEY_BYTES / sizeof(uint32_t),
  kCmacMaxTagWords = CMAC_CMD_MAX_TAG_BYTES / sizeof(uint32_t),
};

// Arbitrary mask for testing (borrowed from aes_functest.c).
static const uint32_t kKeyMask[8] = {
    0x1b81540c, 0x220733c9, 0x8bf85383, 0x05ab50b4,
    0x8acdcb7e, 0x15e76440, 0x8459b2ce, 0xdc2110cc,
};

// Available security levels. The test randomly chooses one.
static const otcrypto_key_security_level_t kSecurityLevels[3] = {
    kOtcryptoKeySecurityLevelLow,
    kOtcryptoKeySecurityLevelMedium,
    kOtcryptoKeySecurityLevelHigh,
};

status_t handle_cmac(ujson_t *uj) {
  cryptotest_cmac_request_t req;
  TRY(ujson_deserialize_cryptotest_cmac_request_t(uj, &req));

  if (req.key_len != 16 && req.key_len != 24 && req.key_len != 32) {
    LOG_ERROR("Unsupported CMAC key length: %d", req.key_len);
    return INVALID_ARGUMENT();
  }
  // otcrypto_cmac_final supports 64..128-bit tags in whole words; shorter
  // byte-granular tags are produced by truncating the full 128-bit tag.
  if (req.tag_len == 0 || req.tag_len > CMAC_CMD_MAX_TAG_BYTES) {
    LOG_ERROR("Unsupported CMAC tag length: %d", req.tag_len);
    return INVALID_ARGUMENT();
  }

  size_t key_words = req.key_len / sizeof(uint32_t);
  uint32_t key_buf[kCmacMaxKeyWords];
  memcpy(key_buf, req.key, req.key_len);
  uint32_t share0[kCmacMaxKeyWords];
  uint32_t share1[kCmacMaxKeyWords];
  for (size_t i = 0; i < key_words; i++) {
    share0[i] = key_buf[i] ^ kKeyMask[i];
    share1[i] = kKeyMask[i];
  }
  otcrypto_const_word32_buf_t key_share0 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, share0, key_words);
  otcrypto_const_word32_buf_t key_share1 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, share1, key_words);

  size_t sec_lvl_idx = rand_testutils_gen32_range(
      /*min=*/0, /*max=*/ARRAYSIZE(kSecurityLevels) - 1);
  uint32_t keyblob[2 * kCmacMaxKeyWords];
  otcrypto_blinded_key_t key = {
      .config =
          {
              .version = otcrypto_lib_version(),
              .key_mode = kOtcryptoKeyModeAesCmac,
              .key_length = req.key_len,
              .hw_backed = kHardenedBoolFalse,
              .security_level = kSecurityLevels[sec_lvl_idx],
          },
      .keyblob_length = sizeof(uint32_t) * 2 * key_words,
      .keyblob = keyblob,
  };
  TRY(otcrypto_import_blinded_key(&key_share0, &key_share1, &key));

  otcrypto_cmac_context_t ctx;
  TRY(otcrypto_cmac_init(&ctx, &key));

  // Stream the message in chunks, acknowledging each one.
  size_t remaining = req.msg_len;
  size_t received = 0;
  cryptotest_cmac_chunk_t chunk;
  while (remaining > 0) {
    TRY(ujson_deserialize_cryptotest_cmac_chunk_t(uj, &chunk));
    size_t expected = remaining < CMAC_CMD_MAX_CHUNK_BYTES
                          ? remaining
                          : CMAC_CMD_MAX_CHUNK_BYTES;
    if (chunk.data_len != expected) {
      LOG_ERROR("Bad CMAC chunk length: %d (expected %d)", chunk.data_len,
                expected);
      return INVALID_ARGUMENT();
    }
    otcrypto_const_byte_buf_t msg = OTCRYPTO_MAKE_BUF(
        otcrypto_const_byte_buf_t, chunk.data, chunk.data_len);
    TRY(otcrypto_cmac_update(&ctx, &msg));
    remaining -= chunk.data_len;
    received += chunk.data_len;
    cryptotest_cmac_ack_t ack = {.bytes_received = received};
    RESP_OK(ujson_serialize_cryptotest_cmac_ack_t, uj, &ack);
  }

  uint32_t tag_buf[kCmacMaxTagWords];
  otcrypto_word32_buf_t tag =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, tag_buf, kCmacMaxTagWords);
  TRY(otcrypto_cmac_final(&ctx, &tag));

  cryptotest_cmac_output_t out;
  memset(&out, 0, sizeof(out));
  out.tag_len = req.tag_len;
  memcpy(out.tag, tag_buf, req.tag_len);
  if (req.verify) {
    // Byte-granular constant-time comparison of the (truncated) tag.
    uint8_t diff = 0;
    for (size_t i = 0; i < req.tag_len; i++) {
      diff |= out.tag[i] ^ req.tag[i];
    }
    out.tag_valid = diff == 0;
    // Do not leak the computed tag for verification requests.
    memset(out.tag, 0, sizeof(out.tag));
  } else {
    out.tag_valid = true;
  }
  RESP_OK(ujson_serialize_cryptotest_cmac_output_t, uj, &out);
  return OK_STATUS();
}
