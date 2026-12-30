// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/tests/crypto/cryptotest/firmware/gmac.h"

#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/crypto/include/aes_gcm.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/key_transport.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/rand_testutils.h"
#include "sw/device/lib/testing/test_framework/ujson_ottf.h"
#include "sw/device/lib/ujson/ujson.h"
#include "sw/device/tests/crypto/cryptotest/json/gmac_commands.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('g', 'm', 'c')

enum {
  kGmacMaxKeyWords = GMAC_CMD_MAX_KEY_BYTES / sizeof(uint32_t),
  kGmacMaxIvWords = GMAC_CMD_MAX_IV_BYTES / sizeof(uint32_t),
  kGmacMaxTagWords = GMAC_CMD_MAX_TAG_BYTES / sizeof(uint32_t),
  kAesBlockBytes = 16,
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

status_t handle_gmac(ujson_t *uj) {
  cryptotest_gmac_request_t req;
  TRY(ujson_deserialize_cryptotest_gmac_request_t(uj, &req));

  if (req.key_len != 16 && req.key_len != 24 && req.key_len != 32) {
    LOG_ERROR("Unsupported GMAC key length: %d", req.key_len);
    return INVALID_ARGUMENT();
  }

  otcrypto_aes_gcm_tag_len_t tag_len;
  switch (req.tag_len) {
    case 16:
      tag_len = kOtcryptoAesGcmTagLen128;
      break;
    case 12:
      tag_len = kOtcryptoAesGcmTagLen96;
      break;
    case 8:
      tag_len = kOtcryptoAesGcmTagLen64;
      break;
    case 4:
      tag_len = kOtcryptoAesGcmTagLen32;
      break;
    default:
      LOG_ERROR("Unsupported GMAC tag length: %d", req.tag_len);
      return INVALID_ARGUMENT();
  }
  size_t tag_words = req.tag_len / sizeof(uint32_t);

  // The cryptolib accepts 96-bit IVs (J0 = IV || 0^31 || 1) and 128-bit IVs
  // (J0 = GHASH(IV || len)).
  if (req.iv_len != 12 && req.iv_len != 16) {
    LOG_ERROR("Unsupported GMAC IV length: %d", req.iv_len);
    return INVALID_ARGUMENT();
  }
  size_t iv_words = req.iv_len / sizeof(uint32_t);
  uint32_t iv_buf[kGmacMaxIvWords];
  memcpy(iv_buf, req.iv, req.iv_len);
  otcrypto_const_word32_buf_t iv =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, iv_buf, iv_words);

  size_t key_words = req.key_len / sizeof(uint32_t);
  uint32_t key_buf[kGmacMaxKeyWords];
  memcpy(key_buf, req.key, req.key_len);
  uint32_t share0[kGmacMaxKeyWords];
  uint32_t share1[kGmacMaxKeyWords];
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
  uint32_t keyblob[2 * kGmacMaxKeyWords];
  otcrypto_blinded_key_t key = {
      .config =
          {
              .version = otcrypto_lib_version(),
              .key_mode = kOtcryptoKeyModeAesGcm,
              .key_length = req.key_len,
              .hw_backed = kHardenedBoolFalse,
              .security_level = kSecurityLevels[sec_lvl_idx],
          },
      .keyblob_length = sizeof(uint32_t) * 2 * key_words,
      .keyblob = keyblob,
  };
  TRY(otcrypto_import_blinded_key(&key_share0, &key_share1, &key));

  otcrypto_aes_gcm_context_t ctx;
  if (req.encrypt) {
    TRY(otcrypto_aes_gcm_encrypt_init(&key, &iv, &ctx));
  } else {
    TRY(otcrypto_aes_gcm_decrypt_init(&key, &iv, &ctx));
  }

  // Stream the AAD in chunks, acknowledging each one.
  size_t remaining = req.aad_len;
  size_t received = 0;
  cryptotest_gmac_chunk_t chunk;
  while (remaining > 0) {
    TRY(ujson_deserialize_cryptotest_gmac_chunk_t(uj, &chunk));
    size_t expected = remaining < GMAC_CMD_MAX_CHUNK_BYTES
                          ? remaining
                          : GMAC_CMD_MAX_CHUNK_BYTES;
    if (chunk.data_len != expected) {
      LOG_ERROR("Bad GMAC chunk length: %d (expected %d)", chunk.data_len,
                expected);
      return INVALID_ARGUMENT();
    }
    otcrypto_const_byte_buf_t aad = OTCRYPTO_MAKE_BUF(
        otcrypto_const_byte_buf_t, chunk.data, chunk.data_len);
    TRY(otcrypto_aes_gcm_update_aad(&ctx, &aad));
    remaining -= chunk.data_len;
    received += chunk.data_len;
    cryptotest_gmac_ack_t ack = {.bytes_received = received};
    RESP_OK(ujson_serialize_cryptotest_gmac_ack_t, uj, &ack);
  }

  // The payload is empty, so the final call never produces output bytes.
  uint8_t unused_out[kAesBlockBytes];
  otcrypto_byte_buf_t out_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, unused_out, 0);
  size_t out_written = 0;

  cryptotest_gmac_output_t out;
  memset(&out, 0, sizeof(out));
  out.tag_len = req.tag_len;
  uint32_t tag_buf[kGmacMaxTagWords];
  if (req.encrypt) {
    otcrypto_word32_buf_t tag =
        OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, tag_buf, tag_words);
    TRY(otcrypto_aes_gcm_encrypt_final(&ctx, tag_len, &out_buf, &out_written,
                                       &tag));
    memcpy(out.tag, tag_buf, req.tag_len);
    out.tag_valid = true;
  } else {
    memcpy(tag_buf, req.tag, req.tag_len);
    otcrypto_const_word32_buf_t tag =
        OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, tag_buf, tag_words);
    hardened_bool_t success = kHardenedBoolFalse;
    TRY(otcrypto_aes_gcm_decrypt_final(&ctx, &tag, tag_len, &out_buf,
                                       &out_written, &success));
    out.tag_valid = success == kHardenedBoolTrue;
  }
  if (out_written != 0) {
    LOG_ERROR("Unexpected GMAC output bytes: %d", out_written);
    return INTERNAL();
  }
  RESP_OK(ujson_serialize_cryptotest_gmac_output_t, uj, &out);
  return OK_STATUS();
}
