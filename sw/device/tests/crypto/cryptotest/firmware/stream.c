// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Chunked ("streaming") transfer handlers. See json/stream_commands.h for the
// Init/Update/Final protocol.

#include "sw/device/tests/crypto/cryptotest/firmware/stream.h"

#include "sw/device/lib/base/math.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/crypto/include/aes.h"
#include "sw/device/lib/crypto/include/aes_gcm.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/key_transport.h"
#include "sw/device/lib/crypto/include/kmac.h"
#include "sw/device/lib/crypto/include/sha2.h"
#include "sw/device/lib/crypto/include/sha3.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/ujson_ottf.h"
#include "sw/device/lib/ujson/ujson.h"
#include "sw/device/tests/crypto/cryptotest/json/stream_commands.h"
#include "sw/device/tests/crypto/lib/crypto_test_lib.h"

enum {
  kStreamAesBlockBytes = 16,
  kStreamAesBlockWords = kStreamAesBlockBytes / sizeof(uint32_t),
  kStreamMaxKeyWords = STREAM_CMD_MAX_KEY_BYTES / sizeof(uint32_t),
  kStreamMaxDigestWords = STREAM_CMD_MAX_DIGEST_BYTES / sizeof(uint32_t),
};

// Arbitrary mask for testing (borrowed from aes_functest.c).
static const uint32_t kStreamKeyMask[8] = {
    0x1b81540c, 0x220733c9, 0x8bf85383, 0x05ab50b4,
    0x8acdcb7e, 0x15e76440, 0x8459b2ce, 0xdc2110cc,
};

/**
 * Imports an unmasked AES key into a blinded key with a random security
 * level. `keyblob` must outlive `key`.
 */
static status_t stream_import_aes_key(const uint8_t *key_bytes, size_t key_len,
                                      otcrypto_key_mode_t key_mode,
                                      uint32_t *keyblob,
                                      otcrypto_blinded_key_t *key) {
  if (key_len != 16 && key_len != 24 && key_len != 32) {
    LOG_ERROR("Bad AES key length: %d", key_len);
    return INVALID_ARGUMENT();
  }
  size_t key_words = key_len / sizeof(uint32_t);
  otcrypto_key_security_level_t sec_level;
  TRY(determine_security_level(&sec_level));
  uint32_t key_buf[kStreamMaxKeyWords];
  memcpy(key_buf, key_bytes, key_len);
  uint32_t share0[kStreamMaxKeyWords];
  uint32_t share1[kStreamMaxKeyWords];
  for (size_t i = 0; i < key_words; ++i) {
    share0[i] = key_buf[i] ^ kStreamKeyMask[i];
    share1[i] = kStreamKeyMask[i];
  }
  otcrypto_const_word32_buf_t key_share0 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, share0, key_words);
  otcrypto_const_word32_buf_t key_share1 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, share1, key_words);
  *key = (otcrypto_blinded_key_t){
      .config =
          {
              .version = otcrypto_lib_version(),
              .key_mode = key_mode,
              .key_length = key_len,
              .hw_backed = kHardenedBoolFalse,
              .security_level = sec_level,
          },
      .keyblob_length = key_words * 2 * sizeof(uint32_t),
      .keyblob = keyblob,
  };
  TRY(otcrypto_import_blinded_key(&key_share0, &key_share1, key));
  return OK_STATUS();
}

static status_t stream_send_ack(ujson_t *uj, size_t total_len) {
  cryptotest_stream_ack_t ack = {.total_len = (uint32_t)total_len};
  RESP_OK(ujson_serialize_cryptotest_stream_ack_t, uj, &ack);
  return OK_STATUS();
}

// ---------------------------------------------------------------------------
// Hash
// ---------------------------------------------------------------------------

static struct {
  bool active;
  cryptotest_stream_hash_mode_t mode;
  size_t total_len;
  // SHA-2: cryptolib streaming context.
  otcrypto_sha2_context_t sha2_ctx;
  // SHA-3: no streaming cryptolib API, so buffer the message.
  uint8_t sha3_buf[STREAM_CMD_MAX_BUFFERED_HASH_BYTES];
} hash_state;

static bool stream_hash_is_sha2(cryptotest_stream_hash_mode_t mode) {
  return mode == kCryptotestStreamHashModeSha256 ||
         mode == kCryptotestStreamHashModeSha384 ||
         mode == kCryptotestStreamHashModeSha512;
}

static status_t handle_stream_hash_init(ujson_t *uj) {
  cryptotest_stream_hash_mode_t mode;
  TRY(ujson_deserialize_cryptotest_stream_hash_mode_t(uj, &mode));
  memset(&hash_state, 0, sizeof(hash_state));
  switch (mode) {
    case kCryptotestStreamHashModeSha256:
      TRY(otcrypto_sha2_init(kOtcryptoHashModeSha256, &hash_state.sha2_ctx));
      break;
    case kCryptotestStreamHashModeSha384:
      TRY(otcrypto_sha2_init(kOtcryptoHashModeSha384, &hash_state.sha2_ctx));
      break;
    case kCryptotestStreamHashModeSha512:
      TRY(otcrypto_sha2_init(kOtcryptoHashModeSha512, &hash_state.sha2_ctx));
      break;
    case kCryptotestStreamHashModeSha3_224:
    case kCryptotestStreamHashModeSha3_256:
    case kCryptotestStreamHashModeSha3_384:
    case kCryptotestStreamHashModeSha3_512:
      break;
    default:
      LOG_ERROR("Unrecognized stream hash mode: %d", mode);
      return INVALID_ARGUMENT();
  }
  hash_state.mode = mode;
  hash_state.active = true;
  return stream_send_ack(uj, 0);
}

static status_t handle_stream_hash_update(ujson_t *uj) {
  cryptotest_stream_chunk_t chunk;
  TRY(ujson_deserialize_cryptotest_stream_chunk_t(uj, &chunk));
  if (!hash_state.active || chunk.data_len > STREAM_CMD_CHUNK_BYTES) {
    return FAILED_PRECONDITION();
  }
  if (stream_hash_is_sha2(hash_state.mode)) {
    otcrypto_const_byte_buf_t msg = OTCRYPTO_MAKE_BUF(
        otcrypto_const_byte_buf_t, chunk.data, chunk.data_len);
    TRY(otcrypto_sha2_update(&hash_state.sha2_ctx, &msg));
  } else {
    if (hash_state.total_len + chunk.data_len >
        STREAM_CMD_MAX_BUFFERED_HASH_BYTES) {
      LOG_ERROR("SHA-3 stream exceeds %d bytes",
                STREAM_CMD_MAX_BUFFERED_HASH_BYTES);
      return OUT_OF_RANGE();
    }
    memcpy(&hash_state.sha3_buf[hash_state.total_len], chunk.data,
           chunk.data_len);
  }
  hash_state.total_len += chunk.data_len;
  return stream_send_ack(uj, hash_state.total_len);
}

static status_t handle_stream_hash_final(ujson_t *uj) {
  if (!hash_state.active) {
    return FAILED_PRECONDITION();
  }
  hash_state.active = false;
  uint32_t digest_data[kStreamMaxDigestWords];
  otcrypto_hash_digest_t digest = {.data = digest_data};
  otcrypto_const_byte_buf_t msg = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, hash_state.sha3_buf, hash_state.total_len);
  switch (hash_state.mode) {
    case kCryptotestStreamHashModeSha256:
      digest.len = 256 / 32;
      TRY(otcrypto_sha2_final(&hash_state.sha2_ctx, &digest));
      break;
    case kCryptotestStreamHashModeSha384:
      digest.len = 384 / 32;
      TRY(otcrypto_sha2_final(&hash_state.sha2_ctx, &digest));
      break;
    case kCryptotestStreamHashModeSha512:
      digest.len = 512 / 32;
      TRY(otcrypto_sha2_final(&hash_state.sha2_ctx, &digest));
      break;
    case kCryptotestStreamHashModeSha3_224:
      digest.len = 224 / 32;
      TRY(otcrypto_sha3_224(&msg, &digest));
      break;
    case kCryptotestStreamHashModeSha3_256:
      digest.len = 256 / 32;
      TRY(otcrypto_sha3_256(&msg, &digest));
      break;
    case kCryptotestStreamHashModeSha3_384:
      digest.len = 384 / 32;
      TRY(otcrypto_sha3_384(&msg, &digest));
      break;
    case kCryptotestStreamHashModeSha3_512:
      digest.len = 512 / 32;
      TRY(otcrypto_sha3_512(&msg, &digest));
      break;
    default:
      return INVALID_ARGUMENT();
  }
  cryptotest_stream_hash_digest_t out;
  memset(&out, 0, sizeof(out));
  out.digest_len = digest.len * sizeof(uint32_t);
  memcpy(out.digest, digest_data, out.digest_len);
  RESP_OK(ujson_serialize_cryptotest_stream_hash_digest_t, uj, &out);
  return OK_STATUS();
}

// ---------------------------------------------------------------------------
// AES block modes
// ---------------------------------------------------------------------------

static struct {
  bool active;
  bool finished;  // Set after a partial (CTR) block; no more data allowed.
  otcrypto_aes_mode_t mode;
  otcrypto_aes_operation_t op;
  size_t total_len;
  uint32_t keyblob[2 * kStreamMaxKeyWords];
  otcrypto_blinded_key_t key;
  uint32_t iv[kStreamAesBlockWords];
} aes_state;

static status_t handle_stream_aes_init(ujson_t *uj) {
  cryptotest_stream_aes_mode_t uj_mode;
  cryptotest_stream_operation_t uj_op;
  cryptotest_stream_aes_init_t uj_init;
  TRY(ujson_deserialize_cryptotest_stream_aes_mode_t(uj, &uj_mode));
  TRY(ujson_deserialize_cryptotest_stream_operation_t(uj, &uj_op));
  TRY(ujson_deserialize_cryptotest_stream_aes_init_t(uj, &uj_init));
  memset(&aes_state, 0, sizeof(aes_state));

  otcrypto_key_mode_t key_mode;
  switch (uj_mode) {
    case kCryptotestStreamAesModeEcb:
      aes_state.mode = kOtcryptoAesModeEcb;
      key_mode = kOtcryptoKeyModeAesEcb;
      break;
    case kCryptotestStreamAesModeCbc:
      aes_state.mode = kOtcryptoAesModeCbc;
      key_mode = kOtcryptoKeyModeAesCbc;
      break;
    case kCryptotestStreamAesModeCfb:
      aes_state.mode = kOtcryptoAesModeCfb;
      key_mode = kOtcryptoKeyModeAesCfb;
      break;
    case kCryptotestStreamAesModeOfb:
      aes_state.mode = kOtcryptoAesModeOfb;
      key_mode = kOtcryptoKeyModeAesOfb;
      break;
    case kCryptotestStreamAesModeCtr:
      aes_state.mode = kOtcryptoAesModeCtr;
      key_mode = kOtcryptoKeyModeAesCtr;
      break;
    default:
      LOG_ERROR("Unrecognized stream AES mode: %d", uj_mode);
      return INVALID_ARGUMENT();
  }
  switch (uj_op) {
    case kCryptotestStreamOperationEncrypt:
      aes_state.op = kOtcryptoAesOperationEncrypt;
      break;
    case kCryptotestStreamOperationDecrypt:
      aes_state.op = kOtcryptoAesOperationDecrypt;
      break;
    default:
      LOG_ERROR("Unrecognized stream AES operation: %d", uj_op);
      return INVALID_ARGUMENT();
  }
  TRY(stream_import_aes_key(uj_init.key, uj_init.key_len, key_mode,
                            aes_state.keyblob, &aes_state.key));
  memcpy(aes_state.iv, uj_init.iv, kStreamAesBlockBytes);
  aes_state.active = true;
  return stream_send_ack(uj, 0);
}

static status_t handle_stream_aes_update(ujson_t *uj) {
  cryptotest_stream_chunk_t chunk;
  TRY(ujson_deserialize_cryptotest_stream_chunk_t(uj, &chunk));
  if (!aes_state.active || aes_state.finished ||
      chunk.data_len > STREAM_CMD_CHUNK_BYTES) {
    return FAILED_PRECONDITION();
  }
  if (chunk.data_len % kStreamAesBlockBytes != 0) {
    // Only CTR mode can process a partial (final) block.
    if (aes_state.mode != kOtcryptoAesModeCtr) {
      return INVALID_ARGUMENT();
    }
    aes_state.finished = true;
  }

  cryptotest_stream_chunk_t out;
  memset(&out, 0, sizeof(out));
  if (chunk.data_len > 0) {
    otcrypto_word32_buf_t iv = OTCRYPTO_MAKE_BUF(
        otcrypto_word32_buf_t, aes_state.iv, kStreamAesBlockWords);
    otcrypto_const_byte_buf_t input = OTCRYPTO_MAKE_BUF(
        otcrypto_const_byte_buf_t, chunk.data, chunk.data_len);
    otcrypto_byte_buf_t output =
        OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, out.data, chunk.data_len);
    TRY(otcrypto_aes(&aes_state.key, &iv, aes_state.mode, aes_state.op, &input,
                     kOtcryptoAesPaddingNull, &output));
  }
  out.data_len = chunk.data_len;
  aes_state.total_len += chunk.data_len;
  RESP_OK(ujson_serialize_cryptotest_stream_chunk_t, uj, &out);
  return OK_STATUS();
}

static status_t handle_stream_aes_final(ujson_t *uj) {
  size_t total = aes_state.total_len;
  memset(&aes_state, 0, sizeof(aes_state));
  return stream_send_ack(uj, total);
}

// ---------------------------------------------------------------------------
// AES-GCM
// ---------------------------------------------------------------------------

static struct {
  bool active;
  bool encrypt;
  size_t total_len;
  // The GCM context points into the keyblob, so both live here.
  uint32_t keyblob[2 * kStreamMaxKeyWords];
  otcrypto_blinded_key_t key;
  otcrypto_aes_gcm_context_t ctx;
} gcm_state;

static status_t handle_stream_gcm_init(ujson_t *uj) {
  cryptotest_stream_operation_t uj_op;
  cryptotest_stream_gcm_init_t uj_init;
  TRY(ujson_deserialize_cryptotest_stream_operation_t(uj, &uj_op));
  TRY(ujson_deserialize_cryptotest_stream_gcm_init_t(uj, &uj_init));
  memset(&gcm_state, 0, sizeof(gcm_state));

  if (uj_init.iv_len != 12 && uj_init.iv_len != 16) {
    LOG_ERROR("Unsupported AES-GCM IV length: %d", uj_init.iv_len);
    return INVALID_ARGUMENT();
  }
  uint32_t iv_buf[kStreamAesBlockWords];
  memcpy(iv_buf, uj_init.iv, uj_init.iv_len);
  otcrypto_const_word32_buf_t iv = OTCRYPTO_MAKE_BUF(
      otcrypto_const_word32_buf_t, iv_buf, uj_init.iv_len / sizeof(uint32_t));

  TRY(stream_import_aes_key(uj_init.key, uj_init.key_len,
                            kOtcryptoKeyModeAesGcm, gcm_state.keyblob,
                            &gcm_state.key));
  switch (uj_op) {
    case kCryptotestStreamOperationEncrypt:
      gcm_state.encrypt = true;
      TRY(otcrypto_aes_gcm_encrypt_init(&gcm_state.key, &iv, &gcm_state.ctx));
      break;
    case kCryptotestStreamOperationDecrypt:
      gcm_state.encrypt = false;
      TRY(otcrypto_aes_gcm_decrypt_init(&gcm_state.key, &iv, &gcm_state.ctx));
      break;
    default:
      LOG_ERROR("Unrecognized stream GCM operation: %d", uj_op);
      return INVALID_ARGUMENT();
  }
  gcm_state.active = true;
  return stream_send_ack(uj, 0);
}

static status_t handle_stream_gcm_update_aad(ujson_t *uj) {
  cryptotest_stream_chunk_t chunk;
  TRY(ujson_deserialize_cryptotest_stream_chunk_t(uj, &chunk));
  if (!gcm_state.active || chunk.data_len > STREAM_CMD_CHUNK_BYTES) {
    return FAILED_PRECONDITION();
  }
  if (chunk.data_len > 0) {
    otcrypto_const_byte_buf_t aad = OTCRYPTO_MAKE_BUF(
        otcrypto_const_byte_buf_t, chunk.data, chunk.data_len);
    TRY(otcrypto_aes_gcm_update_aad(&gcm_state.ctx, &aad));
  }
  return stream_send_ack(uj, chunk.data_len);
}

static status_t handle_stream_gcm_update(ujson_t *uj) {
  cryptotest_stream_chunk_t chunk;
  TRY(ujson_deserialize_cryptotest_stream_chunk_t(uj, &chunk));
  if (!gcm_state.active || chunk.data_len > STREAM_CMD_CHUNK_BYTES) {
    return FAILED_PRECONDITION();
  }
  // Output can include up to one buffered block from previous calls.
  uint8_t out_buf[STREAM_CMD_CHUNK_BYTES + kStreamAesBlockBytes];
  size_t written = 0;
  if (chunk.data_len > 0) {
    otcrypto_const_byte_buf_t input = OTCRYPTO_MAKE_BUF(
        otcrypto_const_byte_buf_t, chunk.data, chunk.data_len);
    otcrypto_byte_buf_t output =
        OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, out_buf, sizeof(out_buf));
    TRY(otcrypto_aes_gcm_update_encrypted_data(&gcm_state.ctx, &input, &output,
                                               &written));
  }
  if (written > STREAM_CMD_CHUNK_BYTES) {
    LOG_ERROR("GCM update produced %d bytes; send block-aligned chunks",
              written);
    return OUT_OF_RANGE();
  }
  gcm_state.total_len += chunk.data_len;
  cryptotest_stream_chunk_t out;
  memset(&out, 0, sizeof(out));
  memcpy(out.data, out_buf, written);
  out.data_len = written;
  RESP_OK(ujson_serialize_cryptotest_stream_chunk_t, uj, &out);
  return OK_STATUS();
}

static status_t handle_stream_gcm_final(ujson_t *uj) {
  cryptotest_stream_gcm_final_input_t uj_input;
  TRY(ujson_deserialize_cryptotest_stream_gcm_final_input_t(uj, &uj_input));
  if (!gcm_state.active) {
    return FAILED_PRECONDITION();
  }
  gcm_state.active = false;

  otcrypto_aes_gcm_tag_len_t tag_len;
  switch (uj_input.tag_len) {
    case 128 / 8:
      tag_len = kOtcryptoAesGcmTagLen128;
      break;
    case 96 / 8:
      tag_len = kOtcryptoAesGcmTagLen96;
      break;
    case 64 / 8:
      tag_len = kOtcryptoAesGcmTagLen64;
      break;
    case 32 / 8:
      tag_len = kOtcryptoAesGcmTagLen32;
      break;
    default:
      LOG_ERROR("Unsupported AES-GCM tag length: %d", uj_input.tag_len);
      return INVALID_ARGUMENT();
  }
  size_t tag_words = uj_input.tag_len / sizeof(uint32_t);

  cryptotest_stream_gcm_final_output_t out;
  memset(&out, 0, sizeof(out));
  uint32_t tag_data[STREAM_CMD_MAX_TAG_BYTES / sizeof(uint32_t)];
  otcrypto_byte_buf_t data =
      OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, out.data, kStreamAesBlockBytes);
  size_t written = 0;
  if (gcm_state.encrypt) {
    otcrypto_word32_buf_t tag =
        OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, tag_data, tag_words);
    TRY(otcrypto_aes_gcm_encrypt_final(&gcm_state.ctx, tag_len, &data, &written,
                                       &tag));
    memcpy(out.tag, tag_data, uj_input.tag_len);
    out.tag_len = uj_input.tag_len;
    out.tag_valid = true;
  } else {
    memcpy(tag_data, uj_input.tag, uj_input.tag_len);
    otcrypto_const_word32_buf_t tag =
        OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, tag_data, tag_words);
    hardened_bool_t success = kHardenedBoolFalse;
    TRY(otcrypto_aes_gcm_decrypt_final(&gcm_state.ctx, &tag, tag_len, &data,
                                       &written, &success));
    out.tag_valid = (success == kHardenedBoolTrue);
  }
  if (written > kStreamAesBlockBytes) {
    return INTERNAL();
  }
  out.data_len = written;
  memset(&gcm_state, 0, sizeof(gcm_state));
  RESP_OK(ujson_serialize_cryptotest_stream_gcm_final_output_t, uj, &out);
  return OK_STATUS();
}

// ---------------------------------------------------------------------------
// KMAC / cSHAKE / SHAKE (chunked input via hash_state.sha3_buf, chunked output
// via xof_out_buf)
// ---------------------------------------------------------------------------

static uint32_t xof_out_buf[STREAM_CMD_MAX_XOF_OUT_BYTES / sizeof(uint32_t)];
static size_t xof_out_len = 0;

static struct {
  bool active;
  bool is_kmac256;
  uint8_t key[STREAM_CMD_MAX_KMAC_KEY_BYTES];
  size_t key_len;
  uint8_t cust[STREAM_CMD_MAX_PREFIX_BYTES];
  size_t cust_len;
  size_t out_len;
  size_t msg_len;
} kmac_state;

static struct {
  bool active;
  bool is_cshake256;
  uint8_t func_name[STREAM_CMD_MAX_PREFIX_BYTES];
  size_t func_name_len;
  uint8_t cust[STREAM_CMD_MAX_PREFIX_BYTES];
  size_t cust_len;
  size_t out_len;
  size_t msg_len;
} cshake_state;

static struct {
  bool active;
  bool is_shake256;
  size_t out_len;
  size_t msg_len;
} shake_state;

static status_t handle_stream_kmac_init(ujson_t *uj) {
  cryptotest_stream_kmac_init_t init;
  TRY(ujson_deserialize_cryptotest_stream_kmac_init_t(uj, &init));
  if (init.key_len > STREAM_CMD_MAX_KMAC_KEY_BYTES ||
      init.cust_len > STREAM_CMD_MAX_PREFIX_BYTES || init.out_len < 4 ||
      init.out_len > STREAM_CMD_MAX_XOF_OUT_BYTES) {
    return INVALID_ARGUMENT();
  }
  memset(&kmac_state, 0, sizeof(kmac_state));
  hash_state.active = false;
  cshake_state.active = false;
  shake_state.active = false;
  kmac_state.is_kmac256 = init.is_kmac256;
  memcpy(kmac_state.key, init.key, init.key_len);
  kmac_state.key_len = init.key_len;
  memcpy(kmac_state.cust, init.cust, init.cust_len);
  kmac_state.cust_len = init.cust_len;
  kmac_state.out_len = init.out_len;
  kmac_state.active = true;
  return stream_send_ack(uj, 0);
}

static status_t handle_stream_kmac_update(ujson_t *uj) {
  cryptotest_stream_chunk_t chunk;
  TRY(ujson_deserialize_cryptotest_stream_chunk_t(uj, &chunk));
  if (!kmac_state.active || chunk.data_len > STREAM_CMD_CHUNK_BYTES) {
    return FAILED_PRECONDITION();
  }
  if (kmac_state.msg_len + chunk.data_len >
      STREAM_CMD_MAX_BUFFERED_HASH_BYTES) {
    return OUT_OF_RANGE();
  }
  memcpy(&hash_state.sha3_buf[kmac_state.msg_len], chunk.data, chunk.data_len);
  kmac_state.msg_len += chunk.data_len;
  return stream_send_ack(uj, kmac_state.msg_len);
}

static status_t handle_stream_kmac_final(ujson_t *uj) {
  if (!kmac_state.active) {
    return FAILED_PRECONDITION();
  }
  size_t key_words = ceil_div(kmac_state.key_len, sizeof(uint32_t));
  if (key_words == 0 ||
      key_words > STREAM_CMD_MAX_KMAC_KEY_BYTES / sizeof(uint32_t)) {
    return INVALID_ARGUMENT();
  }
  uint32_t share0[STREAM_CMD_MAX_KMAC_KEY_BYTES / sizeof(uint32_t)] = {0};
  uint32_t share1[STREAM_CMD_MAX_KMAC_KEY_BYTES / sizeof(uint32_t)] = {0};
  memcpy(share0, kmac_state.key, kmac_state.key_len);
  for (size_t i = 0; i < key_words; ++i) {
    uint32_t m = kStreamKeyMask[i % ARRAYSIZE(kStreamKeyMask)];
    share0[i] ^= m;
    share1[i] = m;
  }
  otcrypto_const_word32_buf_t s0 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, share0, key_words);
  otcrypto_const_word32_buf_t s1 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, share1, key_words);

  otcrypto_key_security_level_t sec_level;
  TRY(determine_security_level(&sec_level));
  uint32_t keyblob[2 * (STREAM_CMD_MAX_KMAC_KEY_BYTES / sizeof(uint32_t))];
  otcrypto_blinded_key_t key = {
      .config =
          {
              .version = otcrypto_lib_version(),
              .key_mode = kmac_state.is_kmac256 ? kOtcryptoKeyModeKmac256
                                                : kOtcryptoKeyModeKmac128,
              .key_length = kmac_state.key_len,
              .hw_backed = kHardenedBoolFalse,
              .security_level = sec_level,
          },
      .keyblob_length = 2 * key_words * sizeof(uint32_t),
      .keyblob = keyblob,
  };
  TRY(otcrypto_import_blinded_key(&s0, &s1, &key));

  otcrypto_const_byte_buf_t msg = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, hash_state.sha3_buf, kmac_state.msg_len);
  otcrypto_const_byte_buf_t cust = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, kmac_state.cust, kmac_state.cust_len);
  size_t tag_words = ceil_div(kmac_state.out_len, sizeof(uint32_t));
  otcrypto_word32_buf_t tag =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, xof_out_buf, tag_words);

  TRY(otcrypto_kmac(&key, &msg, &cust, kmac_state.out_len, &tag));
  xof_out_len = kmac_state.out_len;
  memset(&kmac_state, 0, sizeof(kmac_state));
  return stream_send_ack(uj, xof_out_len);
}

static status_t handle_stream_cshake_init(ujson_t *uj) {
  cryptotest_stream_cshake_init_t init;
  TRY(ujson_deserialize_cryptotest_stream_cshake_init_t(uj, &init));
  if (init.func_name_len > STREAM_CMD_MAX_PREFIX_BYTES ||
      init.cust_len > STREAM_CMD_MAX_PREFIX_BYTES ||
      init.func_name_len + init.cust_len > STREAM_CMD_MAX_PREFIX_BYTES ||
      init.out_len == 0 || init.out_len > STREAM_CMD_MAX_XOF_OUT_BYTES) {
    return INVALID_ARGUMENT();
  }
  memset(&cshake_state, 0, sizeof(cshake_state));
  hash_state.active = false;
  kmac_state.active = false;
  shake_state.active = false;
  cshake_state.is_cshake256 = init.is_cshake256;
  memcpy(cshake_state.func_name, init.func_name, init.func_name_len);
  cshake_state.func_name_len = init.func_name_len;
  memcpy(cshake_state.cust, init.cust, init.cust_len);
  cshake_state.cust_len = init.cust_len;
  cshake_state.out_len = init.out_len;
  cshake_state.active = true;
  return stream_send_ack(uj, 0);
}

static status_t handle_stream_cshake_update(ujson_t *uj) {
  cryptotest_stream_chunk_t chunk;
  TRY(ujson_deserialize_cryptotest_stream_chunk_t(uj, &chunk));
  if (!cshake_state.active || chunk.data_len > STREAM_CMD_CHUNK_BYTES) {
    return FAILED_PRECONDITION();
  }
  if (cshake_state.msg_len + chunk.data_len >
      STREAM_CMD_MAX_BUFFERED_HASH_BYTES) {
    return OUT_OF_RANGE();
  }
  memcpy(&hash_state.sha3_buf[cshake_state.msg_len], chunk.data,
         chunk.data_len);
  cshake_state.msg_len += chunk.data_len;
  return stream_send_ack(uj, cshake_state.msg_len);
}

static status_t handle_stream_cshake_final(ujson_t *uj) {
  if (!cshake_state.active) {
    return FAILED_PRECONDITION();
  }
  otcrypto_const_byte_buf_t msg = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, hash_state.sha3_buf, cshake_state.msg_len);
  otcrypto_const_byte_buf_t fn =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, cshake_state.func_name,
                        cshake_state.func_name_len);
  otcrypto_const_byte_buf_t cust = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, cshake_state.cust, cshake_state.cust_len);
  size_t out_words = ceil_div(cshake_state.out_len, sizeof(uint32_t));
  otcrypto_hash_digest_t digest = {
      .data = xof_out_buf,
      .len = out_words,
  };
  if (cshake_state.is_cshake256) {
    TRY(otcrypto_cshake256(&msg, &fn, &cust, &digest));
  } else {
    TRY(otcrypto_cshake128(&msg, &fn, &cust, &digest));
  }
  xof_out_len = cshake_state.out_len;
  memset(&cshake_state, 0, sizeof(cshake_state));
  return stream_send_ack(uj, xof_out_len);
}

static status_t handle_stream_cshake_mct_iter(ujson_t *uj) {
  cryptotest_stream_cshake_mct_input_t in;
  TRY(ujson_deserialize_cryptotest_stream_cshake_mct_input_t(uj, &in));
  if (in.min_out_len < 32 || in.max_out_len < in.min_out_len ||
      in.max_out_len > STREAM_CMD_MAX_XOF_OUT_BYTES * 8 ||
      in.out_len_increment == 0 || in.out_len_increment % 32 != 0 ||
      in.min_out_len % 32 != 0 || in.output_len < in.min_out_len ||
      in.output_len > in.max_out_len || in.output_len % 32 != 0 ||
      in.msg_len > STREAM_CMD_MCT_MSG_BYTES ||
      in.cust_len > STREAM_CMD_MAX_PREFIX_BYTES) {
    return INVALID_ARGUMENT();
  }

  uint32_t range = (in.max_out_len - in.min_out_len) + 1;
  uint32_t out_len_bits = in.output_len;
  uint8_t inner_msg[STREAM_CMD_AES_BLOCK_BYTES] = {0};
  memcpy(inner_msg, in.msg,
         in.msg_len < sizeof(inner_msg) ? in.msg_len : sizeof(inner_msg));
  uint8_t cust[STREAM_CMD_MAX_PREFIX_BYTES] = {0};
  size_t cust_len = in.cust_len;
  memcpy(cust, in.cust, cust_len);
  otcrypto_const_byte_buf_t fn_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);

  size_t last_digest_bytes = 0;
  for (size_t j = 0; j < 1000; ++j) {
    size_t out_bytes = out_len_bits / 8;
    size_t out_words = out_bytes / sizeof(uint32_t);
    otcrypto_const_byte_buf_t msg_buf = OTCRYPTO_MAKE_BUF(
        otcrypto_const_byte_buf_t, inner_msg, sizeof(inner_msg));
    otcrypto_const_byte_buf_t cust_buf =
        OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, cust, cust_len);
    otcrypto_hash_digest_t digest = {
        .data = xof_out_buf,
        .len = out_words,
    };
    if (in.is_cshake256) {
      TRY(otcrypto_cshake256(&msg_buf, &fn_buf, &cust_buf, &digest));
    } else {
      TRY(otcrypto_cshake128(&msg_buf, &fn_buf, &cust_buf, &digest));
    }
    last_digest_bytes = out_bytes;

    const uint8_t *out_b = (const uint8_t *)xof_out_buf;
    uint8_t rm0 = out_b[out_bytes - 2];
    uint8_t rm1 = out_b[out_bytes - 1];
    uint32_t rightmost = ((uint32_t)rm0 << 8) | (uint32_t)rm1;
    out_len_bits =
        in.min_out_len +
        ((rightmost % range) / in.out_len_increment) * in.out_len_increment;

    uint8_t raw[18];
    memcpy(raw, inner_msg, 16);
    raw[16] = rm0;
    raw[17] = rm1;
    if (in.hex_customization) {
      memcpy(cust, raw, sizeof(raw));
    } else {
      for (size_t k = 0; k < sizeof(raw); ++k) {
        cust[k] = (uint8_t)((raw[k] % 26) + 65);
      }
    }
    cust_len = sizeof(raw);

    memset(inner_msg, 0, sizeof(inner_msg));
    memcpy(inner_msg, out_b,
           out_bytes < sizeof(inner_msg) ? out_bytes : sizeof(inner_msg));
  }

  xof_out_len = last_digest_bytes;
  cryptotest_stream_cshake_mct_output_t out;
  memset(&out, 0, sizeof(out));
  out.digest_len = last_digest_bytes;
  out.next_output_len = out_len_bits;
  memcpy(out.next_msg, inner_msg, sizeof(inner_msg));
  memcpy(out.next_cust, cust, cust_len);
  out.next_cust_len = cust_len;
  RESP_OK(ujson_serialize_cryptotest_stream_cshake_mct_output_t, uj, &out);
  return OK_STATUS();
}

static status_t handle_stream_shake_init(ujson_t *uj) {
  cryptotest_stream_shake_init_t init;
  TRY(ujson_deserialize_cryptotest_stream_shake_init_t(uj, &init));
  if (init.out_len == 0 || init.out_len > STREAM_CMD_MAX_XOF_OUT_BYTES) {
    return INVALID_ARGUMENT();
  }
  memset(&shake_state, 0, sizeof(shake_state));
  hash_state.active = false;
  kmac_state.active = false;
  cshake_state.active = false;
  shake_state.is_shake256 = init.is_shake256;
  shake_state.out_len = init.out_len;
  shake_state.active = true;
  return stream_send_ack(uj, 0);
}

static status_t handle_stream_shake_update(ujson_t *uj) {
  cryptotest_stream_chunk_t chunk;
  TRY(ujson_deserialize_cryptotest_stream_chunk_t(uj, &chunk));
  if (!shake_state.active || chunk.data_len > STREAM_CMD_CHUNK_BYTES) {
    return FAILED_PRECONDITION();
  }
  if (shake_state.msg_len + chunk.data_len >
      STREAM_CMD_MAX_BUFFERED_HASH_BYTES) {
    return OUT_OF_RANGE();
  }
  memcpy(&hash_state.sha3_buf[shake_state.msg_len], chunk.data, chunk.data_len);
  shake_state.msg_len += chunk.data_len;
  return stream_send_ack(uj, shake_state.msg_len);
}

static status_t handle_stream_shake_final(ujson_t *uj) {
  if (!shake_state.active) {
    return FAILED_PRECONDITION();
  }
  otcrypto_const_byte_buf_t msg = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, hash_state.sha3_buf, shake_state.msg_len);
  // The cryptolib produces whole words; round up and truncate on read.
  otcrypto_hash_digest_t digest = {
      .data = xof_out_buf,
      .len = ceil_div(shake_state.out_len, sizeof(uint32_t)),
  };
  if (shake_state.is_shake256) {
    TRY(otcrypto_shake256(&msg, &digest));
  } else {
    TRY(otcrypto_shake128(&msg, &digest));
  }
  xof_out_len = shake_state.out_len;
  memset(&shake_state, 0, sizeof(shake_state));
  return stream_send_ack(uj, xof_out_len);
}

static status_t handle_stream_read_output(ujson_t *uj) {
  cryptotest_stream_read_output_req_t req;
  TRY(ujson_deserialize_cryptotest_stream_read_output_req_t(uj, &req));
  if (req.len > STREAM_CMD_CHUNK_BYTES || req.offset > xof_out_len ||
      req.len > xof_out_len - req.offset) {
    return OUT_OF_RANGE();
  }
  cryptotest_stream_chunk_t chunk;
  memset(&chunk, 0, sizeof(chunk));
  memcpy(chunk.data, ((const uint8_t *)xof_out_buf) + req.offset, req.len);
  chunk.data_len = req.len;
  RESP_OK(ujson_serialize_cryptotest_stream_chunk_t, uj, &chunk);
  return OK_STATUS();
}

status_t handle_stream(ujson_t *uj) {
  cryptotest_stream_subcommand_t cmd;
  TRY(ujson_deserialize_cryptotest_stream_subcommand_t(uj, &cmd));
  switch (cmd) {
    case kCryptotestStreamSubcommandHashInit:
      return handle_stream_hash_init(uj);
    case kCryptotestStreamSubcommandHashUpdate:
      return handle_stream_hash_update(uj);
    case kCryptotestStreamSubcommandHashFinal:
      return handle_stream_hash_final(uj);
    case kCryptotestStreamSubcommandAesInit:
      return handle_stream_aes_init(uj);
    case kCryptotestStreamSubcommandAesUpdate:
      return handle_stream_aes_update(uj);
    case kCryptotestStreamSubcommandAesFinal:
      return handle_stream_aes_final(uj);
    case kCryptotestStreamSubcommandGcmInit:
      return handle_stream_gcm_init(uj);
    case kCryptotestStreamSubcommandGcmUpdateAad:
      return handle_stream_gcm_update_aad(uj);
    case kCryptotestStreamSubcommandGcmUpdate:
      return handle_stream_gcm_update(uj);
    case kCryptotestStreamSubcommandGcmFinal:
      return handle_stream_gcm_final(uj);
    case kCryptotestStreamSubcommandKmacInit:
      return handle_stream_kmac_init(uj);
    case kCryptotestStreamSubcommandKmacUpdate:
      return handle_stream_kmac_update(uj);
    case kCryptotestStreamSubcommandKmacFinal:
      return handle_stream_kmac_final(uj);
    case kCryptotestStreamSubcommandCshakeInit:
      return handle_stream_cshake_init(uj);
    case kCryptotestStreamSubcommandCshakeUpdate:
      return handle_stream_cshake_update(uj);
    case kCryptotestStreamSubcommandCshakeFinal:
      return handle_stream_cshake_final(uj);
    case kCryptotestStreamSubcommandCshakeMctIter:
      return handle_stream_cshake_mct_iter(uj);
    case kCryptotestStreamSubcommandShakeInit:
      return handle_stream_shake_init(uj);
    case kCryptotestStreamSubcommandShakeUpdate:
      return handle_stream_shake_update(uj);
    case kCryptotestStreamSubcommandShakeFinal:
      return handle_stream_shake_final(uj);
    case kCryptotestStreamSubcommandReadOutput:
      return handle_stream_read_output(uj);
    default:
      LOG_ERROR("Unrecognized stream subcommand: %d", cmd);
      return INVALID_ARGUMENT();
  }
  return OK_STATUS();
}
