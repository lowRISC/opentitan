// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Chunked ("streaming") transfer handlers. See json/stream_commands.h for the
// Init/Update/Final protocol.

#include "sw/device/tests/crypto/cryptotest/firmware/stream.h"

#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/crypto/include/aes.h"
#include "sw/device/lib/crypto/include/aes_gcm.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/key_transport.h"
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
    default:
      LOG_ERROR("Unrecognized stream subcommand: %d", cmd);
      return INVALID_ARGUMENT();
  }
  return OK_STATUS();
}
