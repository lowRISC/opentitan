// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_STREAM_COMMANDS_H_
#define OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_STREAM_COMMANDS_H_
#include "sw/device/lib/ujson/ujson_derive.h"
#ifdef __cplusplus
extern "C" {
#endif

#define MODULE_ID MAKE_MODULE_ID('j', 's', 't')

// Chunked ("streaming") transfer of large messages.
//
// Pattern (reusable by other algorithms, e.g. CMAC/GMAC):
//   1. `<Alg>Init`   + algorithm-specific parameters (key, IV, mode, ...).
//                    The device stores the operation state in static memory
//                    and replies with a `CryptotestStreamAck`.
//   2. `<Alg>Update` + one `CryptotestStreamChunk` (<= STREAM_CMD_CHUNK_BYTES)
//                    per call, repeated as often as needed. The device feeds
//                    the chunk to the cryptolib streaming API and replies with
//                    either an ack or a `CryptotestStreamChunk` carrying the
//                    output produced for that chunk (cipher modes).
//   3. `<Alg>Final`  + optional final parameters (e.g. expected tag). The
//                    device finishes the operation, wipes its state and
//                    replies with the final result.
// A new `Init` always discards any unfinished operation of the same kind.
//
// Implementations:
//   - Hash: SHA-2 uses otcrypto_sha2_init/update/final. The cryptolib has no
//     streaming SHA-3 API, so SHA-3 chunks are accumulated in a device-side
//     buffer of STREAM_CMD_MAX_BUFFERED_HASH_BYTES and hashed one-shot in
//     `HashFinal`.
//   - Aes (ECB/CBC/CFB128/OFB/CTR): one otcrypto_aes call per chunk, with the
//     IV chained by the cryptolib (it writes the next chaining value back into
//     the IV buffer). Every chunk except the last must be a multiple of 16
//     bytes; only CTR accepts a partial last block.
//   - Gcm: otcrypto_aes_gcm_{encrypt,decrypt}_init / update_aad /
//     update_encrypted_data / {encrypt,decrypt}_final.
//   - Kmac / Cshake / Shake: the message is accumulated in the SHA-3 buffer
//     and processed one-shot in `Final` (otcrypto_kmac,
//     otcrypto_cshake{128,256}, otcrypto_shake{128,256}). The output (up to
//     STREAM_CMD_MAX_XOF_OUT_BYTES) stays on the device and is fetched in
//     chunks with `ReadOutput`.

#define STREAM_CMD_CHUNK_BYTES 1024
#define STREAM_CMD_MAX_BUFFERED_HASH_BYTES 8192
#define STREAM_CMD_MAX_DIGEST_BYTES 64  // 512 / 8
#define STREAM_CMD_MAX_KEY_BYTES 32     // 256 / 8
#define STREAM_CMD_MAX_KMAC_KEY_BYTES 64
#define STREAM_CMD_MAX_PREFIX_BYTES 36
#define STREAM_CMD_MAX_XOF_OUT_BYTES 8192
#define STREAM_CMD_MCT_MSG_BYTES 32
#define STREAM_CMD_AES_BLOCK_BYTES 16
#define STREAM_CMD_MAX_TAG_BYTES 16

// clang-format off

#define STREAM_SUBCOMMAND(_, value) \
    value(_, HashInit) \
    value(_, HashUpdate) \
    value(_, HashFinal) \
    value(_, AesInit) \
    value(_, AesUpdate) \
    value(_, AesFinal) \
    value(_, GcmInit) \
    value(_, GcmUpdateAad) \
    value(_, GcmUpdate) \
    value(_, GcmFinal) \
    value(_, KmacInit) \
    value(_, KmacUpdate) \
    value(_, KmacFinal) \
    value(_, CshakeInit) \
    value(_, CshakeUpdate) \
    value(_, CshakeFinal) \
    value(_, CshakeMctIter) \
    value(_, ShakeInit) \
    value(_, ShakeUpdate) \
    value(_, ShakeFinal) \
    value(_, ReadOutput)
UJSON_SERDE_ENUM(CryptotestStreamSubcommand, cryptotest_stream_subcommand_t, STREAM_SUBCOMMAND);

// Generic data chunk, used for both inputs and outputs.
#define STREAM_CHUNK(field, string) \
    field(data, uint8_t, STREAM_CMD_CHUNK_BYTES) \
    field(data_len, uint32_t)
UJSON_SERDE_STRUCT(CryptotestStreamChunk, cryptotest_stream_chunk_t, STREAM_CHUNK);

// Generic acknowledgement; `total_len` is the number of bytes consumed by the
// current operation so far.
#define STREAM_ACK(field, string) \
    field(total_len, uint32_t)
UJSON_SERDE_STRUCT(CryptotestStreamAck, cryptotest_stream_ack_t, STREAM_ACK);

// --- Hash ---
#define STREAM_HASH_MODE(_, value) \
    value(_, Sha256) \
    value(_, Sha384) \
    value(_, Sha512) \
    value(_, Sha3_224) \
    value(_, Sha3_256) \
    value(_, Sha3_384) \
    value(_, Sha3_512)
UJSON_SERDE_ENUM(CryptotestStreamHashMode, cryptotest_stream_hash_mode_t, STREAM_HASH_MODE);

#define STREAM_HASH_DIGEST(field, string) \
    field(digest, uint8_t, STREAM_CMD_MAX_DIGEST_BYTES) \
    field(digest_len, uint32_t)
UJSON_SERDE_STRUCT(CryptotestStreamHashDigest, cryptotest_stream_hash_digest_t, STREAM_HASH_DIGEST);

// --- AES block modes ---
#define STREAM_AES_MODE(_, value) \
    value(_, Ecb) \
    value(_, Cbc) \
    value(_, Cfb) \
    value(_, Ofb) \
    value(_, Ctr)
UJSON_SERDE_ENUM(CryptotestStreamAesMode, cryptotest_stream_aes_mode_t, STREAM_AES_MODE);

#define STREAM_OPERATION(_, value) \
    value(_, Encrypt) \
    value(_, Decrypt)
UJSON_SERDE_ENUM(CryptotestStreamOperation, cryptotest_stream_operation_t, STREAM_OPERATION);

#define STREAM_AES_INIT(field, string) \
    field(key, uint8_t, STREAM_CMD_MAX_KEY_BYTES) \
    field(key_len, uint32_t) \
    field(iv, uint8_t, STREAM_CMD_AES_BLOCK_BYTES)
UJSON_SERDE_STRUCT(CryptotestStreamAesInit, cryptotest_stream_aes_init_t, STREAM_AES_INIT);

// --- AES-GCM ---
#define STREAM_GCM_INIT(field, string) \
    field(key, uint8_t, STREAM_CMD_MAX_KEY_BYTES) \
    field(key_len, uint32_t) \
    field(iv, uint8_t, STREAM_CMD_AES_BLOCK_BYTES) \
    field(iv_len, uint32_t)
UJSON_SERDE_STRUCT(CryptotestStreamGcmInit, cryptotest_stream_gcm_init_t, STREAM_GCM_INIT);

// `tag` is the expected tag for decryption (ignored for encryption).
#define STREAM_GCM_FINAL_INPUT(field, string) \
    field(tag, uint8_t, STREAM_CMD_MAX_TAG_BYTES) \
    field(tag_len, uint32_t)
UJSON_SERDE_STRUCT(CryptotestStreamGcmFinalInput, cryptotest_stream_gcm_final_input_t, STREAM_GCM_FINAL_INPUT);

// `data` holds the remaining (<= 1 block) output; `tag` the computed tag for
// encryption.
#define STREAM_GCM_FINAL_OUTPUT(field, string) \
    field(data, uint8_t, STREAM_CMD_AES_BLOCK_BYTES) \
    field(data_len, uint32_t) \
    field(tag, uint8_t, STREAM_CMD_MAX_TAG_BYTES) \
    field(tag_len, uint32_t) \
    field(tag_valid, bool)
UJSON_SERDE_STRUCT(CryptotestStreamGcmFinalOutput, cryptotest_stream_gcm_final_output_t, STREAM_GCM_FINAL_OUTPUT);

// --- KMAC / cSHAKE (chunked input + chunked output) ---
#define STREAM_KMAC_INIT(field, string) \
    field(is_kmac256, bool) \
    field(key, uint8_t, STREAM_CMD_MAX_KMAC_KEY_BYTES) \
    field(key_len, uint32_t) \
    field(cust, uint8_t, STREAM_CMD_MAX_PREFIX_BYTES) \
    field(cust_len, uint32_t) \
    field(out_len, uint32_t)
UJSON_SERDE_STRUCT(CryptotestStreamKmacInit, cryptotest_stream_kmac_init_t, STREAM_KMAC_INIT);

#define STREAM_CSHAKE_INIT(field, string) \
    field(is_cshake256, bool) \
    field(func_name, uint8_t, STREAM_CMD_MAX_PREFIX_BYTES) \
    field(func_name_len, uint32_t) \
    field(cust, uint8_t, STREAM_CMD_MAX_PREFIX_BYTES) \
    field(cust_len, uint32_t) \
    field(out_len, uint32_t)
UJSON_SERDE_STRUCT(CryptotestStreamCshakeInit, cryptotest_stream_cshake_init_t, STREAM_CSHAKE_INIT);

#define STREAM_CSHAKE_MCT_INPUT(field, string) \
    field(is_cshake256, bool) \
    field(hex_customization, bool) \
    field(min_out_len, uint32_t) \
    field(max_out_len, uint32_t) \
    field(out_len_increment, uint32_t) \
    field(output_len, uint32_t) \
    field(msg, uint8_t, STREAM_CMD_MCT_MSG_BYTES) \
    field(msg_len, uint32_t) \
    field(cust, uint8_t, STREAM_CMD_MAX_PREFIX_BYTES) \
    field(cust_len, uint32_t)
UJSON_SERDE_STRUCT(CryptotestStreamCshakeMctInput, cryptotest_stream_cshake_mct_input_t, STREAM_CSHAKE_MCT_INPUT);

#define STREAM_CSHAKE_MCT_OUTPUT(field, string) \
    field(digest_len, uint32_t) \
    field(next_output_len, uint32_t) \
    field(next_msg, uint8_t, STREAM_CMD_AES_BLOCK_BYTES) \
    field(next_cust, uint8_t, STREAM_CMD_MAX_PREFIX_BYTES) \
    field(next_cust_len, uint32_t)
UJSON_SERDE_STRUCT(CryptotestStreamCshakeMctOutput, cryptotest_stream_cshake_mct_output_t, STREAM_CSHAKE_MCT_OUTPUT);

#define STREAM_SHAKE_INIT(field, string) \
    field(is_shake256, bool) \
    field(out_len, uint32_t)
UJSON_SERDE_STRUCT(CryptotestStreamShakeInit, cryptotest_stream_shake_init_t, STREAM_SHAKE_INIT);

#define STREAM_READ_OUTPUT_REQ(field, string) \
    field(offset, uint32_t) \
    field(len, uint32_t)
UJSON_SERDE_STRUCT(CryptotestStreamReadOutputReq, cryptotest_stream_read_output_req_t, STREAM_READ_OUTPUT_REQ);

#undef MODULE_ID

// clang-format on

#ifdef __cplusplus
}
#endif
#endif  // OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_STREAM_COMMANDS_H_
