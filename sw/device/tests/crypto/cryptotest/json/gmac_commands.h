// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_GMAC_COMMANDS_H_
#define OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_GMAC_COMMANDS_H_
#include "sw/device/lib/ujson/ujson_derive.h"
#ifdef __cplusplus
extern "C" {
#endif

#define MODULE_ID MAKE_MODULE_ID('j', 'g', 'm')

#define GMAC_CMD_MAX_KEY_BYTES 32  // 256 / 8
#define GMAC_CMD_MAX_IV_BYTES 16   // 128 / 8
#define GMAC_CMD_MAX_TAG_BYTES 16  // 128 / 8
#define GMAC_CMD_MAX_CHUNK_BYTES 1024

// AES-GMAC (AES-GCM with an empty payload) chunked protocol, one exchange per
// test case:
//
//   host -> CryptotestCommand::Gmac
//   host -> CryptotestGmacRequest {encrypt, key, iv, aad_len, tag_len, tag}
//   repeat ceil(aad_len / GMAC_CMD_MAX_CHUNK_BYTES) times:
//     host -> CryptotestGmacChunk {data, data_len}
//             (data_len == min(remaining, GMAC_CMD_MAX_CHUNK_BYTES))
//     dev  -> RESP_OK CryptotestGmacAck {bytes_received}
//   dev  -> RESP_OK CryptotestGmacOutput {tag, tag_len, tag_valid}
//
// The device runs otcrypto_aes_gcm_{encrypt,decrypt}_init, one
// otcrypto_aes_gcm_update_aad per chunk and the matching *_final call. For
// decryption the tag check is done by otcrypto_aes_gcm_decrypt_final.

// clang-format off

#define GMAC_REQUEST(field, string) \
    field(encrypt, bool) \
    field(key, uint8_t, GMAC_CMD_MAX_KEY_BYTES) \
    field(key_len, size_t) \
    field(iv, uint8_t, GMAC_CMD_MAX_IV_BYTES) \
    field(iv_len, size_t) \
    field(aad_len, size_t) \
    field(tag, uint8_t, GMAC_CMD_MAX_TAG_BYTES) \
    field(tag_len, size_t)
UJSON_SERDE_STRUCT(CryptotestGmacRequest, cryptotest_gmac_request_t, GMAC_REQUEST);

#define GMAC_CHUNK(field, string) \
    field(data, uint8_t, GMAC_CMD_MAX_CHUNK_BYTES) \
    field(data_len, size_t)
UJSON_SERDE_STRUCT(CryptotestGmacChunk, cryptotest_gmac_chunk_t, GMAC_CHUNK);

#define GMAC_ACK(field, string) \
    field(bytes_received, size_t)
UJSON_SERDE_STRUCT(CryptotestGmacAck, cryptotest_gmac_ack_t, GMAC_ACK);

#define GMAC_OUTPUT(field, string) \
    field(tag, uint8_t, GMAC_CMD_MAX_TAG_BYTES) \
    field(tag_len, size_t) \
    field(tag_valid, bool)
UJSON_SERDE_STRUCT(CryptotestGmacOutput, cryptotest_gmac_output_t, GMAC_OUTPUT);

#undef MODULE_ID

// clang-format on

#ifdef __cplusplus
}
#endif
#endif  // OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_GMAC_COMMANDS_H_
