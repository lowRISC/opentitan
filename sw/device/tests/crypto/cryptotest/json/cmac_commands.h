// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_CMAC_COMMANDS_H_
#define OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_CMAC_COMMANDS_H_
#include "sw/device/lib/ujson/ujson_derive.h"
#ifdef __cplusplus
extern "C" {
#endif

#define MODULE_ID MAKE_MODULE_ID('j', 'c', 'm')

#define CMAC_CMD_MAX_KEY_BYTES 32  // 256 / 8
#define CMAC_CMD_MAX_TAG_BYTES 16  // 128 / 8
#define CMAC_CMD_MAX_CHUNK_BYTES 1024

// CMAC-AES chunked protocol (one exchange per test case):
//
//   host -> CryptotestCommand::Cmac
//   host -> CryptotestCmacRequest  {key, msg_len, tag_len, verify, tag}
//   repeat ceil(msg_len / CMAC_CMD_MAX_CHUNK_BYTES) times:
//     host -> CryptotestCmacChunk  {data, data_len}
//             (data_len == min(remaining, CMAC_CMD_MAX_CHUNK_BYTES))
//     dev  -> RESP_OK CryptotestCmacAck {bytes_received}
//   dev  -> RESP_OK CryptotestCmacOutput {tag, tag_len, tag_valid}
//
// The per-chunk ack provides flow control on the SPI console. The device
// streams the chunks through otcrypto_cmac_init/update/final, so the message
// size is not bounded by device RAM. For `verify` requests the device compares
// the computed tag with the supplied one and reports `tag_valid`.

// clang-format off

#define CMAC_REQUEST(field, string) \
    field(key, uint8_t, CMAC_CMD_MAX_KEY_BYTES) \
    field(key_len, size_t) \
    field(msg_len, size_t) \
    field(tag_len, size_t) \
    field(verify, bool) \
    field(tag, uint8_t, CMAC_CMD_MAX_TAG_BYTES)
UJSON_SERDE_STRUCT(CryptotestCmacRequest, cryptotest_cmac_request_t, CMAC_REQUEST);

#define CMAC_CHUNK(field, string) \
    field(data, uint8_t, CMAC_CMD_MAX_CHUNK_BYTES) \
    field(data_len, size_t)
UJSON_SERDE_STRUCT(CryptotestCmacChunk, cryptotest_cmac_chunk_t, CMAC_CHUNK);

#define CMAC_ACK(field, string) \
    field(bytes_received, size_t)
UJSON_SERDE_STRUCT(CryptotestCmacAck, cryptotest_cmac_ack_t, CMAC_ACK);

#define CMAC_OUTPUT(field, string) \
    field(tag, uint8_t, CMAC_CMD_MAX_TAG_BYTES) \
    field(tag_len, size_t) \
    field(tag_valid, bool)
UJSON_SERDE_STRUCT(CryptotestCmacOutput, cryptotest_cmac_output_t, CMAC_OUTPUT);

#undef MODULE_ID

// clang-format on

#ifdef __cplusplus
}
#endif
#endif  // OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_CMAC_COMMANDS_H_
