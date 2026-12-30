// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_AES_KWP_COMMANDS_H_
#define OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_AES_KWP_COMMANDS_H_
#include "sw/device/lib/ujson/ujson_derive.h"
#ifdef __cplusplus
extern "C" {
#endif

#define MODULE_ID MAKE_MODULE_ID('j', 'k', 'w')

#define AES_KWP_CMD_MAX_KEY_BYTES 32  // 256 / 8
// ACVP AES-KWP payloads are at most 4096 bits; the wrapped output adds the
// 64-bit integrity semiblock and up to 7 bytes of padding.
#define AES_KWP_CMD_MAX_PAYLOAD_BYTES 512
#define AES_KWP_CMD_MAX_DATA_BYTES 520  // payload + 8

// AES-KWP (SP 800-38F KWP-AE / KWP-AD with the forward cipher):
//
//   host -> CryptotestCommand::AesKwp
//   host -> CryptotestAesKwpRequest {encrypt, key, input}
//   dev  -> RESP_OK CryptotestAesKwpOutput {output, success}
//
// For unwrap, `success` is false if the integrity check failed (ACVP
// `testPassed: false`).

// clang-format off

#define AES_KWP_REQUEST(field, string) \
    field(encrypt, bool) \
    field(key, uint8_t, AES_KWP_CMD_MAX_KEY_BYTES) \
    field(key_len, size_t) \
    field(input, uint8_t, AES_KWP_CMD_MAX_DATA_BYTES) \
    field(input_len, size_t)
UJSON_SERDE_STRUCT(CryptotestAesKwpRequest, cryptotest_aes_kwp_request_t, AES_KWP_REQUEST);

#define AES_KWP_OUTPUT(field, string) \
    field(output, uint8_t, AES_KWP_CMD_MAX_DATA_BYTES) \
    field(output_len, size_t) \
    field(success, bool)
UJSON_SERDE_STRUCT(CryptotestAesKwpOutput, cryptotest_aes_kwp_output_t, AES_KWP_OUTPUT);

#undef MODULE_ID

// clang-format on

#ifdef __cplusplus
}
#endif
#endif  // OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_AES_KWP_COMMANDS_H_
