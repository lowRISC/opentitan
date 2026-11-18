// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_MCT_COMMANDS_H_
#define OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_MCT_COMMANDS_H_
#include "sw/device/lib/ujson/ujson_derive.h"
#ifdef __cplusplus
extern "C" {
#endif

#define MODULE_ID MAKE_MODULE_ID('j', 'm', 'c')

// ACVP Monte Carlo Tests (MCT).
//
// Each command runs ONE outer MCT iteration (the 1000-iteration inner loop and
// all chaining / key-shuffle updates) on the device, so the host only has to
// copy the `next_*` fields of the output back into the input of the next outer
// iteration and record the per-iteration results in the ACVP `resultsArray`.

#define MCT_CMD_MAX_DIGEST_BYTES 64  // 512 / 8
#define MCT_CMD_MAX_KEY_BYTES 32     // 256 / 8
#define MCT_CMD_AES_BLOCK_BYTES 16

// clang-format off

#define MCT_SUBCOMMAND(_, value) \
    value(_, Sha) \
    value(_, Aes)
UJSON_SERDE_ENUM(CryptotestMctSubcommand, cryptotest_mct_subcommand_t, MCT_SUBCOMMAND);

#define MCT_SHA_MODE(_, value) \
    value(_, Sha256) \
    value(_, Sha384) \
    value(_, Sha512) \
    value(_, Sha3_224) \
    value(_, Sha3_256) \
    value(_, Sha3_384) \
    value(_, Sha3_512)
UJSON_SERDE_ENUM(CryptotestMctShaMode, cryptotest_mct_sha_mode_t, MCT_SHA_MODE);

// SHA MCT (mctVersion "standard") outer iteration.
// SHA-2:  A = B = C = seed; 1000 x { MD = H(A||B||C); A = B; B = C; C = MD }.
// SHA-3:  MD = seed;        1000 x { MD = H(MD) }.
// `seed_len` must equal the digest length of `mode`.
#define MCT_SHA_INPUT(field, string) \
    field(seed, uint8_t, MCT_CMD_MAX_DIGEST_BYTES) \
    field(seed_len, uint32_t)
UJSON_SERDE_STRUCT(CryptotestMctShaInput, cryptotest_mct_sha_input_t, MCT_SHA_INPUT);

// Digest after the inner loop (the outer iteration's result and next seed).
#define MCT_SHA_OUTPUT(field, string) \
    field(md, uint8_t, MCT_CMD_MAX_DIGEST_BYTES) \
    field(md_len, uint32_t)
UJSON_SERDE_STRUCT(CryptotestMctShaOutput, cryptotest_mct_sha_output_t, MCT_SHA_OUTPUT);

#define MCT_AES_MODE(_, value) \
    value(_, Ecb) \
    value(_, Cbc) \
    value(_, Cfb128) \
    value(_, Ofb)
UJSON_SERDE_ENUM(CryptotestMctAesMode, cryptotest_mct_aes_mode_t, MCT_AES_MODE);

#define MCT_AES_OPERATION(_, value) \
    value(_, Encrypt) \
    value(_, Decrypt)
UJSON_SERDE_ENUM(CryptotestMctAesOperation, cryptotest_mct_aes_operation_t, MCT_AES_OPERATION);

// AES MCT outer iteration i: Key[i], IV[i] (ignored for ECB) and the first
// inner-loop input (PT[0] for encrypt, CT[0] for decrypt).
#define MCT_AES_INPUT(field, string) \
    field(key, uint8_t, MCT_CMD_MAX_KEY_BYTES) \
    field(key_len, uint32_t) \
    field(iv, uint8_t, MCT_CMD_AES_BLOCK_BYTES) \
    field(input, uint8_t, MCT_CMD_AES_BLOCK_BYTES)
UJSON_SERDE_STRUCT(CryptotestMctAesInput, cryptotest_mct_aes_input_t, MCT_AES_INPUT);

// `output` is the last inner-loop result (CT[999] / PT[999]); `next_*` are
// Key[i+1], IV[i+1] and the first input of outer iteration i+1.
#define MCT_AES_OUTPUT(field, string) \
    field(output, uint8_t, MCT_CMD_AES_BLOCK_BYTES) \
    field(next_key, uint8_t, MCT_CMD_MAX_KEY_BYTES) \
    field(next_key_len, uint32_t) \
    field(next_iv, uint8_t, MCT_CMD_AES_BLOCK_BYTES) \
    field(next_input, uint8_t, MCT_CMD_AES_BLOCK_BYTES)
UJSON_SERDE_STRUCT(CryptotestMctAesOutput, cryptotest_mct_aes_output_t, MCT_AES_OUTPUT);

#undef MODULE_ID

// clang-format on

#ifdef __cplusplus
}
#endif
#endif  // OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_MCT_COMMANDS_H_
