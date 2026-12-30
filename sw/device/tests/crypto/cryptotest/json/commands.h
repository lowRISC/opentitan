// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_COMMANDS_H_
#define OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_COMMANDS_H_
#include "sw/device/lib/ujson/ujson_derive.h"
#ifdef __cplusplus
extern "C" {
#endif

// clang-format off

#define COMMAND(_, value) \
    value(_, Aes) \
    value(_, AesGcm) \
    value(_, AesKwp) \
    value(_, Cmac) \
    value(_, Drbg) \
    value(_, Ecdsa) \
    value(_, Ecdh) \
    value(_, EccAcvp) \
    value(_, Ed25519) \
    value(_, Gmac) \
    value(_, Hash) \
    value(_, Hkdf) \
    value(_, Hmac) \
    value(_, HmacDrbg) \
    value(_, Kdf) \
    value(_, Kmac) \
    value(_, Mct) \
    value(_, Mldsa) \
    value(_, Mlkem) \
    value(_, Quit) \
    value(_, Rsa) \
    value(_, Sha) \
    value(_, SphincsPlus) \
    value(_, Stream) \
    value(_, X25519)
UJSON_SERDE_ENUM(CryptotestCommand, cryptotest_cmd_t, COMMAND);

// clang-format on

#ifdef __cplusplus
}
#endif
#endif  // OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_COMMANDS_H_
