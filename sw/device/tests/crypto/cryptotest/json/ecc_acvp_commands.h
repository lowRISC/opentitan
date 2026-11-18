// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_ECC_ACVP_COMMANDS_H_
#define OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_ECC_ACVP_COMMANDS_H_
#include "sw/device/lib/ujson/ujson_derive.h"
#ifdef __cplusplus
extern "C" {
#endif

#define MODULE_ID MAKE_MODULE_ID('j', 'e', 'c')

// Largest field element / scalar handled (P-384). All multi-byte integers are
// little-endian; the host converts from the big-endian ACVP encoding. Ed25519
// points are sent in their RFC 8032 encoding (32 bytes, unchanged) in `x`.
#define ECC_ACVP_CMD_MAX_FIELD_BYTES 48
// Inputs may be longer than a field element (e.g. ACVP keyVer out-of-range
// coordinates such as x + p); the device rejects them, so allow some slack.
#define ECC_ACVP_CMD_MAX_INPUT_BYTES 64

// clang-format off

// KasSscAft (KAS-ECC-SSC AFT, ephemeralUnified):
//   host -> operation, curve, server ephemeral public key (POINT)
//   device -> KAS_AFT_RESP (IUT ephemeral public key generated on the device
//             and the shared secret z computed on the device)
//
// KasSscVal (KAS-ECC-SSC VAL, ephemeralUnified):
//   host -> operation, curve, server ephemeral public key (POINT),
//           IUT ephemeral private key (SCALAR), expected z (SCALAR)
//   device -> RESULT (z recomputed and compared on the device)
//
// EcdsaKeyVer (ECDSA keyVer, P-256/P-384):
//   host -> operation, curve, public key (POINT)
//   device -> RESULT
//
// EddsaKeyVer (EdDSA keyVer, Ed25519):
//   host -> operation, curve, encoded public key (POINT, in `x`)
//   device -> RESULT

#define ECC_ACVP_OPERATION(_, value) \
    value(_, KasSscAft) \
    value(_, KasSscVal) \
    value(_, EcdsaKeyVer) \
    value(_, EddsaKeyVer)
UJSON_SERDE_ENUM(CryptotestEccAcvpOperation, cryptotest_ecc_acvp_operation_t, ECC_ACVP_OPERATION);

#define ECC_ACVP_CURVE(_, value) \
    value(_, P256) \
    value(_, P384) \
    value(_, Ed25519)
UJSON_SERDE_ENUM(CryptotestEccAcvpCurve, cryptotest_ecc_acvp_curve_t, ECC_ACVP_CURVE);

#define ECC_ACVP_POINT(field, string) \
    field(x, uint8_t, ECC_ACVP_CMD_MAX_INPUT_BYTES) \
    field(x_len, size_t) \
    field(y, uint8_t, ECC_ACVP_CMD_MAX_INPUT_BYTES) \
    field(y_len, size_t)
UJSON_SERDE_STRUCT(CryptotestEccAcvpPoint, cryptotest_ecc_acvp_point_t, ECC_ACVP_POINT);

#define ECC_ACVP_SCALAR(field, string) \
    field(value, uint8_t, ECC_ACVP_CMD_MAX_INPUT_BYTES) \
    field(value_len, size_t)
UJSON_SERDE_STRUCT(CryptotestEccAcvpScalar, cryptotest_ecc_acvp_scalar_t, ECC_ACVP_SCALAR);

// `ok` is 0 if the cryptolib rejected the server public key.
// `cmvp_indicator` is the otcrypto CMVP service indicator read right after
// the shared-secret computation (0 = none, 1 = approved, 2 = not approved).
#define ECC_ACVP_KAS_AFT_RESP(field, string) \
    field(ok, uint8_t) \
    field(qx, uint8_t, ECC_ACVP_CMD_MAX_FIELD_BYTES) \
    field(qx_len, size_t) \
    field(qy, uint8_t, ECC_ACVP_CMD_MAX_FIELD_BYTES) \
    field(qy_len, size_t) \
    field(z, uint8_t, ECC_ACVP_CMD_MAX_FIELD_BYTES) \
    field(z_len, size_t) \
    field(cmvp_indicator, uint32_t)
UJSON_SERDE_STRUCT(CryptotestEccAcvpKasAftResp, cryptotest_ecc_acvp_kas_aft_resp_t, ECC_ACVP_KAS_AFT_RESP);

// `cmvp_indicator` is read right after the validating cryptolib call.
#define ECC_ACVP_RESULT(field, string) \
    field(test_passed, uint8_t) \
    field(cmvp_indicator, uint32_t)
UJSON_SERDE_STRUCT(CryptotestEccAcvpResult, cryptotest_ecc_acvp_result_t, ECC_ACVP_RESULT);

#undef MODULE_ID

// clang-format on

#ifdef __cplusplus
}
#endif
#endif  // OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_JSON_ECC_ACVP_COMMANDS_H_
