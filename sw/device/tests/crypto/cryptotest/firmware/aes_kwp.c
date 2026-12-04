// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/tests/crypto/cryptotest/firmware/aes_kwp.h"

#include "sw/device/lib/base/math.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/crypto/drivers/aes.h"
#include "sw/device/lib/crypto/impl/aes_kwp/aes_kwp.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/ujson_ottf.h"
#include "sw/device/lib/ujson/ujson.h"
#include "sw/device/tests/crypto/cryptotest/json/aes_kwp_commands.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('k', 'w', 'p')

// NOTE: The public cryptolib key transport API (otcrypto_key_wrap /
// otcrypto_key_unwrap) only wraps otcrypto blinded keys: the KWP plaintext is
// always `config || checksum || keyblob_len || keyblob`, and unwrap only
// releases plaintext that parses as such a structure. ACVP AES-KWP requires
// wrapping/unwrapping arbitrary payload bytes, so this handler calls the
// internal SP 800-38F implementation (impl/aes_kwp) directly. Results obtained
// this way exercise the module's KWP algorithm implementation but not an
// exposed module service; see the ACVP harness README for details.

enum {
  kKwpMaxKeyWords = AES_KWP_CMD_MAX_KEY_BYTES / sizeof(uint32_t),
  kKwpMaxDataWords = AES_KWP_CMD_MAX_DATA_BYTES / sizeof(uint32_t),
  kKwpSemiblockBytes = 8,
};

// Arbitrary mask for testing (borrowed from aes_functest.c).
static const uint32_t kKeyMask[8] = {
    0x1b81540c, 0x220733c9, 0x8bf85383, 0x05ab50b4,
    0x8acdcb7e, 0x15e76440, 0x8459b2ce, 0xdc2110cc,
};

status_t handle_aes_kwp(ujson_t *uj) {
  cryptotest_aes_kwp_request_t req;
  TRY(ujson_deserialize_cryptotest_aes_kwp_request_t(uj, &req));

  if (req.key_len != 16 && req.key_len != 24 && req.key_len != 32) {
    LOG_ERROR("Unsupported KWP key length: %d", req.key_len);
    return INVALID_ARGUMENT();
  }
  if (req.input_len == 0 || req.input_len > AES_KWP_CMD_MAX_DATA_BYTES) {
    LOG_ERROR("Unsupported KWP input length: %d", req.input_len);
    return INVALID_ARGUMENT();
  }

  size_t key_words = req.key_len / sizeof(uint32_t);
  uint32_t key_buf[kKwpMaxKeyWords];
  memcpy(key_buf, req.key, req.key_len);
  uint32_t share0[kKwpMaxKeyWords];
  uint32_t share1[kKwpMaxKeyWords];
  for (size_t i = 0; i < key_words; i++) {
    share0[i] = key_buf[i] ^ kKeyMask[i];
    share1[i] = kKeyMask[i];
  }
  aes_key_t kek = {
      .mode = kAesCipherModeEcb,
      .sideload = kHardenedBoolFalse,
      .key_len = key_words,
      .key_shares = {share0, share1},
  };
  kek.checksum = aes_key_integrity_checksum(&kek);

  uint32_t input[kKwpMaxDataWords];
  memset(input, 0, sizeof(input));
  memcpy(input, req.input, req.input_len);
  uint32_t output[kKwpMaxDataWords];
  memset(output, 0, sizeof(output));

  cryptotest_aes_kwp_output_t out;
  memset(&out, 0, sizeof(out));

  if (req.encrypt) {
    size_t out_len =
        kKwpSemiblockBytes +
        kKwpSemiblockBytes * ceil_div(req.input_len, kKwpSemiblockBytes);
    if (out_len > AES_KWP_CMD_MAX_DATA_BYTES) {
      LOG_ERROR("KWP payload too long: %d", req.input_len);
      return INVALID_ARGUMENT();
    }
    TRY(aes_kwp_wrap(kek, input, req.input_len, output));
    out.output_len = out_len;
    out.success = true;
  } else {
    hardened_bool_t success = kHardenedBoolFalse;
    size_t pt_len = 0;
    TRY(aes_kwp_unwrap(kek, input, req.input_len, &success, output, &pt_len));
    if (success == kHardenedBoolTrue) {
      if (pt_len > AES_KWP_CMD_MAX_DATA_BYTES) {
        return INTERNAL();
      }
      out.output_len = pt_len;
      out.success = true;
    } else {
      out.output_len = 0;
      out.success = false;
    }
  }
  memcpy(out.output, output, out.output_len);
  RESP_OK(ujson_serialize_cryptotest_aes_kwp_output_t, uj, &out);
  return OK_STATUS();
}
