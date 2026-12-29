// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan rows 45 & 46 for AES-GCM.

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/crypto/include/aes_gcm.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/tests/crypto/cmvp/cmvp_test_utils.h"

OTTF_DEFINE_TEST_CONFIG();

static otcrypto_state_t g_state = {0};

bool test_main(void) {
  CHECK_STATUS_OK(otcrypto_init(kOtcryptoKeySecurityLevelLow, &g_state));
  CSR_CLEAR_BITS(CSR_REG_CPUCTRL, 0x4);
  cmvp_force_hard_lock(&g_state);

  uint32_t kb[8] = {0};
  otcrypto_blinded_key_t key = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeAesGcm,
                 .key_length = 16,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(kb),
      .keyblob = kb,
  };
  key.checksum = otcrypto_integrity_blinded_checksum(&key);
  uint32_t iv_w[3] = {0};
  uint32_t tag_w[4] = {0};
  uint8_t in[16] = {1};
  uint8_t out[16] = {0};
  otcrypto_const_word32_buf_t iv =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, iv_w, 3);
  otcrypto_const_byte_buf_t in_b =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, in, sizeof(in));
  otcrypto_const_byte_buf_t aad =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);
  otcrypto_byte_buf_t out_b =
      OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, out, sizeof(out));
  otcrypto_word32_buf_t tag =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, tag_w, 4);
  otcrypto_const_word32_buf_t tag_in =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, tag_w, 4);
  hardened_bool_t ok = 0;

  CMVP_FAULT_TEST(otcrypto_aes_gcm_encrypt, &key, &in_b, &iv, &aad,
                  kOtcryptoAesGcmTagLen128, &out_b, &tag);
  CMVP_CHECK_OUTPUT_ZERO(out, sizeof(out));
  CMVP_CHECK_OUTPUT_ZERO(tag_w, sizeof(tag_w));

  CMVP_FAULT_TEST(otcrypto_aes_gcm_decrypt, &key, &in_b, &iv, &aad,
                  kOtcryptoAesGcmTagLen128, &tag_in, &out_b, &ok);
  CMVP_CHECK_OUTPUT_ZERO(out, sizeof(out));
  CHECK(ok != kHardenedBoolTrue);

  otcrypto_aes_gcm_context_t ctx = {0};
  size_t written = 0;
  CMVP_FAULT_TEST(otcrypto_aes_gcm_encrypt_init, &key, &iv, &ctx);
  CMVP_CHECK_OUTPUT_ZERO(&ctx, sizeof(ctx));
  CMVP_FAULT_TEST(otcrypto_aes_gcm_decrypt_init, &key, &iv, &ctx);
  CMVP_CHECK_OUTPUT_ZERO(&ctx, sizeof(ctx));
  CMVP_FAULT_TEST(otcrypto_aes_gcm_update_aad, &ctx, &in_b);
  CMVP_FAULT_TEST(otcrypto_aes_gcm_update_encrypted_data, &ctx, &in_b, &out_b,
                  &written);
  CMVP_CHECK_OUTPUT_ZERO(out, sizeof(out));
  CMVP_FAULT_TEST(otcrypto_aes_gcm_encrypt_final, &ctx,
                  kOtcryptoAesGcmTagLen128, &out_b, &written, &tag);
  CMVP_CHECK_OUTPUT_ZERO(tag_w, sizeof(tag_w));
  CMVP_FAULT_TEST(otcrypto_aes_gcm_decrypt_final, &ctx, &tag_in,
                  kOtcryptoAesGcmTagLen128, &out_b, &written, &ok);
  CHECK(ok != kHardenedBoolTrue);

  LOG_INFO("No data in output");
  LOG_INFO("Test: PASSED");
  return true;
}
