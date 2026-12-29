// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan rows 45 & 46 for HMAC & KMAC.

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/hmac.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/kmac.h"
#include "sw/device/lib/crypto/include/sha1.h"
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

  uint32_t kb[16] = {0};
  otcrypto_blinded_key_t key = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeHmacSha256,
                 .key_length = 32,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(kb),
      .keyblob = kb,
  };
  key.checksum = otcrypto_integrity_blinded_checksum(&key);
  uint8_t msg[8] = {1};
  uint32_t tag_w[16] = {0};
  otcrypto_const_byte_buf_t m =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, msg, sizeof(msg));
  otcrypto_const_byte_buf_t e =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);
  otcrypto_word32_buf_t tag =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, tag_w, 8);

  CMVP_FAULT_TEST(otcrypto_hmac, &key, &m, &tag);
  otcrypto_hmac_context_t hc = {0};
  CMVP_FAULT_TEST(otcrypto_hmac_init, &hc, &key);
  CMVP_FAULT_TEST(otcrypto_hmac_update, &hc, &m);
  CMVP_FAULT_TEST(otcrypto_hmac_final, &hc, &tag);

  key.config.key_mode = kOtcryptoKeyModeHmacSha1;
  key.config.key_length = 20;
  key.keyblob_length = 40;
  key.checksum = otcrypto_integrity_blinded_checksum(&key);
  otcrypto_word32_buf_t tag1 =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, tag_w, 5);
  CMVP_FAULT_TEST(otcrypto_hmac_sha1, &key, &m, &tag1);
  otcrypto_hmac_sha1_context_t h1 = {0};
  CMVP_FAULT_TEST(otcrypto_hmac_sha1_init, &h1, &key);
  CMVP_FAULT_TEST(otcrypto_hmac_sha1_update, &h1, &m);
  CMVP_FAULT_TEST(otcrypto_hmac_sha1_final, &h1, &tag1);

  key.config.key_mode = kOtcryptoKeyModeKmac256;
  key.config.key_length = 32;
  key.keyblob_length = sizeof(kb);
  key.checksum = otcrypto_integrity_blinded_checksum(&key);
  CMVP_FAULT_TEST(otcrypto_kmac, &key, &m, &e, 32, &tag);

  CMVP_CHECK_OUTPUT_ZERO(tag_w, sizeof(tag_w));
  LOG_INFO("No data in output");
  LOG_INFO("Test: PASSED");
  return true;
}
