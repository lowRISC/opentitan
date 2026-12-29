// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan rows 45 & 46 for AES-CMAC.

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/crypto/include/cmac.h"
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
                 .key_mode = kOtcryptoKeyModeAesCmac,
                 .key_length = 16,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(kb),
      .keyblob = kb,
  };
  key.checksum = otcrypto_integrity_blinded_checksum(&key);
  uint8_t msg[16] = {1};
  uint32_t tag_w[4] = {0};
  otcrypto_const_byte_buf_t msg_b =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, msg, sizeof(msg));
  otcrypto_word32_buf_t tag =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, tag_w, 4);
  otcrypto_cmac_context_t ctx = {0};

  CMVP_FAULT_TEST(otcrypto_cmac, &key, &msg_b, &tag);
  CMVP_CHECK_OUTPUT_ZERO(tag_w, sizeof(tag_w));
  CMVP_FAULT_TEST(otcrypto_cmac_init, &ctx, &key);
  CMVP_CHECK_OUTPUT_ZERO(&ctx, sizeof(ctx));
  CMVP_FAULT_TEST(otcrypto_cmac_update, &ctx, &msg_b);
  CMVP_FAULT_TEST(otcrypto_cmac_final, &ctx, &tag);
  CMVP_CHECK_OUTPUT_ZERO(tag_w, sizeof(tag_w));

  LOG_INFO("No data in output");
  LOG_INFO("Test: PASSED");
  return true;
}
