// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan rows 45 & 46 for DRBG & HMAC-DRBG.

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/drbg.h"
#include "sw/device/lib/crypto/include/hmac_drbg.h"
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

  uint8_t ent[48] = {0x42};
  uint8_t nonce[16] = {0x24};
  uint32_t out_w[8] = {0};
  uint8_t out_b[32] = {0};
  otcrypto_const_byte_buf_t e =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);
  otcrypto_const_byte_buf_t ent_b =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, ent, sizeof(ent));
  otcrypto_const_byte_buf_t nonce_b =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, nonce, sizeof(nonce));
  otcrypto_word32_buf_t rnd_w =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, out_w, 8);
  otcrypto_byte_buf_t rnd_b = OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, out_b, 32);

  CMVP_FAULT_TEST(otcrypto_drbg_instantiate, &e);
  CMVP_FAULT_TEST(otcrypto_drbg_reseed, &e);
  CMVP_FAULT_TEST(otcrypto_drbg_generate, &e, &rnd_w);
  CMVP_FAULT_TEST(otcrypto_drbg_uninstantiate);
  CMVP_FAULT_TEST(otcrypto_drbg_manual_instantiate, &ent_b, &e);
  CMVP_FAULT_TEST(otcrypto_drbg_manual_reseed, &ent_b, &e);
  CMVP_FAULT_TEST(otcrypto_drbg_manual_generate, &e, &rnd_w);

  otcrypto_hmac_drbg_context_t ctx = {0};
  CMVP_FAULT_TEST(otcrypto_hmac_drbg_init, &ctx, &ent_b, &nonce_b, &e, 100,
                  kOtcryptoHashModeSha256);
  CMVP_FAULT_TEST(otcrypto_hmac_drbg_reseed, &ctx, &ent_b, &e);
  CMVP_FAULT_TEST(otcrypto_hmac_drbg_set_auto_reseed, &ctx, kHardenedBoolTrue);
  CMVP_FAULT_TEST(otcrypto_hmac_drbg_generate, &ctx, &e, &rnd_b);
  CMVP_FAULT_TEST(otcrypto_hmac_drbg_deinit, &ctx);

  CMVP_CHECK_OUTPUT_ZERO(out_w, sizeof(out_w));
  CMVP_CHECK_OUTPUT_ZERO(out_b, sizeof(out_b));
  LOG_INFO("No data in output");
  LOG_INFO("Test: PASSED");
  return true;
}
