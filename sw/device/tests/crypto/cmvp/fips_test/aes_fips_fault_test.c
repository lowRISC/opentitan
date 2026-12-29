// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan rows 45 & 46 for AES.

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/crypto/include/aes.h"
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
                 .key_mode = kOtcryptoKeyModeAesEcb,
                 .key_length = 16,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(kb),
      .keyblob = kb,
  };
  key.checksum = otcrypto_integrity_blinded_checksum(&key);
  uint32_t iv_w[4] = {0};
  uint8_t in[16] = {1};
  uint8_t out[16] = {0};
  otcrypto_word32_buf_t iv = OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, iv_w, 4);
  otcrypto_const_byte_buf_t in_b =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, in, sizeof(in));
  otcrypto_byte_buf_t out_b =
      OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, out, sizeof(out));

  CMVP_FAULT_TEST(otcrypto_aes, &key, &iv, kOtcryptoAesModeEcb,
                  kOtcryptoAesOperationEncrypt, &in_b, kOtcryptoAesPaddingNull,
                  &out_b);
  CMVP_CHECK_OUTPUT_ZERO(out, sizeof(out));

  CMVP_FAULT_TEST(otcrypto_aes, &key, &iv, kOtcryptoAesModeEcb,
                  kOtcryptoAesOperationDecrypt, &in_b, kOtcryptoAesPaddingNull,
                  &out_b);
  CMVP_CHECK_OUTPUT_ZERO(out, sizeof(out));

  LOG_INFO("No data in output");
  LOG_INFO("Test: PASSED");
  return true;
}
