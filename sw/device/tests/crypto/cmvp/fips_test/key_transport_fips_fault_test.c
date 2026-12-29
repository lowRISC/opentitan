// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan rows 45 & 46 for key transport & symmetric keygen.

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/key_transport.h"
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

  uint32_t kb1[8] = {0};
  uint32_t kb2[8] = {0};
  uint32_t wrapped[8] = {0};
  otcrypto_blinded_key_t key = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeAesEcb,
                 .key_length = 16,
                 .hw_backed = kHardenedBoolFalse,
                 .exportable = kHardenedBoolTrue,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(kb1),
      .keyblob = kb1,
  };
  key.checksum = otcrypto_integrity_blinded_checksum(&key);
  otcrypto_blinded_key_t kek = key;
  kek.config.key_mode = kOtcryptoKeyModeAesKwp;
  kek.keyblob = kb2;
  kek.checksum = otcrypto_integrity_blinded_checksum(&kek);

  otcrypto_const_byte_buf_t e =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);
  otcrypto_word32_buf_t wrap_out =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, wrapped, 6);
  otcrypto_const_word32_buf_t wrap_in =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, wrapped, 6);
  hardened_bool_t ok = 0;

  CMVP_FAULT_TEST(otcrypto_symmetric_keygen, &e, &key);
  CMVP_FAULT_TEST(otcrypto_hw_backed_keygen, kHardenedBoolFalse, &key);
  CMVP_FAULT_TEST(otcrypto_key_wrap, &key, &kek, &wrap_out);
  CMVP_FAULT_TEST(otcrypto_key_unwrap, &wrap_in, &kek, &ok, &key);

  CMVP_CHECK_OUTPUT_ZERO(kb1, sizeof(kb1));
  CMVP_CHECK_OUTPUT_ZERO(wrapped, sizeof(wrapped));
  CHECK(ok != kHardenedBoolTrue);
  LOG_INFO("No data in output");
  LOG_INFO("Test: PASSED");
  return true;
}
