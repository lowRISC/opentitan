// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan rows 45 & 46 for KDFs (KDF-CTR-HMAC, KMAC-KDF,
// CMAC-KDF, HKDF).

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/crypto/include/cmac_kdf.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/hkdf.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/kdf_ctr.h"
#include "sw/device/lib/crypto/include/kmac_kdf.h"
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

  uint32_t kb_in[16] = {0};
  uint32_t kb_out[16] = {0};
  otcrypto_blinded_key_t kdk = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeHmacSha256,
                 .key_length = 32,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(kb_in),
      .keyblob = kb_in,
  };
  kdk.checksum = otcrypto_integrity_blinded_checksum(&kdk);
  otcrypto_blinded_key_t okm = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeAesEcb,
                 .key_length = 16,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = 32,
      .keyblob = kb_out,
  };
  otcrypto_const_byte_buf_t e =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);

  CMVP_FAULT_TEST(otcrypto_kdf_ctr_hmac, &kdk, &e, &e, &okm);
  CMVP_FAULT_TEST(otcrypto_hkdf, &kdk, &e, &e, &okm);
  CMVP_FAULT_TEST(otcrypto_hkdf_extract, &kdk, &e, &okm);
  CMVP_FAULT_TEST(otcrypto_hkdf_expand, &kdk, &e, &okm);

  kdk.config.key_mode = kOtcryptoKeyModeKdfKmac256;
  kdk.checksum = otcrypto_integrity_blinded_checksum(&kdk);
  CMVP_FAULT_TEST(otcrypto_kmac_kdf, &kdk, &e, &e, &okm);

  kdk.config.key_mode = kOtcryptoKeyModeAesCmac;
  kdk.config.key_length = 16;
  kdk.keyblob_length = 32;
  kdk.checksum = otcrypto_integrity_blinded_checksum(&kdk);
  CMVP_FAULT_TEST(otcrypto_cmac_kdf, &kdk, &e, &e, &okm);

  CMVP_CHECK_OUTPUT_ZERO(kb_out, sizeof(kb_out));
  LOG_INFO("No data in output");
  LOG_INFO("Test: PASSED");
  return true;
}
