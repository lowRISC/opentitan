// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan rows 45 & 46 for ECC P-256 (ECDSA / ECDH).

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/ecc_p256.h"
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

  uint32_t kb[20] = {0};
  uint32_t pk_w[16] = {0};
  uint32_t sig_w[16] = {0};
  uint32_t ss_kb[16] = {0};
  uint32_t d_w[8] = {0};
  otcrypto_blinded_key_t sk = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeEcdsaP256,
                 .key_length = 32,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(kb),
      .keyblob = kb,
  };
  otcrypto_unblinded_key_t pk = {
      .key_mode = kOtcryptoKeyModeEcdsaP256,
      .key_length = sizeof(pk_w),
      .key = pk_w,
  };
  otcrypto_blinded_key_t ss = {.keyblob_length = sizeof(ss_kb),
                               .keyblob = ss_kb};
  otcrypto_hash_digest_t d = {
      .mode = kOtcryptoHashModeSha256, .len = 8, .data = d_w};
  otcrypto_word32_buf_t sig =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, sig_w, 16);
  otcrypto_const_word32_buf_t sig_in =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, sig_w, 16);
  otcrypto_hash_context_t hc = {0};
  hardened_bool_t ok = 0;

  CMVP_FAULT_TEST(otcrypto_ecdsa_p256_keygen, &sk, &pk);
  CMVP_FAULT_TEST(otcrypto_ecdsa_p256_dice_keygen, &sk, &pk, &sig_in);
  CMVP_FAULT_TEST(otcrypto_ecdsa_p256_sign, &sk, d, &sig);
  CMVP_FAULT_TEST(otcrypto_ecdsa_p256_sign_config_k, &sk, &sk, d, &sig);
  CMVP_FAULT_TEST(otcrypto_ecdsa_p256_sign_verify, &sk, &pk, d, &sig);
  CMVP_FAULT_TEST(otcrypto_ecdsa_p256_verify, &pk, d, &sig_in, &ok);
  CMVP_FAULT_TEST(otcrypto_ecdsa_p256_hash_sign_verify_final, &sk, &pk, &hc,
                  &sig);
  CMVP_FAULT_TEST(otcrypto_ecdsa_p256_hash_verify_final, &pk, &hc, &sig_in,
                  &ok);
  CMVP_FAULT_TEST(otcrypto_ecdh_p256_keygen, &sk, &pk);
  CMVP_FAULT_TEST(otcrypto_ecdh_p256, &sk, &pk, &ss);
  CMVP_FAULT_TEST(otcrypto_ecc_p256_point_on_curve, &pk, &ok);
  CMVP_FAULT_TEST(otcrypto_ecc_p256_base_point_mult, &sk, &pk);
  CMVP_FAULT_TEST(otcrypto_ecdsa_p256_keygen_async_start, &sk);
  CMVP_FAULT_TEST(otcrypto_ecdsa_p256_keygen_async_finalize, &sk, &pk);
  CMVP_FAULT_TEST(otcrypto_ecdsa_p256_sign_async_start, &sk, d);
  CMVP_FAULT_TEST(otcrypto_ecdsa_p256_sign_async_finalize, &sig);
  CMVP_FAULT_TEST(otcrypto_ecdsa_p256_verify_async_start, &pk, d, &sig_in);
  CMVP_FAULT_TEST(otcrypto_ecdsa_p256_verify_async_finalize, &sig_in, &ok);
  CMVP_FAULT_TEST(otcrypto_ecdh_p256_keygen_async_start, &sk);
  CMVP_FAULT_TEST(otcrypto_ecdh_p256_keygen_async_finalize, &sk, &pk);
  CMVP_FAULT_TEST(otcrypto_ecdh_p256_async_start, &sk, &pk);
  CMVP_FAULT_TEST(otcrypto_ecdh_p256_async_finalize, &ss);

  CMVP_CHECK_OUTPUT_ZERO(kb, sizeof(kb));
  CMVP_CHECK_OUTPUT_ZERO(pk_w, sizeof(pk_w));
  CMVP_CHECK_OUTPUT_ZERO(sig_w, sizeof(sig_w));
  CMVP_CHECK_OUTPUT_ZERO(ss_kb, sizeof(ss_kb));
  CHECK(ok != kHardenedBoolTrue);
  LOG_INFO("No data in output");
  LOG_INFO("Test: PASSED");
  return true;
}
