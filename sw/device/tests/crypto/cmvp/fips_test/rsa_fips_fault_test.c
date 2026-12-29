// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan rows 45 & 46 for RSA.

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/rsa.h"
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

  static uint32_t pk_w[kOtcryptoRsa2048PublicKeyBytes / 4] = {0};
  static uint32_t kb[kOtcryptoRsa2048PrivateKeyblobBytes / 4] = {0};
  static uint32_t sig_w[64] = {0};
  static uint8_t pt[256] = {0};
  uint32_t d_w[8] = {0};
  uint8_t msg[8] = {1};

  otcrypto_unblinded_key_t pk = {
      .key_mode = kOtcryptoKeyModeRsaSignPkcs,
      .key_length = sizeof(pk_w),
      .key = pk_w,
  };
  otcrypto_blinded_key_t sk = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeRsaSignPkcs,
                 .key_length = kOtcryptoRsa2048PrivateKeyBytes,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(kb),
      .keyblob = kb,
  };
  otcrypto_const_word32_buf_t mod =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, pk_w, 64);
  otcrypto_hash_digest_t d = {
      .mode = kOtcryptoHashModeSha256, .len = 8, .data = d_w};
  otcrypto_word32_buf_t sig =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, sig_w, 64);
  otcrypto_const_word32_buf_t sig_in =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, sig_w, 64);
  otcrypto_const_byte_buf_t m =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, msg, sizeof(msg));
  otcrypto_const_byte_buf_t e =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);
  otcrypto_byte_buf_t pt_b = OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, pt, 256);
  otcrypto_hash_context_t hc = {0};
  hardened_bool_t ok = 0;
  size_t pt_len = 0;

  CMVP_FAULT_TEST(otcrypto_rsa_keygen, kOtcryptoRsaSize2048, &pk, &sk);
  CMVP_FAULT_TEST(otcrypto_rsa_public_key_construct, kOtcryptoRsaSize2048, &mod,
                  &pk);
  CMVP_FAULT_TEST(otcrypto_rsa_sign, &sk, d, kOtcryptoRsaPaddingPkcs, &sig);
  CMVP_FAULT_TEST(otcrypto_rsa_verify, &pk, d, kOtcryptoRsaPaddingPkcs, &sig_in,
                  &ok);
  CMVP_FAULT_TEST(otcrypto_rsa_hash_sign_verify_final, &sk, &pk, &hc,
                  kOtcryptoRsaPaddingPkcs, &sig);
  CMVP_FAULT_TEST(otcrypto_rsa_hash_verify_final, &pk, &hc,
                  kOtcryptoRsaPaddingPkcs, &sig_in, &ok);
  CMVP_FAULT_TEST(otcrypto_rsa_encrypt, &pk, kOtcryptoHashModeSha256, &m, &e,
                  &sig);
  CMVP_FAULT_TEST(otcrypto_rsa_decrypt, &sk, kOtcryptoHashModeSha256, &sig_in,
                  &e, &pt_b, &pt_len);
  CMVP_FAULT_TEST(otcrypto_rsa_keygen_async_start, kOtcryptoRsaSize2048);
  CMVP_FAULT_TEST(otcrypto_rsa_keygen_async_finalize, &pk, &sk);
  CMVP_FAULT_TEST(otcrypto_rsa_sign_async_start, &sk, d,
                  kOtcryptoRsaPaddingPkcs);
  CMVP_FAULT_TEST(otcrypto_rsa_sign_async_finalize, &sig);
  CMVP_FAULT_TEST(otcrypto_rsa_verify_async_start, &pk, &sig_in);
  CMVP_FAULT_TEST(otcrypto_rsa_verify_async_finalize, d,
                  kOtcryptoRsaPaddingPkcs, &ok);
  CMVP_FAULT_TEST(otcrypto_rsa_encrypt_async_start, &pk,
                  kOtcryptoHashModeSha256, &m, &e);
  CMVP_FAULT_TEST(otcrypto_rsa_encrypt_async_finalize, &sig);
  CMVP_FAULT_TEST(otcrypto_rsa_decrypt_async_start, &sk, &sig_in);
  CMVP_FAULT_TEST(otcrypto_rsa_decrypt_async_finalize, kOtcryptoHashModeSha256,
                  &e, &pt_b, &pt_len);

  CMVP_CHECK_OUTPUT_ZERO(pk_w, sizeof(pk_w));
  CMVP_CHECK_OUTPUT_ZERO(kb, sizeof(kb));
  CMVP_CHECK_OUTPUT_ZERO(sig_w, sizeof(sig_w));
  CMVP_CHECK_OUTPUT_ZERO(pt, sizeof(pt));
  CHECK(ok != kHardenedBoolTrue);
  LOG_INFO("No data in output");
  LOG_INFO("Test: PASSED");
  return true;
}
