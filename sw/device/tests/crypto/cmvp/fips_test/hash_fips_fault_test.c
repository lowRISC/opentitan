// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan rows 45 & 46 for Hash / XOF (SHA-1, SHA-2, SHA-3).

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/sha1.h"
#include "sw/device/lib/crypto/include/sha2.h"
#include "sw/device/lib/crypto/include/sha3.h"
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

  uint8_t msg[8] = {1};
  uint32_t out[16] = {0};
  otcrypto_const_byte_buf_t m =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, msg, sizeof(msg));
  otcrypto_const_byte_buf_t e =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);
  otcrypto_hash_digest_t d = {
      .mode = kOtcryptoHashModeSha1, .len = 5, .data = out};

  CMVP_FAULT_TEST(otcrypto_sha1, &m, &d);
  otcrypto_sha1_context_t s1 = {0};
  CMVP_FAULT_TEST(otcrypto_sha1_init, &s1);
  CMVP_FAULT_TEST(otcrypto_sha1_update, &s1, &m);
  CMVP_FAULT_TEST(otcrypto_sha1_final, &s1, &d);

  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashModeSha256, .len = 8, .data = out};
  CMVP_FAULT_TEST(otcrypto_sha2_256, &m, &d);
  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashModeSha384, .len = 12, .data = out};
  CMVP_FAULT_TEST(otcrypto_sha2_384, &m, &d);
  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashModeSha512, .len = 16, .data = out};
  CMVP_FAULT_TEST(otcrypto_sha2_512, &m, &d);

  otcrypto_sha2_context_t s2 = {0};
  CMVP_FAULT_TEST(otcrypto_sha2_init, kOtcryptoHashModeSha256, &s2);
  CMVP_FAULT_TEST(otcrypto_sha2_update, &s2, &m);
  CMVP_FAULT_TEST(otcrypto_sha2_final, &s2, &d);

  otcrypto_hash_context_t hc = {0};
  CMVP_FAULT_TEST(otcrypto_hash_init, &hc, kOtcryptoHashModeSha256);
  CMVP_FAULT_TEST(otcrypto_hash_update, &hc, &m);
  CMVP_FAULT_TEST(otcrypto_hash_final, &hc, &d);

  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashModeSha3_224, .len = 7, .data = out};
  CMVP_FAULT_TEST(otcrypto_sha3_224, &m, &d);
  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashModeSha3_256, .len = 8, .data = out};
  CMVP_FAULT_TEST(otcrypto_sha3_256, &m, &d);
  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashModeSha3_384, .len = 12, .data = out};
  CMVP_FAULT_TEST(otcrypto_sha3_384, &m, &d);
  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashModeSha3_512, .len = 16, .data = out};
  CMVP_FAULT_TEST(otcrypto_sha3_512, &m, &d);
  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashXofModeShake128, .len = 8, .data = out};
  CMVP_FAULT_TEST(otcrypto_shake128, &m, &d);
  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashXofModeShake256, .len = 8, .data = out};
  CMVP_FAULT_TEST(otcrypto_shake256, &m, &d);
  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashXofModeCshake128, .len = 8, .data = out};
  CMVP_FAULT_TEST(otcrypto_cshake128, &m, &e, &e, &d);
  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashXofModeCshake256, .len = 8, .data = out};
  CMVP_FAULT_TEST(otcrypto_cshake256, &m, &e, &e, &d);

  CMVP_CHECK_OUTPUT_ZERO(out, sizeof(out));
  LOG_INFO("No data in output");
  LOG_INFO("Test: PASSED");
  return true;
}
