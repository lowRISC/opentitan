// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan row 44: module indicates it is in the error state.

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/entropy_src.h"
#include "sw/device/lib/crypto/include/self_integrity.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/tests/crypto/cmvp/cmvp_test_utils.h"

OTTF_DEFINE_TEST_CONFIG();

static otcrypto_state_t g_state = {0};

bool test_main(void) {
  CHECK_STATUS_OK(otcrypto_init(kOtcryptoKeySecurityLevelHigh, &g_state));
  CSR_CLEAR_BITS(CSR_REG_CPUCTRL, 0x4);

  uint8_t st = otcrypto_show_status(&g_state);
  LOG_INFO("Pre-fault show_status: %s (0x%02x)", cmvp_lock_state_str(st), st);
  CHECK(st == kHardenedByteBoolFalse);

  LOG_INFO("Step: forcing module into HARD_LOCKED error state");
  cmvp_force_hard_lock(&g_state);

  st = otcrypto_show_status(&g_state);
  LOG_INFO("Post-fault show_status: %s (0x%02x)", cmvp_lock_state_str(st), st);
  CHECK(st == kHardenedByteBoolTrue);

  CMVP_FAULT_TEST(otcrypto_integrity_check);
  CMVP_FAULT_TEST(otcrypto_entropy_init);
  CMVP_FAULT_TEST(otcrypto_set_security_config, kOtcryptoKeySecurityLevelLow);

  hardened_bool_t icache = kHardenedBoolFalse;
  CMVP_FAULT_TEST(otcrypto_disable_icache, &icache);
  CMVP_FAULT_TEST(otcrypto_restore_icache, icache);

  LOG_INFO("Test: PASSED");
  return true;
}
