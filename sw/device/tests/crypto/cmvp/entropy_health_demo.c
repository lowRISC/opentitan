// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan row 41:
//   For each entropy source health test, trigger a permanent failure, then
//   request data from CSRNG and show that the module enters the error state.

#include <stdbool.h>
#include <stdint.h>
#include <string.h>

#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/drbg.h"
#include "sw/device/lib/crypto/include/entropy_src.h"
#include "sw/device/lib/runtime/hart.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_alerts.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/tests/crypto/cmvp/cmvp_test_utils.h"

#include "entropy_src_regs.h"  // Generated
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

OTTF_DEFINE_TEST_CONFIG();

static otcrypto_state_t g_crypto_state = {0};

static uint32_t read_es(uint32_t offset) {
  return abs_mmio_read32(TOP_EARLGREY_ENTROPY_SRC_BASE_ADDR + offset);
}

static void dump_entropy_src_regs(const char *label) {
  LOG_INFO("[%s] ENTROPY_SRC: EN=0x%x CONF=0x%x REGWEN=0x%x MAIN_SM=0x%x",
           label, read_es(ENTROPY_SRC_MODULE_ENABLE_REG_OFFSET),
           read_es(ENTROPY_SRC_CONF_REG_OFFSET),
           read_es(ENTROPY_SRC_REGWEN_REG_OFFSET),
           read_es(ENTROPY_SRC_MAIN_SM_STATE_REG_OFFSET));
  // Avoid uppercase "FAIL"/"FAULT" substrings that trigger opentitantool's
  // default console --exit-failure regex.
  LOG_INFO("[%s] ALERTS: RECOV=0x%x SUMMARY_CNT=0x%x ALERT_CNT=0x%x", label,
           read_es(ENTROPY_SRC_RECOV_ALERT_STS_REG_OFFSET),
           read_es(ENTROPY_SRC_ALERT_SUMMARY_FAIL_COUNTS_REG_OFFSET),
           read_es(ENTROPY_SRC_ALERT_FAIL_COUNTS_REG_OFFSET));
  LOG_INFO(
      "[%s] REPCNT_CNT=0x%x REPCNTS_CNT=0x%x ADAPTP_WM=0x%x "
      "BUCKET_WM=0x%x MARKOV_WM=0x%x",
      label, read_es(ENTROPY_SRC_REPCNT_TOTAL_FAILS_REG_OFFSET),
      read_es(ENTROPY_SRC_REPCNTS_TOTAL_FAILS_REG_OFFSET),
      read_es(ENTROPY_SRC_ADAPTP_HI_WATERMARKS_REG_OFFSET),
      read_es(ENTROPY_SRC_BUCKET_HI_WATERMARKS_REG_OFFSET),
      read_es(ENTROPY_SRC_MARKOV_HI_WATERMARKS_REG_OFFSET));
}

bool test_main(void) {
#if defined(FIPS_DEMO_FAIL_ENTROPY_REPCNT)
  LOG_INFO("Entropy Health Test Failure Demo: REPCNT");
#elif defined(FIPS_DEMO_FAIL_ENTROPY_REPCNTS)
  LOG_INFO("Entropy Health Test Failure Demo: REPCNTS");
#elif defined(FIPS_DEMO_FAIL_ENTROPY_ADAPTP_HI)
  LOG_INFO("Entropy Health Test Failure Demo: ADAPTP_HI");
#elif defined(FIPS_DEMO_FAIL_ENTROPY_ADAPTP_LO)
  LOG_INFO("Entropy Health Test Failure Demo: ADAPTP_LO");
#elif defined(FIPS_DEMO_FAIL_ENTROPY_BUCKET)
  LOG_INFO("Entropy Health Test Failure Demo: BUCKET");
#elif defined(FIPS_DEMO_FAIL_ENTROPY_MARKOV_HI)
  LOG_INFO("Entropy Health Test Failure Demo: MARKOV_HI");
#elif defined(FIPS_DEMO_FAIL_ENTROPY_MARKOV_LO)
  LOG_INFO("Entropy Health Test Failure Demo: MARKOV_LO");
#else
  LOG_INFO("Skipping: build with --fips_fault_inject=entropy_<test>.");
  return true;
#endif

  CHECK_STATUS_OK(ottf_alerts_ignore_alert(kTopEarlgreyAlertIdCsrngRecovAlert));
  CHECK_STATUS_OK(
      ottf_alerts_ignore_alert(kTopEarlgreyAlertIdEntropySrcRecovAlert));
  CHECK_STATUS_OK(ottf_alerts_ignore_alert(kTopEarlgreyAlertIdEdn0RecovAlert));
  CHECK_STATUS_OK(ottf_alerts_ignore_alert(kTopEarlgreyAlertIdEdn1RecovAlert));

  otcrypto_status_t status =
      otcrypto_init(kOtcryptoKeySecurityLevelHigh, &g_crypto_state);
  CSR_CLEAR_BITS(CSR_REG_CPUCTRL, 0x4);
  dump_entropy_src_regs("Post-Init");

  uint8_t lock_status = otcrypto_show_status(&g_crypto_state);
  LOG_INFO("otcrypto_init status=0x%08x show_status=%s (0x%02x)", status.value,
           cmvp_lock_state_str(lock_status), lock_status);

  otcrypto_const_byte_buf_t empty =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);
  uint32_t rnd[4] = {0};
  otcrypto_word32_buf_t rnd_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, rnd, ARRAYSIZE(rnd));

  // If otcrypto_init succeeded before alert_threshold consecutive window
  // failures accumulated, continue requesting entropy from CSRNG and checking
  // entropy health until the permanent failure locks the module.
  if (status_ok(status)) {
    (void)otcrypto_drbg_instantiate(&empty);
    for (size_t i = 0; i < 64; ++i) {
      busy_spin_micros(5000);
      status = otcrypto_drbg_reseed(&empty);
      if (status_ok(status)) {
        status = otcrypto_drbg_generate(&empty, &rnd_buf);
      }
      if (status_ok(status)) {
        status = otcrypto_entropy_check();
      }
      lock_status = otcrypto_show_status(&g_crypto_state);
      if (!status_ok(status) && lock_status != kHardenedByteBoolFalse) {
        LOG_INFO("Entropy failure locked module on iteration %u",
                 (unsigned int)i);
        break;
      }
    }
  } else if (lock_status == kHardenedByteBoolFalse) {
    status = otcrypto_entropy_check();
    lock_status = otcrypto_show_status(&g_crypto_state);
  }

  dump_entropy_src_regs("Post-Trigger");
  LOG_INFO("Final show_status=%s (0x%02x)", cmvp_lock_state_str(lock_status),
           lock_status);

  CHECK(lock_status != kHardenedByteBoolFalse,
        "Expected entropy health failure to lock the module.");

  // Confirm subsequent entropy/CSRNG requests are rejected while locked.
  CMVP_FAULT_TEST(otcrypto_entropy_check);
  memset(rnd, 0, sizeof(rnd));
  CMVP_FAULT_TEST(otcrypto_drbg_generate, &empty, &rnd_buf);
  CMVP_CHECK_OUTPUT_ZERO(rnd, sizeof(rnd));

  LOG_INFO("Test: PASSED");
  return true;
}
