// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan rows:
//   6:  Show that the module indicates it is operational.
//   8:  Show that the SHA-2 KAT (SHA-512, covering SHA-384) runs before the
//       integrity test.
//   9:  Modify the module's software binary and show the integrity check fails.
//   10: Modify the integrity check value and show the integrity check fails.
//   11: Show that the module enters the error state on integrity check failure.

#include <string.h>

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/sha2.h"
#include "sw/device/lib/runtime/ibex.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/tests/crypto/cmvp/cmvp_test_utils.h"

#include CMVP_BLOB_HASH_HEADER

OTTF_DEFINE_TEST_CONFIG();

static otcrypto_state_t g_crypto_state = {0};

bool test_main(void) {
#if defined(CHECK_SELF_INTEGRITY_BINARY)
  LOG_INFO("Test: CMVP self-integrity check with corrupted binary (row 9/11)");
#elif defined(CHECK_SELF_INTEGRITY_HASH)
  LOG_INFO("Test: CMVP self-integrity check with corrupted hash (row 10/11)");
#else
  LOG_INFO("Test: CMVP self-integrity check valid (row 6/8)");
#endif

  cmvp_log_hex("Stored SHA-384 hash  ", kCmvpStoredHash,
               sizeof(kCmvpStoredHash));
  cmvp_log_hex("Expected SHA-384 hash", kCmvpExpectedHash,
               sizeof(kCmvpExpectedHash));

  const cmvp_crypto_state_layout_t *st = cmvp_state_cview(&g_crypto_state);
  LOG_INFO("Pre-init: kat_state=0x%08x self_check=0x%02x locked=0x%02x",
           st->kat_state, st->self_check_state, st->locked_state);

  uint32_t kat_before = st->kat_state;
  uint64_t start = ibex_mcycle_read();
  otcrypto_status_t status =
      otcrypto_init(kOtcryptoKeySecurityLevelHigh, &g_crypto_state);
  uint64_t end = ibex_mcycle_read();
  CSR_CLEAR_BITS(CSR_REG_CPUCTRL, 0x4);

  uint8_t lock_status = otcrypto_show_status(&g_crypto_state);
  LOG_INFO("otcrypto_init status=0x%08x (%u cycles)", status.value,
           (uint32_t)(end - start));
  LOG_INFO(
      "Post-init: kat_state=0x%08x self_check=0x%02x show_status=%s (0x%02x)",
      st->kat_state, st->self_check_state, cmvp_lock_state_str(lock_status),
      lock_status);
  cmvp_log_kat_diff(kat_before, st->kat_state, "otcrypto_init");

  // SHA-512 KAT (which covers the shared SHA-512/SHA-384 implementation used
  // for the blob integrity check) must have run before otcrypto_integrity_check
  // succeeded or failed.
  CHECK((st->kat_state & (1u << kCmvpKatHashSha512Bit)) != 0,
        "Expected SHA-512 KAT (prerequisite for SHA-384 integrity) to run.");

#if defined(CHECK_SELF_INTEGRITY_BINARY) || defined(CHECK_SELF_INTEGRITY_HASH)
  CHECK(
      memcmp(kCmvpStoredHash, kCmvpExpectedHash, sizeof(kCmvpStoredHash)) != 0,
      "Expected stored and expected SHA-384 hashes to differ.");
  CHECK(!status_ok(status),
        "Expected otcrypto_init to fail integrity check, got 0x%08x",
        status.value);
  CHECK(st->self_check_state == kHardenedByteBoolFalse,
        "Expected self_check_state to remain false after failure.");
  CHECK(lock_status == kHardenedByteBoolTrue,
        "Expected module to enter HARD_LOCKED error state, got 0x%02x",
        lock_status);

  // Confirm service requests are rejected in the error state.
  uint8_t msg[4] = {1, 2, 3, 4};
  uint32_t digest_data[8] = {0};
  otcrypto_const_byte_buf_t msg_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, msg, sizeof(msg));
  otcrypto_hash_digest_t digest = {
      .mode = kOtcryptoHashModeSha256,
      .len = ARRAYSIZE(digest_data),
      .data = digest_data,
  };
  CMVP_FAULT_TEST(otcrypto_sha2_256, &msg_buf, &digest);
  CMVP_CHECK_OUTPUT_ZERO(digest_data, sizeof(digest_data));
#else
  CHECK(
      memcmp(kCmvpStoredHash, kCmvpExpectedHash, sizeof(kCmvpStoredHash)) == 0,
      "Expected stored and expected SHA-384 hashes to match.");
  CHECK_STATUS_OK(status);
  CHECK((st->kat_state & (1u << kCmvpKatRngBit)) != 0,
        "Expected RNG KAT to run during otcrypto_init.");
  CHECK(st->self_check_state == kHardenedByteBoolTrue,
        "Expected self_check_state to be true after otcrypto_init.");
  CHECK(lock_status == kHardenedByteBoolFalse,
        "Expected module to be UNLOCKED/operational, got 0x%02x", lock_status);
#endif

  LOG_INFO("Test: PASSED");
  return true;
}
