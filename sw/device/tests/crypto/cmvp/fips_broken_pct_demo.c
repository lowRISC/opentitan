// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan row 40:
//   For each PCT, induce an error and show that the module enters the error
//   state (ECDSA P-256, ECDH P-256, ECDSA P-384, ECDH P-384, Ed25519, RSA).

#include <stdint.h>
#include <string.h>

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/ecc_curve25519.h"
#include "sw/device/lib/crypto/include/ecc_p256.h"
#include "sw/device/lib/crypto/include/ecc_p384.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/rsa.h"
#include "sw/device/lib/crypto/include/sha2.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/tests/crypto/cmvp/cmvp_test_utils.h"

OTTF_DEFINE_TEST_CONFIG();

static otcrypto_state_t g_crypto_state = {0};

static void verify_pct_locked(const char *label, otcrypto_status_t status) {
  uint8_t lock_status = otcrypto_show_status(&g_crypto_state);
  LOG_INFO("%s returned status=0x%08x show_status=%s (0x%02x)", label,
           status.value, cmvp_lock_state_str(lock_status), lock_status);
  CHECK(!status_ok(status), "Expected %s to fail due to induced PCT failure.",
        label);
  CHECK(lock_status == kHardenedByteBoolTrue,
        "Expected HARD_LOCKED after %s PCT failure, got 0x%02x", label,
        lock_status);

  // Confirm subsequent services are rejected while locked.
  uint8_t msg[4] = {0};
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
}

bool test_main(void) {
  LOG_INFO("Starting CMVP Broken PCT Demo (row 40)");

  CHECK_STATUS_OK(otcrypto_init(kOtcryptoKeySecurityLevelLow, &g_crypto_state));
  CSR_CLEAR_BITS(CSR_REG_CPUCTRL, 0x4);

  (void)verify_pct_locked;

#if defined(FIPS_DEMO_FAIL_PCT_ECDSA_P256) || \
    defined(FIPS_DEMO_FAIL_PCT_ECDH_P256)
  // 2 * (32 + 8) = 80 bytes for masked P-256 private keyblob (20 words).
  uint32_t keyblob[20] = {0};
  otcrypto_blinded_key_t sk = {
      .config =
          {
              .version = otcrypto_lib_version(),
#if defined(FIPS_DEMO_FAIL_PCT_ECDSA_P256)
              .key_mode = kOtcryptoKeyModeEcdsaP256,
#else
              .key_mode = kOtcryptoKeyModeEcdhP256,
#endif
              .key_length = 32,
              .hw_backed = kHardenedBoolFalse,
              .security_level = kOtcryptoKeySecurityLevelLow,
          },
      .keyblob_length = sizeof(keyblob),
      .keyblob = keyblob,
  };
  sk.checksum = otcrypto_integrity_blinded_checksum(&sk);
  uint32_t pk_data[16] = {0};
  otcrypto_unblinded_key_t pk = {
      .key_mode = sk.config.key_mode,
      .key_length = sizeof(pk_data),
      .key = pk_data,
  };
#if defined(FIPS_DEMO_FAIL_PCT_ECDSA_P256)
  verify_pct_locked("otcrypto_ecdsa_p256_keygen",
                    otcrypto_ecdsa_p256_keygen(&sk, &pk));
#else
  verify_pct_locked("otcrypto_ecdh_p256_keygen",
                    otcrypto_ecdh_p256_keygen(&sk, &pk));
#endif

#elif defined(FIPS_DEMO_FAIL_PCT_ECDSA_P384) || \
    defined(FIPS_DEMO_FAIL_PCT_ECDH_P384)
  // 2 * (48 + 8) = 112 bytes for masked P-384 private keyblob (28 words).
  uint32_t keyblob[28] = {0};
  otcrypto_blinded_key_t sk = {
      .config =
          {
              .version = otcrypto_lib_version(),
#if defined(FIPS_DEMO_FAIL_PCT_ECDSA_P384)
              .key_mode = kOtcryptoKeyModeEcdsaP384,
#else
              .key_mode = kOtcryptoKeyModeEcdhP384,
#endif
              .key_length = 48,
              .hw_backed = kHardenedBoolFalse,
              .security_level = kOtcryptoKeySecurityLevelLow,
          },
      .keyblob_length = sizeof(keyblob),
      .keyblob = keyblob,
  };
  sk.checksum = otcrypto_integrity_blinded_checksum(&sk);
  uint32_t pk_data[24] = {0};
  otcrypto_unblinded_key_t pk = {
      .key_mode = sk.config.key_mode,
      .key_length = sizeof(pk_data),
      .key = pk_data,
  };
#if defined(FIPS_DEMO_FAIL_PCT_ECDSA_P384)
  verify_pct_locked("otcrypto_ecdsa_p384_keygen",
                    otcrypto_ecdsa_p384_keygen(&sk, &pk));
#else
  verify_pct_locked("otcrypto_ecdh_p384_keygen",
                    otcrypto_ecdh_p384_keygen(&sk, &pk));
#endif

#elif defined(FIPS_DEMO_FAIL_PCT_ED25519)
  // 2 * (32 + 8) = 80 bytes for masked Ed25519 private keyblob (20 words).
  uint32_t keyblob[20] = {0};
  otcrypto_blinded_key_t sk = {
      .config =
          {
              .version = otcrypto_lib_version(),
              .key_mode = kOtcryptoKeyModeEd25519,
              .key_length = 32,
              .hw_backed = kHardenedBoolFalse,
              .security_level = kOtcryptoKeySecurityLevelLow,
          },
      .keyblob_length = sizeof(keyblob),
      .keyblob = keyblob,
  };
  sk.checksum = otcrypto_integrity_blinded_checksum(&sk);
  uint32_t pk_data[8] = {0};
  otcrypto_unblinded_key_t pk = {
      .key_mode = kOtcryptoKeyModeEd25519,
      .key_length = sizeof(pk_data),
      .key = pk_data,
  };
  verify_pct_locked("otcrypto_ed25519_keygen",
                    otcrypto_ed25519_keygen(&sk, &pk));

#elif defined(FIPS_DEMO_FAIL_PCT_RSA)
  static uint32_t pk_data[kOtcryptoRsa2048PublicKeyBytes / sizeof(uint32_t)];
  static uint32_t
      keyblob[kOtcryptoRsa2048PrivateKeyblobBytes / sizeof(uint32_t)];
  memset(pk_data, 0, sizeof(pk_data));
  memset(keyblob, 0, sizeof(keyblob));
  otcrypto_unblinded_key_t pk = {
      .key_mode = kOtcryptoKeyModeRsaSignPkcs,
      .key_length = sizeof(pk_data),
      .key = pk_data,
  };
  otcrypto_blinded_key_t sk = {
      .config =
          {
              .version = otcrypto_lib_version(),
              .key_mode = kOtcryptoKeyModeRsaSignPkcs,
              .key_length = kOtcryptoRsa2048PrivateKeyBytes,
              .hw_backed = kHardenedBoolFalse,
              .security_level = kOtcryptoKeySecurityLevelLow,
          },
      .keyblob_length = sizeof(keyblob),
      .keyblob = keyblob,
  };
  sk.checksum = otcrypto_integrity_blinded_checksum(&sk);
  verify_pct_locked("otcrypto_rsa_keygen(2048)",
                    otcrypto_rsa_keygen(kOtcryptoRsaSize2048, &pk, &sk));

#else
  LOG_INFO("No --fips_fault_inject=pct_* specified; skipping fault trigger.");
#endif

  LOG_INFO("Test: PASSED");
  return true;
}
