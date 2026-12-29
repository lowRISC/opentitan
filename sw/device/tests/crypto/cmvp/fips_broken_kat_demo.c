// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan row 39:
//   For each KAT, induce an error and show that the module enters the error
//   state (27 KATs in kats.h + ENTROPY_SRC SHA-3 conditioning KAT).

#include <stdint.h>
#include <string.h>

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/crypto/include/aes.h"
#include "sw/device/lib/crypto/include/aes_gcm.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/ecc_curve25519.h"
#include "sw/device/lib/crypto/include/ecc_p256.h"
#include "sw/device/lib/crypto/include/ecc_p384.h"
#include "sw/device/lib/crypto/include/hmac.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/kdf_ctr.h"
#include "sw/device/lib/crypto/include/kmac.h"
#include "sw/device/lib/crypto/include/kmac_kdf.h"
#include "sw/device/lib/crypto/include/rsa.h"
#include "sw/device/lib/crypto/include/sha2.h"
#include "sw/device/lib/crypto/include/sha3.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/tests/crypto/cmvp/cmvp_test_utils.h"

OTTF_DEFINE_TEST_CONFIG();

static otcrypto_state_t g_crypto_state = {0};

static void verify_locked(const char *label, otcrypto_status_t status) {
  uint8_t lock_status = otcrypto_show_status(&g_crypto_state);
  LOG_INFO("%s returned status=0x%08x show_status=%s (0x%02x)", label,
           status.value, cmvp_lock_state_str(lock_status), lock_status);
  CHECK(!status_ok(status), "Expected %s to fail due to induced KAT failure.",
        label);
  CHECK(lock_status == kHardenedByteBoolTrue,
        "Expected HARD_LOCKED after %s KAT failure, got 0x%02x", label,
        lock_status);

  // Confirm subsequent services are blocked while locked.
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
  LOG_INFO("Starting CMVP Broken KAT Demo (row 39)");
  (void)verify_locked;

  otcrypto_status_t status =
      otcrypto_init(kOtcryptoKeySecurityLevelHigh, &g_crypto_state);
  CSR_CLEAR_BITS(CSR_REG_CPUCTRL, 0x4);

#if defined(FIPS_DEMO_FAIL_KAT_ENTROPY_SHA3)
  verify_locked("otcrypto_init (KAT_ENTROPY_SHA3)", status);
  LOG_INFO("Test: PASSED");
  return true;
#elif defined(FIPS_DEMO_FAIL_KAT_RNG)
  verify_locked("otcrypto_init (KAT_RNG)", status);
  LOG_INFO("Test: PASSED");
  return true;
#elif defined(FIPS_DEMO_FAIL_KAT_HASH_SHA512)
  verify_locked("otcrypto_init (KAT_HASH_SHA512)", status);
  LOG_INFO("Test: PASSED");
  return true;
#else
  CHECK_STATUS_OK(status);
#endif

  // Shared dummy buffers for triggering the target lazy KAT.
  static uint32_t words[256] = {0};
  static uint8_t bytes[64] = {0};
  (void)words;
  (void)bytes;

#if defined(FIPS_DEMO_FAIL_KAT_HASH_SHA256)
  otcrypto_const_byte_buf_t msg =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, bytes, 16);
  otcrypto_hash_digest_t digest = {
      .mode = kOtcryptoHashModeSha256, .len = 8, .data = words};
  verify_locked("otcrypto_sha2_256", otcrypto_sha2_256(&msg, &digest));

#elif defined(FIPS_DEMO_FAIL_KAT_HMAC_SHA256) || \
    defined(FIPS_DEMO_FAIL_KAT_HMAC_SHA512)
  otcrypto_blinded_key_t key = {
      .config =
          {
              .version = otcrypto_lib_version(),
#if defined(FIPS_DEMO_FAIL_KAT_HMAC_SHA256)
              .key_mode = kOtcryptoKeyModeHmacSha256,
#else
              .key_mode = kOtcryptoKeyModeHmacSha512,
#endif
              .key_length = 32,
              .hw_backed = kHardenedBoolFalse,
              .security_level = kOtcryptoKeySecurityLevelLow,
          },
      .keyblob_length = 64,
      .keyblob = words,
  };
  key.checksum = otcrypto_integrity_blinded_checksum(&key);
  otcrypto_hmac_context_t ctx;
  verify_locked("otcrypto_hmac_init", otcrypto_hmac_init(&ctx, &key));

#elif defined(FIPS_DEMO_FAIL_KAT_AES_ECB_256_DECRYPT) || \
    defined(FIPS_DEMO_FAIL_KAT_AES_GCM_256_ENCRYPT) ||   \
    defined(FIPS_DEMO_FAIL_KAT_AES_GCM_256_DECRYPT)
  otcrypto_blinded_key_t key = {
      .config =
          {
              .version = otcrypto_lib_version(),
              .key_mode = kOtcryptoKeyModeAesEcb,
              .key_length = 16,
              .hw_backed = kHardenedBoolFalse,
              .security_level = kOtcryptoKeySecurityLevelLow,
          },
      .keyblob_length = 32,
      .keyblob = words,
  };
  key.checksum = otcrypto_integrity_blinded_checksum(&key);
  otcrypto_word32_buf_t iv = OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, words, 4);
  otcrypto_const_byte_buf_t in =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, bytes, 16);
  otcrypto_byte_buf_t out =
      OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, bytes + 16, 16);
  verify_locked("otcrypto_aes", otcrypto_aes(&key, &iv, kOtcryptoAesModeEcb,
                                             kOtcryptoAesOperationEncrypt, &in,
                                             kOtcryptoAesPaddingNull, &out));

#elif defined(FIPS_DEMO_FAIL_KAT_SHAKE_256)
  otcrypto_const_byte_buf_t msg =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, bytes, 16);
  otcrypto_hash_digest_t digest = {
      .mode = kOtcryptoHashXofModeShake256, .len = 8, .data = words};
  verify_locked("otcrypto_shake256", otcrypto_shake256(&msg, &digest));

#elif defined(FIPS_DEMO_FAIL_KAT_KMAC_256)
  otcrypto_blinded_key_t key = {
      .config =
          {
              .version = otcrypto_lib_version(),
              .key_mode = kOtcryptoKeyModeKmac256,
              .key_length = 32,
              .hw_backed = kHardenedBoolFalse,
              .security_level = kOtcryptoKeySecurityLevelLow,
          },
      .keyblob_length = 64,
      .keyblob = words,
  };
  key.checksum = otcrypto_integrity_blinded_checksum(&key);
  otcrypto_const_byte_buf_t msg =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, bytes, 16);
  otcrypto_const_byte_buf_t custom =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);
  otcrypto_word32_buf_t tag =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, words + 32, 8);
  verify_locked("otcrypto_kmac", otcrypto_kmac(&key, &msg, &custom, 32, &tag));

#elif defined(FIPS_DEMO_FAIL_KAT_KDF_CTR_HMAC)
  otcrypto_blinded_key_t kdk = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeHmacSha256,
                 .key_length = 32,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = 64,
      .keyblob = words,
  };
  kdk.checksum = otcrypto_integrity_blinded_checksum(&kdk);
  otcrypto_blinded_key_t okm = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeAesEcb,
                 .key_length = 16,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = 32,
      .keyblob = words + 32,
  };
  otcrypto_const_byte_buf_t empty =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);
  verify_locked("otcrypto_kdf_ctr_hmac",
                otcrypto_kdf_ctr_hmac(&kdk, &empty, &empty, &okm));

#elif defined(FIPS_DEMO_FAIL_KAT_KMAC_KDF)
  otcrypto_blinded_key_t kdk = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeKdfKmac256,
                 .key_length = 32,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = 64,
      .keyblob = words,
  };
  kdk.checksum = otcrypto_integrity_blinded_checksum(&kdk);
  otcrypto_blinded_key_t okm = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeAesEcb,
                 .key_length = 16,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = 32,
      .keyblob = words + 32,
  };
  otcrypto_const_byte_buf_t empty =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);
  verify_locked("otcrypto_kmac_kdf",
                otcrypto_kmac_kdf(&kdk, &empty, &empty, &okm));

#elif defined(FIPS_DEMO_FAIL_KAT_P256_POINT_ON_CURVE)
  otcrypto_unblinded_key_t pt = {
      .key_mode = kOtcryptoKeyModeEcdsaP256, .key_length = 64, .key = words};
  hardened_bool_t ok = kHardenedBoolFalse;
  verify_locked("otcrypto_ecc_p256_point_on_curve",
                otcrypto_ecc_p256_point_on_curve(&pt, &ok));

#elif defined(FIPS_DEMO_FAIL_KAT_P256_BASE_POINT_MUL)
  otcrypto_blinded_key_t sk = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeEcdsaP256,
                 .key_length = 32,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = 80,
      .keyblob = words,
  };
  otcrypto_unblinded_key_t pk = {.key_mode = kOtcryptoKeyModeEcdsaP256,
                                 .key_length = 64,
                                 .key = words + 32};
  verify_locked("otcrypto_ecc_p256_base_point_mult",
                otcrypto_ecc_p256_base_point_mult(&sk, &pk));

#elif defined(FIPS_DEMO_FAIL_KAT_P256_SIGN)
  otcrypto_blinded_key_t sk = {.keyblob_length = 80, .keyblob = words};
  otcrypto_hash_digest_t d = {
      .mode = kOtcryptoHashModeSha256, .len = 8, .data = words};
  otcrypto_word32_buf_t sig =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, words + 32, 16);
  verify_locked("otcrypto_ecdsa_p256_sign",
                otcrypto_ecdsa_p256_sign(&sk, d, &sig));

#elif defined(FIPS_DEMO_FAIL_KAT_P256_VERIFY)
  otcrypto_unblinded_key_t pk = {
      .key_mode = kOtcryptoKeyModeEcdsaP256, .key_length = 64, .key = words};
  otcrypto_hash_digest_t d = {
      .mode = kOtcryptoHashModeSha256, .len = 8, .data = words};
  otcrypto_const_word32_buf_t sig =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, words + 32, 16);
  hardened_bool_t ok = kHardenedBoolFalse;
  verify_locked("otcrypto_ecdsa_p256_verify",
                otcrypto_ecdsa_p256_verify(&pk, d, &sig, &ok));

#elif defined(FIPS_DEMO_FAIL_KAT_P256_ECDH)
  otcrypto_blinded_key_t sk = {.keyblob_length = 80, .keyblob = words};
  otcrypto_unblinded_key_t pk = {.key_mode = kOtcryptoKeyModeEcdhP256,
                                 .key_length = 64,
                                 .key = words + 32};
  otcrypto_blinded_key_t ss = {.keyblob_length = 64, .keyblob = words + 64};
  verify_locked("otcrypto_ecdh_p256", otcrypto_ecdh_p256(&sk, &pk, &ss));

#elif defined(FIPS_DEMO_FAIL_KAT_P384_POINT_ON_CURVE)
  otcrypto_unblinded_key_t pt = {
      .key_mode = kOtcryptoKeyModeEcdsaP384, .key_length = 96, .key = words};
  hardened_bool_t ok = kHardenedBoolFalse;
  verify_locked("otcrypto_ecc_p384_point_on_curve",
                otcrypto_ecc_p384_point_on_curve(&pt, &ok));

#elif defined(FIPS_DEMO_FAIL_KAT_P384_BASE_POINT_MUL)
  otcrypto_blinded_key_t sk = {.keyblob_length = 112, .keyblob = words};
  otcrypto_unblinded_key_t pk = {.key_mode = kOtcryptoKeyModeEcdsaP384,
                                 .key_length = 96,
                                 .key = words + 32};
  verify_locked("otcrypto_ecc_p384_base_point_mult",
                otcrypto_ecc_p384_base_point_mult(&sk, &pk));

#elif defined(FIPS_DEMO_FAIL_KAT_P384_SIGN)
  otcrypto_blinded_key_t sk = {.keyblob_length = 112, .keyblob = words};
  otcrypto_hash_digest_t d = {
      .mode = kOtcryptoHashModeSha384, .len = 12, .data = words};
  otcrypto_word32_buf_t sig =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, words + 32, 24);
  verify_locked("otcrypto_ecdsa_p384_sign",
                otcrypto_ecdsa_p384_sign(&sk, d, &sig));

#elif defined(FIPS_DEMO_FAIL_KAT_P384_VERIFY)
  otcrypto_unblinded_key_t pk = {
      .key_mode = kOtcryptoKeyModeEcdsaP384, .key_length = 96, .key = words};
  otcrypto_hash_digest_t d = {
      .mode = kOtcryptoHashModeSha384, .len = 12, .data = words};
  otcrypto_const_word32_buf_t sig =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, words + 32, 24);
  hardened_bool_t ok = kHardenedBoolFalse;
  verify_locked("otcrypto_ecdsa_p384_verify",
                otcrypto_ecdsa_p384_verify(&pk, d, &sig, &ok));

#elif defined(FIPS_DEMO_FAIL_KAT_P384_ECDH)
  otcrypto_blinded_key_t sk = {.keyblob_length = 112, .keyblob = words};
  otcrypto_unblinded_key_t pk = {.key_mode = kOtcryptoKeyModeEcdhP384,
                                 .key_length = 96,
                                 .key = words + 32};
  otcrypto_blinded_key_t ss = {.keyblob_length = 96, .keyblob = words + 64};
  verify_locked("otcrypto_ecdh_p384", otcrypto_ecdh_p384(&sk, &pk, &ss));

#elif defined(FIPS_DEMO_FAIL_KAT_RSA2048_VERIFY)
  verify_locked("otcrypto_rsa_keygen_async_start(2048)",
                otcrypto_rsa_keygen_async_start(kOtcryptoRsaSize2048));

#elif defined(FIPS_DEMO_FAIL_KAT_RSA4096_VERIFY)
  verify_locked("otcrypto_rsa_keygen_async_start(4096)",
                otcrypto_rsa_keygen_async_start(kOtcryptoRsaSize4096));

#elif defined(FIPS_DEMO_FAIL_KAT_RSA4096_SIGN)
  verify_locked("otcrypto_rsa_keygen_async_start(4096)",
                otcrypto_rsa_keygen_async_start(kOtcryptoRsaSize4096));

#elif defined(FIPS_DEMO_FAIL_KAT_ED25519_SIGN)
  otcrypto_blinded_key_t sk = {.keyblob_length = 80, .keyblob = words};
  otcrypto_const_byte_buf_t msg =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, bytes, 16);
  otcrypto_word32_buf_t sig =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, words + 32, 16);
  verify_locked(
      "otcrypto_ed25519_sign",
      otcrypto_ed25519_sign(&sk, &msg, kOtcryptoEddsaSignModeEddsa, &sig));

#elif defined(FIPS_DEMO_FAIL_KAT_ED25519_VERIFY)
  otcrypto_unblinded_key_t pk = {
      .key_mode = kOtcryptoKeyModeEd25519, .key_length = 32, .key = words};
  otcrypto_const_byte_buf_t msg =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, bytes, 16);
  otcrypto_const_word32_buf_t sig =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, words + 32, 16);
  hardened_bool_t ok = kHardenedBoolFalse;
  verify_locked("otcrypto_ed25519_verify",
                otcrypto_ed25519_verify(&pk, &msg, kOtcryptoEddsaSignModeEddsa,
                                        &sig, &ok));

#else
  LOG_INFO("No --fips_fault_inject=kat_* specified; skipping fault trigger.");
#endif

  LOG_INFO("Test: PASSED");
  return true;
}
