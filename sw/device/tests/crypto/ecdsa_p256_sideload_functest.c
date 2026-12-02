// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/impl/keyblob.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/ecc_p256.h"
#include "sw/device/lib/crypto/include/entropy_src.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/key_transport.h"
#include "sw/device/lib/crypto/include/sha2.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/keymgr_dpe_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('t', 's', 't')

enum {
  /* Number of 32-bit words in a SHA256 digest. */
  kSha256DigestWords = 256 / 32,
  /* Number of 32-bit words in a P-256 public key. */
  kP256PublicKeyWords = 512 / 32,
  /* Number of 32-bit words in a P-256 signature. */
  kP256SignatureWords = 512 / 32,
  /* Number of bytes in a P-256 private key. */
  kP256PrivateKeyBytes = 256 / 8,
};

// Message
static const char kMessage[] = "test message";

// DPE context slot for testing, must match the slot defined in the
// keymgr_dpe_testutils.
static const uint32_t kKeymgrDpeSrcSlot = kCreatorRootKeyParams.slot_dst_sel;

#define kPrivateKeyConfig                             \
  ((otcrypto_key_config_t){                           \
      .version = otcrypto_lib_version(),              \
      .key_mode = kOtcryptoKeyModeEcdsaP256,          \
      .key_length = kP256PrivateKeyBytes,             \
      .hw_backed = kHardenedBoolTrue,                 \
      .keymgr_dpe_slot_idx = kKeymgrDpeSrcSlot,       \
      .security_level = kOtcryptoKeySecurityLevelLow, \
  })

static const uint32_t kPrivateKeySalt[8] = {0xdeadbeef, 0xdeadbeef, 0xdeadbeef,
                                            0xdeadbeef, 0xdeadbeef, 0xdeadbeef,
                                            0xdeadbeef, 0xdeadbeef};

static const uint32_t kPrivateKeyVersion = 0x0;

status_t sign_then_verify_test(void) {
  // Allocate space for a hardware-backed key.
  uint32_t keyblob[keyblob_num_words(kPrivateKeyConfig)];
  otcrypto_blinded_key_t private_key = {
      .config = kPrivateKeyConfig,
      .keyblob_length = sizeof(keyblob),
      .keyblob = keyblob,
  };

  // Construct the private key handle.
  TRY(otcrypto_hw_backed_key(kPrivateKeyVersion, kPrivateKeySalt,
                             &private_key));

  // A handle with a bad checksum must be refused.
  private_key.checksum ^= 1;
  TRY_CHECK(status_err(otcrypto_ecdsa_p256_keygen_async_start(&private_key)) ==
            kInvalidArgument);
  private_key.checksum ^= 1;

  // Allocate space for a public key.
  uint32_t pk[kP256PublicKeyWords] = {0};
  otcrypto_unblinded_key_t public_key = {
      .key_mode = kOtcryptoKeyModeEcdsaP256,
      .key_length = sizeof(pk),
      .key = pk,
  };

  // Generate a keypair.
  LOG_INFO("Generating keypair...");
  TRY(otcrypto_ecdsa_p256_keygen(&private_key, &public_key));

  // Hash the message.
  otcrypto_const_byte_buf_t message =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, (unsigned char *)&kMessage,
                        sizeof(kMessage) - 1);
  uint32_t message_digest_data[kSha256DigestWords];
  otcrypto_hash_digest_t message_digest = {
      .data = message_digest_data,
      .len = ARRAYSIZE(message_digest_data),
  };
  TRY(otcrypto_sha2_256(&message, &message_digest));

  // Allocate space for the signature.
  uint32_t sig[kP256SignatureWords] = {0};

  // Generate a signature for the message.
  LOG_INFO("Signing...");
  otcrypto_word32_buf_t sig_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, sig, ARRAYSIZE(sig));
  CHECK_STATUS_OK(otcrypto_ecdsa_p256_sign_verify(&private_key, &public_key,
                                                  message_digest, &sig_buf));

  // Verify the signature.
  LOG_INFO("Verifying...");
  hardened_bool_t verification_result;
  otcrypto_const_word32_buf_t const_sig_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, sig, ARRAYSIZE(sig));
  CHECK_STATUS_OK(otcrypto_ecdsa_p256_verify(
      &public_key, message_digest, &const_sig_buf, &verification_result));

  // The signature should pass verification.
  TRY_CHECK(verification_result == kHardenedBoolTrue);
  return OK_STATUS();
}

static status_t test_setup(void) {
  // Initialize the key manager dpe, which derives the CreatorRootKey.
  // Note: the keymgr_dpe testutils set this up using software entropy, so there
  // is no need to initialize the entropy complex first. However, this is of
  // course not the expected setup in production.
  dif_keymgr_dpe_t keymgr_dpe;
  dif_kmac_t kmac;
  TRY(keymgr_dpe_testutils_startup(&keymgr_dpe, &kmac));
  TRY(keymgr_dpe_testutils_check_state(&keymgr_dpe,
                                       kDifKeymgrDpeStateAvailable));

  // TODO(#30759): Verify the kKeymgrDpeSrcSlot contains a key with boot_stage
  // set to CreatorRootKey!

  // Initialize entropy complex for cryptolib, which the key manager uses to
  // clear sideloaded keys. The `keymgr_dpe_testutils_startup` function restarts
  // the device, so this should happen afterwards.
  return otcrypto_init(kOtcryptoKeySecurityLevelLow);
}

OTTF_DEFINE_TEST_CONFIG();

bool test_main(void) {
  status_t result = OK_STATUS();

  CHECK_STATUS_OK(test_setup());
  EXECUTE_TEST(result, sign_then_verify_test);

  return status_ok(result);
}
