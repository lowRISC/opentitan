// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/tests/crypto/cmvp/cmvp_test_utils.h"

#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/runtime/print.h"

const char *cmvp_indicator_str(otcrypto_cmvp_service_indicator_t indicator) {
  switch (indicator) {
    case kOtcryptoCmvpNoService:
      return "NO_SERVICE";
    case kOtcryptoCmvpApprovedService:
      return "APPROVED";
    case kOtcryptoCmvpNotApprovedService:
      return "NOT_APPROVED";
    default:
      return "UNKNOWN";
  }
}

const char *cmvp_lock_state_str(uint8_t locked_state) {
  switch (locked_state) {
    case kHardenedByteBoolFalse:
      return "UNLOCKED";
    case kHardenedByteBoolTrue:
      return "HARD_LOCKED";
    case kOtcryptoLockStateEntropy:
      return "ENTROPY_LOCKED";
    default:
      return "UNKNOWN";
  }
}

const char *cmvp_kat_bit_name(uint32_t bit) {
  static const char *const kNames[kCmvpKatNumBits] = {
      [kCmvpKatHashSha256Bit] = "HASH_SHA256",
      [kCmvpKatHmacSha256Bit] = "HMAC_SHA256",
      [kCmvpKatHashSha512Bit] = "HASH_SHA512",
      [kCmvpKatHmacSha512Bit] = "HMAC_SHA512",
      [kCmvpKatRngBit] = "RNG",
      [kCmvpKatP256BasePointMulBit] = "P256_BASE_POINT_MUL",
      [kCmvpKatP256PointOnCurveBit] = "P256_POINT_ON_CURVE",
      [kCmvpKatP256SignBit] = "P256_SIGN",
      [kCmvpKatP256VerifyBit] = "P256_VERIFY",
      [kCmvpKatRsa2048VerifyBit] = "RSA2048_VERIFY",
      [kCmvpKatP384SignBit] = "P384_SIGN",
      [kCmvpKatP384VerifyBit] = "P384_VERIFY",
      [kCmvpKatP384BasePointMulBit] = "P384_BASE_POINT_MUL",
      [kCmvpKatP384PointOnCurveBit] = "P384_POINT_ON_CURVE",
      [kCmvpKatAesGcm256EncryptBit] = "AES_GCM_256_ENCRYPT",
      [kCmvpKatAesGcm256DecryptBit] = "AES_GCM_256_DECRYPT",
      [kCmvpKatAesEcb256DecryptBit] = "AES_ECB_256_DECRYPT",
      [kCmvpKatRsa4096VerifyBit] = "RSA4096_VERIFY",
      [kCmvpKatRsa4096SignBit] = "RSA4096_SIGN",
      [kCmvpKatShake256Bit] = "SHAKE_256",
      [kCmvpKatKmac256Bit] = "KMAC_256",
      [kCmvpKatEd25519SignBit] = "ED25519_SIGN",
      [kCmvpKatEd25519VerifyBit] = "ED25519_VERIFY",
      [kCmvpKatKdfCtrHmacBit] = "KDF_CTR_HMAC",
      [kCmvpKatKmacKdfBit] = "KMAC_KDF",
      [kCmvpKatP256EcdhBit] = "P256_ECDH",
      [kCmvpKatP384EcdhBit] = "P384_ECDH",
  };
  if (bit < kCmvpKatNumBits && kNames[bit] != NULL) {
    return kNames[bit];
  }
  return "UNKNOWN";
}

void cmvp_log_kat_diff(uint32_t before, uint32_t after, const char *label) {
  uint32_t diff = after & ~before;
  if (diff == 0) {
    return;
  }
  for (uint32_t bit = 0; bit < kCmvpKatNumBits; ++bit) {
    if ((diff & (1u << bit)) != 0) {
      LOG_INFO("KAT_EXECUTED [%s]: %s (bit %u)", label, cmvp_kat_bit_name(bit),
               (unsigned int)bit);
    }
  }
}

void cmvp_log_hex(const char *label, const uint8_t *data, size_t len) {
  base_printf("%s: ", label);
  for (size_t i = 0; i < len; ++i) {
    base_printf("%02x", data[i]);
  }
  base_printf("\n");
}
