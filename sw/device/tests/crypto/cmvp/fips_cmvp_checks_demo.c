// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan rows 12-30 and row 38:
//   12: For each module service, invoke and show service indicator is correct.
//   13: For each module service, show output is valid / matches expected output
//       (including non-approved algorithms omitted from ACVP).
//   14: AES (ECB/CBC/CTR/CFB/OFB, KWP, CMAC, GCM) invalid key length rejected.
//   15: AES-GCM tag verification with tag length < 32 bits rejected.
//   16: HMAC key shorter than 112 bits -> indicator NOT_APPROVED.
//   17: CMAC tag length shorter than 64 bits -> rejected.
//   18: RSA keygen modulus < 3072 bits -> indicator NOT_APPROVED.
//   19: RSA siggen/sigver with SHA2-256 and 4096-bit modulus -> rejected.
//   20: RSA sigver with pubkey failing SP 800-89 §5.3.3 -> rejected.
//   21: ECDSA siggen/sigver with mismatched hash strength -> rejected.
//   22: ECDSA sigver with invalid pubkey (off-curve) -> rejected.
//   23: KBKDF output key shorter than 112 bits -> indicator NOT_APPROVED.
//   24: KBKDF input key shorter than 112 bits -> indicator NOT_APPROVED.
//   25: DRBG generate via CSRNG -> indicator APPROVED.
//   26: DRBG generate via HMAC-DRBG -> indicator NOT_APPROVED.
//   27: DRBG manual instantiate CSRNG + generate -> indicator NOT_APPROVED.
//   28: cSHAKE with empty N and S matches SHAKE output.
//   29: Non-HW-bound key on otherwise approved service -> APPROVED.
//   30: HW-bound key -> NOT_APPROVED.
//   38: Execution timing: KAT runs before each algorithm is first used (logged
//       via state->kat_state transitions).

#include <stdbool.h>
#include <stdint.h>
#include <string.h>

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/crypto/include/aes.h"
#include "sw/device/lib/crypto/include/aes_gcm.h"
#include "sw/device/lib/crypto/include/cmac.h"
#include "sw/device/lib/crypto/include/cmac_kdf.h"
#include "sw/device/lib/crypto/include/cmvp.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/crypto/include/drbg.h"
#include "sw/device/lib/crypto/include/ecc_curve25519.h"
#include "sw/device/lib/crypto/include/ecc_p256.h"
#include "sw/device/lib/crypto/include/ecc_p384.h"
#include "sw/device/lib/crypto/include/hkdf.h"
#include "sw/device/lib/crypto/include/hmac.h"
#include "sw/device/lib/crypto/include/hmac_drbg.h"
#include "sw/device/lib/crypto/include/integrity.h"
#include "sw/device/lib/crypto/include/kdf_ctr.h"
#include "sw/device/lib/crypto/include/key_transport.h"
#include "sw/device/lib/crypto/include/kmac.h"
#include "sw/device/lib/crypto/include/kmac_kdf.h"
#include "sw/device/lib/crypto/include/rsa.h"
#include "sw/device/lib/crypto/include/sha1.h"
#include "sw/device/lib/crypto/include/sha2.h"
#include "sw/device/lib/crypto/include/sha3.h"
#include "sw/device/lib/crypto/include/tdes.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/runtime/print.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/tests/crypto/cmvp/cmvp_test_utils.h"

OTTF_DEFINE_TEST_CONFIG();

static otcrypto_state_t g_crypto_state = {0};

static otcrypto_cmvp_service_indicator_t report_service(
    const char *label, otcrypto_status_t status, uint32_t *kat_prev) {
  uint32_t kat_now = cmvp_state_cview(&g_crypto_state)->kat_state;
  cmvp_log_kat_diff(*kat_prev, kat_now, label);
  *kat_prev = kat_now;

  otcrypto_cmvp_service_indicator_t ind = kOtcryptoCmvpNoService;
  CHECK_STATUS_OK(otcrypto_cmvp_service_indicator(&ind));
  LOG_INFO("FIPS_DEMO: %s -> status=0x%08x indicator=%s", label, status.value,
           cmvp_indicator_str(ind));
  return ind;
}

static void check_approved(const char *label, otcrypto_status_t status,
                           uint32_t *kat_prev) {
  otcrypto_cmvp_service_indicator_t ind =
      report_service(label, status, kat_prev);
  CHECK_STATUS_OK(status, "%s failed", label);
  CHECK(ind == kOtcryptoCmvpApprovedService, "%s expected APPROVED, got %s",
        label, cmvp_indicator_str(ind));
}

static void check_not_approved_ok(const char *label, otcrypto_status_t status,
                                  uint32_t *kat_prev) {
  otcrypto_cmvp_service_indicator_t ind =
      report_service(label, status, kat_prev);
  CHECK_STATUS_OK(status, "%s failed", label);
  CHECK(ind == kOtcryptoCmvpNotApprovedService,
        "%s expected NOT_APPROVED, got %s", label, cmvp_indicator_str(ind));
}

static void check_rejected(const char *label, otcrypto_status_t status,
                           uint32_t *kat_prev) {
  otcrypto_cmvp_service_indicator_t ind =
      report_service(label, status, kat_prev);
  CHECK(!status_ok(status), "%s expected rejection, got OK", label);
  CHECK(ind == kOtcryptoCmvpNotApprovedService || ind == kOtcryptoCmvpNoService,
        "%s rejected yet reported APPROVED", label);
}

static otcrypto_blinded_key_t make_sym_key(otcrypto_key_mode_t mode,
                                           const uint32_t *raw_words,
                                           size_t key_bytes, uint32_t *keyblob,
                                           size_t keyblob_bytes) {
  memset(keyblob, 0, keyblob_bytes);
  size_t share_words = (key_bytes + 3) / 4;
  uint32_t zero_share[16] = {0};
  otcrypto_const_word32_buf_t s0 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, raw_words, share_words);
  otcrypto_const_word32_buf_t s1 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, zero_share, share_words);
  otcrypto_blinded_key_t key = {
      .config =
          {
              .version = otcrypto_lib_version(),
              .key_mode = mode,
              .key_length = key_bytes,
              .hw_backed = kHardenedBoolFalse,
              .exportable = kHardenedBoolTrue,
              .security_level = kOtcryptoKeySecurityLevelLow,
          },
      .keyblob_length = keyblob_bytes,
      .keyblob = keyblob,
  };
  otcrypto_status_t st = otcrypto_import_blinded_key(&s0, &s1, &key);
  if (!status_ok(st)) {
    // For intentionally invalid key sizes, populate raw keyblob directly so the
    // downstream algorithm API itself rejects the key.
    memcpy(keyblob, raw_words, share_words * sizeof(uint32_t));
    key.checksum = otcrypto_integrity_blinded_checksum(&key);
  }
  return key;
}

static void run_hash_and_xof_checks(uint32_t *kat_prev) {
  LOG_INFO("\n--- Section: Hashes, XOFs & cSHAKE (rows 12, 13, 28, 38) ---");
  static const uint8_t kAbc[] = {'a', 'b', 'c'};
  otcrypto_const_byte_buf_t abc =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, kAbc, sizeof(kAbc));
  otcrypto_const_byte_buf_t empty =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);

  uint32_t out[16] = {0};
  uint32_t out2[16] = {0};

  // SHA-1("abc") = a9993e36 4706816a ba3e2571 7850c26c 9cd0d89d (NOT_APPROVED)
  static const uint8_t kSha1Abc[20] = {0xa9, 0x99, 0x3e, 0x36, 0x47, 0x06, 0x81,
                                       0x6a, 0xba, 0x3e, 0x25, 0x71, 0x78, 0x50,
                                       0xc2, 0x6c, 0x9c, 0xd0, 0xd8, 0x9d};
  otcrypto_hash_digest_t d = {
      .mode = kOtcryptoHashModeSha1, .len = 5, .data = out};
  check_not_approved_ok("otcrypto_sha1", otcrypto_sha1(&abc, &d), kat_prev);
  CHECK(memcmp(out, kSha1Abc, sizeof(kSha1Abc)) == 0, "SHA-1 mismatch");

  // SHA2-256("abc")
  static const uint8_t kSha256Abc[32] = {
      0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40,
      0xde, 0x5d, 0xae, 0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17,
      0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad};
  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashModeSha256, .len = 8, .data = out};
  check_approved("otcrypto_sha2_256", otcrypto_sha2_256(&abc, &d), kat_prev);
  CHECK(memcmp(out, kSha256Abc, sizeof(kSha256Abc)) == 0, "SHA2-256 mismatch");

  // SHA2-384("abc")
  static const uint8_t kSha384Abc[48] = {
      0xcb, 0x00, 0x75, 0x3f, 0x45, 0xa3, 0x5e, 0x8b, 0xb5, 0xa0, 0x3d, 0x69,
      0x9a, 0xc6, 0x50, 0x07, 0x27, 0x2c, 0x32, 0xab, 0x0e, 0xde, 0xd1, 0x63,
      0x1a, 0x8b, 0x60, 0x5a, 0x43, 0xff, 0x5b, 0xed, 0x80, 0x86, 0x07, 0x2b,
      0xa1, 0xe7, 0xcc, 0x23, 0x58, 0xba, 0xec, 0xa1, 0x34, 0xc8, 0x25, 0xa7};
  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashModeSha384, .len = 12, .data = out};
  check_approved("otcrypto_sha2_384", otcrypto_sha2_384(&abc, &d), kat_prev);
  CHECK(memcmp(out, kSha384Abc, sizeof(kSha384Abc)) == 0, "SHA2-384 mismatch");

  // SHA2-512("abc")
  static const uint8_t kSha512Abc[64] = {
      0xdd, 0xaf, 0x35, 0xa1, 0x93, 0x61, 0x7a, 0xba, 0xcc, 0x41, 0x73,
      0x49, 0xae, 0x20, 0x41, 0x31, 0x12, 0xe6, 0xfa, 0x4e, 0x89, 0xa9,
      0x7e, 0xa2, 0x0a, 0x9e, 0xee, 0xe6, 0x4b, 0x55, 0xd3, 0x9a, 0x21,
      0x92, 0x99, 0x2a, 0x27, 0x4f, 0xc1, 0xa8, 0x36, 0xba, 0x3c, 0x23,
      0xa3, 0xfe, 0xeb, 0xbd, 0x45, 0x4d, 0x44, 0x23, 0x64, 0x3c, 0xe8,
      0x0e, 0x2a, 0x9a, 0xc9, 0x4f, 0xa5, 0x4c, 0xa4, 0x9f};
  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashModeSha512, .len = 16, .data = out};
  check_approved("otcrypto_sha2_512", otcrypto_sha2_512(&abc, &d), kat_prev);
  CHECK(memcmp(out, kSha512Abc, sizeof(kSha512Abc)) == 0, "SHA2-512 mismatch");

  // SHA3-224/256/384/512("abc")
  static const uint8_t kSha3_224Abc[28] = {
      0xe6, 0x42, 0x82, 0x4c, 0x3f, 0x8c, 0xf2, 0x4a, 0xd0, 0x92,
      0x34, 0xee, 0x7d, 0x3c, 0x76, 0x6f, 0xc9, 0xa3, 0xa5, 0x16,
      0x8d, 0x0c, 0x94, 0xad, 0x73, 0xb4, 0x6f, 0xdf};
  static const uint8_t kSha3_256Abc[32] = {
      0x3a, 0x98, 0x5d, 0xa7, 0x4f, 0xe2, 0x25, 0xb2, 0x04, 0x5c, 0x17,
      0x2d, 0x6b, 0xd3, 0x90, 0xbd, 0x85, 0x5f, 0x08, 0x6e, 0x3e, 0x9d,
      0x52, 0x5b, 0x46, 0xbf, 0xe2, 0x45, 0x11, 0x43, 0x15, 0x32};
  static const uint8_t kSha3_384Abc[48] = {
      0xec, 0x01, 0x49, 0x82, 0x88, 0x51, 0x6f, 0xc9, 0x26, 0x45, 0x9f, 0x58,
      0xe2, 0xc6, 0xad, 0x8d, 0xf9, 0xb4, 0x73, 0xcb, 0x0f, 0xc0, 0x8c, 0x25,
      0x96, 0xda, 0x7c, 0xf0, 0xe4, 0x9b, 0xe4, 0xb2, 0x98, 0xd8, 0x8c, 0xea,
      0x92, 0x7a, 0xc7, 0xf5, 0x39, 0xf1, 0xed, 0xf2, 0x28, 0x37, 0x6d, 0x25};
  static const uint8_t kSha3_512Abc[64] = {
      0xb7, 0x51, 0x85, 0x0b, 0x1a, 0x57, 0x16, 0x8a, 0x56, 0x93, 0xcd,
      0x92, 0x4b, 0x6b, 0x09, 0x6e, 0x08, 0xf6, 0x21, 0x82, 0x74, 0x44,
      0xf7, 0x0d, 0x88, 0x4f, 0x5d, 0x02, 0x40, 0xd2, 0x71, 0x2e, 0x10,
      0xe1, 0x16, 0xe9, 0x19, 0x2a, 0xf3, 0xc9, 0x1a, 0x7e, 0xc5, 0x76,
      0x47, 0xe3, 0x93, 0x40, 0x57, 0x34, 0x0b, 0x4c, 0xf4, 0x08, 0xd5,
      0xa5, 0x65, 0x92, 0xf8, 0x27, 0x4e, 0xec, 0x53, 0xf0};

  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashModeSha3_224, .len = 7, .data = out};
  check_approved("otcrypto_sha3_224", otcrypto_sha3_224(&abc, &d), kat_prev);
  CHECK(memcmp(out, kSha3_224Abc, sizeof(kSha3_224Abc)) == 0,
        "SHA3-224 mismatch");

  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashModeSha3_256, .len = 8, .data = out};
  check_approved("otcrypto_sha3_256", otcrypto_sha3_256(&abc, &d), kat_prev);
  CHECK(memcmp(out, kSha3_256Abc, sizeof(kSha3_256Abc)) == 0,
        "SHA3-256 mismatch");

  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashModeSha3_384, .len = 12, .data = out};
  check_approved("otcrypto_sha3_384", otcrypto_sha3_384(&abc, &d), kat_prev);
  CHECK(memcmp(out, kSha3_384Abc, sizeof(kSha3_384Abc)) == 0,
        "SHA3-384 mismatch");

  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashModeSha3_512, .len = 16, .data = out};
  check_approved("otcrypto_sha3_512", otcrypto_sha3_512(&abc, &d), kat_prev);
  CHECK(memcmp(out, kSha3_512Abc, sizeof(kSha3_512Abc)) == 0,
        "SHA3-512 mismatch");

  // Row 28: SHAKE128/256 vs cSHAKE128/256 with empty N and S.
  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashXofModeShake128, .len = 8, .data = out};
  otcrypto_hash_digest_t d2 = {
      .mode = kOtcryptoHashXofModeCshake128, .len = 8, .data = out2};
  check_approved("otcrypto_shake128", otcrypto_shake128(&abc, &d), kat_prev);
  check_approved("otcrypto_cshake128(empty N,S)",
                 otcrypto_cshake128(&abc, &empty, &empty, &d2), kat_prev);
  CHECK(memcmp(out, out2, 32) == 0,
        "cSHAKE128(empty N,S) must equal SHAKE128 (row 28)");

  d = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashXofModeShake256, .len = 16, .data = out};
  d2 = (otcrypto_hash_digest_t){
      .mode = kOtcryptoHashXofModeCshake256, .len = 16, .data = out2};
  check_approved("otcrypto_shake256", otcrypto_shake256(&abc, &d), kat_prev);
  check_approved("otcrypto_cshake256(empty N,S)",
                 otcrypto_cshake256(&abc, &empty, &empty, &d2), kat_prev);
  CHECK(memcmp(out, out2, 64) == 0,
        "cSHAKE256(empty N,S) must equal SHAKE256 (row 28)");
}

static void run_symmetric_and_mac_checks(uint32_t *kat_prev) {
  LOG_INFO("\n--- Section: AES, TDES, KWP, CMAC, GCM, HMAC, KMAC ---");
  uint32_t kb1[16] = {0};
  uint32_t kb2[16] = {0};
  uint32_t raw_key[8] = {0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c,
                         0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c};
  uint32_t iv_words[4] = {0};
  uint8_t pt[16] = {0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
                    0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff};
  uint8_t ct[16] = {0};
  uint8_t dec[16] = {0};

  // NIST FIPS 197 Appendix C.1 AES-128-ECB ciphertext.
  static const uint8_t kAes128EcbCt[16] = {0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b,
                                           0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80,
                                           0x70, 0xb4, 0xc5, 0x5a};

  otcrypto_blinded_key_t aes_key =
      make_sym_key(kOtcryptoKeyModeAesEcb, raw_key, 16, kb1, 32);
  otcrypto_word32_buf_t iv =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, iv_words, 4);
  otcrypto_const_byte_buf_t pt_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, pt, 16);
  otcrypto_byte_buf_t ct_buf = OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, ct, 16);
  check_approved("otcrypto_aes(ECB-128 enc)",
                 otcrypto_aes(&aes_key, &iv, kOtcryptoAesModeEcb,
                              kOtcryptoAesOperationEncrypt, &pt_buf,
                              kOtcryptoAesPaddingNull, &ct_buf),
                 kat_prev);
  CHECK(memcmp(ct, kAes128EcbCt, 16) == 0, "AES-128-ECB KAT mismatch");

  // AES CBC/CTR/CFB/OFB round-trip & indicator checks (row 12/13/29).
  static const struct {
    otcrypto_key_mode_t km;
    otcrypto_aes_mode_t am;
    const char *name;
  } kAesModes[] = {
      {kOtcryptoKeyModeAesCbc, kOtcryptoAesModeCbc, "AES-128-CBC"},
      {kOtcryptoKeyModeAesCtr, kOtcryptoAesModeCtr, "AES-128-CTR"},
      {kOtcryptoKeyModeAesCfb, kOtcryptoAesModeCfb, "AES-128-CFB"},
      {kOtcryptoKeyModeAesOfb, kOtcryptoAesModeOfb, "AES-128-OFB"},
  };
  for (size_t i = 0; i < ARRAYSIZE(kAesModes); ++i) {
    otcrypto_blinded_key_t k =
        make_sym_key(kAesModes[i].km, raw_key, 16, kb1, 32);
    memset(iv_words, 0, sizeof(iv_words));
    check_approved(
        kAesModes[i].name,
        otcrypto_aes(&k, &iv, kAesModes[i].am, kOtcryptoAesOperationEncrypt,
                     &pt_buf, kOtcryptoAesPaddingNull, &ct_buf),
        kat_prev);
    memset(iv_words, 0, sizeof(iv_words));
    otcrypto_const_byte_buf_t ct_in =
        OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, ct, 16);
    otcrypto_byte_buf_t dec_buf =
        OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, dec, 16);
    check_approved(
        kAesModes[i].name,
        otcrypto_aes(&k, &iv, kAesModes[i].am, kOtcryptoAesOperationDecrypt,
                     &ct_in, kOtcryptoAesPaddingNull, &dec_buf),
        kat_prev);
    CHECK(memcmp(dec, pt, 16) == 0, "%s round-trip mismatch",
          kAesModes[i].name);
  }

  // Row 14: AES invalid key length (8 bytes = 64 bits) rejected.
  otcrypto_blinded_key_t bad_aes =
      make_sym_key(kOtcryptoKeyModeAesEcb, raw_key, 8, kb1, 16);
  check_rejected("AES invalid key length (64-bit, row 14)",
                 otcrypto_aes(&bad_aes, &iv, kOtcryptoAesModeEcb,
                              kOtcryptoAesOperationEncrypt, &pt_buf,
                              kOtcryptoAesPaddingNull, &ct_buf),
                 kat_prev);

  // AES-KWP wrap/unwrap (approved) + invalid key length (row 14).
  otcrypto_blinded_key_t kek =
      make_sym_key(kOtcryptoKeyModeAesKwp, raw_key, 16, kb1, 32);
  otcrypto_blinded_key_t target =
      make_sym_key(kOtcryptoKeyModeAesCtr, raw_key, 16, kb2, 32);
  uint32_t wrapped[16] = {0};
  size_t wrapped_words = 0;
  CHECK_STATUS_OK(otcrypto_wrapped_key_len(target.config, &wrapped_words));
  otcrypto_word32_buf_t wrap_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, wrapped, wrapped_words);
  check_approved("otcrypto_key_wrap (KWP)",
                 otcrypto_key_wrap(&target, &kek, &wrap_buf), kat_prev);
  uint32_t kb_unw[16] = {0};
  otcrypto_blinded_key_t unwrapped = {
      .config = target.config, .keyblob_length = 32, .keyblob = kb_unw};
  otcrypto_const_word32_buf_t wrap_in =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, wrapped, wrapped_words);
  hardened_bool_t ok = kHardenedBoolFalse;
  check_approved("otcrypto_key_unwrap (KWP)",
                 otcrypto_key_unwrap(&wrap_in, &kek, &ok, &unwrapped),
                 kat_prev);
  CHECK(ok == kHardenedBoolTrue, "AES-KWP unwrap failed");
  otcrypto_blinded_key_t bad_kek =
      make_sym_key(kOtcryptoKeyModeAesKwp, raw_key, 8, kb1, 16);
  check_rejected("AES-KWP invalid KEK length (64-bit, row 14)",
                 otcrypto_key_wrap(&target, &bad_kek, &wrap_buf), kat_prev);

  // AES-GCM encrypt (NOT_APPROVED, external IV) & decrypt (APPROVED).
  otcrypto_blinded_key_t gcm_key =
      make_sym_key(kOtcryptoKeyModeAesGcm, raw_key, 16, kb1, 32);
  uint32_t gcm_iv_words[3] = {0};
  otcrypto_const_word32_buf_t gcm_iv =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, gcm_iv_words, 3);
  otcrypto_const_byte_buf_t aad =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);
  uint32_t tag_words[4] = {0};
  otcrypto_word32_buf_t tag_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, tag_words, 4);
  check_not_approved_ok(
      "otcrypto_aes_gcm_encrypt (ext IV)",
      otcrypto_aes_gcm_encrypt(&gcm_key, &pt_buf, &gcm_iv, &aad,
                               kOtcryptoAesGcmTagLen128, &ct_buf, &tag_buf),
      kat_prev);
  otcrypto_const_byte_buf_t ct_in =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, ct, 16);
  otcrypto_const_word32_buf_t tag_in =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, tag_words, 4);
  otcrypto_byte_buf_t dec_buf = OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, dec, 16);
  check_approved("otcrypto_aes_gcm_decrypt",
                 otcrypto_aes_gcm_decrypt(&gcm_key, &ct_in, &gcm_iv, &aad,
                                          kOtcryptoAesGcmTagLen128, &tag_in,
                                          &dec_buf, &ok),
                 kat_prev);
  CHECK(ok == kHardenedBoolTrue && memcmp(dec, pt, 16) == 0,
        "AES-GCM decrypt round-trip mismatch");

  // Row 14 (GCM bad key size) & Row 15 (GCM invalid tag length < 32 bits).
  otcrypto_blinded_key_t bad_gcm =
      make_sym_key(kOtcryptoKeyModeAesGcm, raw_key, 8, kb1, 16);
  check_rejected("AES-GCM invalid key length (64-bit, row 14)",
                 otcrypto_aes_gcm_decrypt(&bad_gcm, &ct_in, &gcm_iv, &aad,
                                          kOtcryptoAesGcmTagLen128, &tag_in,
                                          &dec_buf, &ok),
                 kat_prev);
  otcrypto_const_word32_buf_t short_tag_in =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, tag_words, 0);
  check_rejected("AES-GCM tag len < 32 bits (row 15)",
                 otcrypto_aes_gcm_decrypt(&gcm_key, &ct_in, &gcm_iv, &aad,
                                          (otcrypto_aes_gcm_tag_len_t)0x0,
                                          &short_tag_in, &dec_buf, &ok),
                 kat_prev);

  // TDES (NOT_APPROVED, round-trip).
  uint32_t tdes_raw[6] = {0x01010101, 0x01010101, 0x80808080,
                          0x80808080, 0x01010101, 0x01010101};
  otcrypto_blinded_key_t tdes_key =
      make_sym_key(kOtcryptoKeyModeTdesEcb, tdes_raw, 24, kb1, 48);
  uint32_t tdes_iv_w[2] = {0};
  otcrypto_word32_buf_t tdes_iv =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, tdes_iv_w, 2);
  otcrypto_const_byte_buf_t tdes_pt =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, pt, 8);
  otcrypto_byte_buf_t tdes_ct = OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, ct, 8);
  check_not_approved_ok("otcrypto_tdes(ECB enc)",
                        otcrypto_tdes(&tdes_key, &tdes_iv, kOtcryptoTdesModeEcb,
                                      kOtcryptoTdesOperationEncrypt, &tdes_pt,
                                      kOtcryptoTdesPaddingNull, &tdes_ct),
                        kat_prev);

  // AES-CMAC (APPROVED) + Row 14 (bad key) + Row 17 (tag < 64 bits rejected).
  otcrypto_blinded_key_t cmac_key =
      make_sym_key(kOtcryptoKeyModeAesCmac, raw_key, 16, kb1, 32);
  check_approved("otcrypto_cmac (128-bit tag)",
                 otcrypto_cmac(&cmac_key, &pt_buf, &tag_buf), kat_prev);
  otcrypto_blinded_key_t bad_cmac =
      make_sym_key(kOtcryptoKeyModeAesCmac, raw_key, 8, kb1, 16);
  check_rejected("CMAC invalid key length (64-bit, row 14)",
                 otcrypto_cmac(&bad_cmac, &pt_buf, &tag_buf), kat_prev);
  otcrypto_word32_buf_t cmac_short_tag =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, tag_words, 1);
  check_rejected("CMAC tag len < 64 bits (32-bit, row 17)",
                 otcrypto_cmac(&cmac_key, &pt_buf, &cmac_short_tag), kat_prev);

  // HMAC-SHA256/384/512 (APPROVED) + HMAC-SHA1 (NOT_APPROVED) + Row 16 (<112b).
  uint32_t mac_words[16] = {0};
  otcrypto_blinded_key_t hmac_key =
      make_sym_key(kOtcryptoKeyModeHmacSha256, raw_key, 32, kb1, 64);
  otcrypto_word32_buf_t mac_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, mac_words, 8);
  check_approved("otcrypto_hmac(SHA2-256, 256-bit key)",
                 otcrypto_hmac(&hmac_key, &pt_buf, &mac_buf), kat_prev);

  otcrypto_blinded_key_t hmac_short =
      make_sym_key(kOtcryptoKeyModeHmacSha256, raw_key, 8, kb1, 16);
  check_not_approved_ok("otcrypto_hmac(SHA2-256, 64-bit key, row 16)",
                        otcrypto_hmac(&hmac_short, &pt_buf, &mac_buf),
                        kat_prev);

  otcrypto_blinded_key_t hmac384 =
      make_sym_key(kOtcryptoKeyModeHmacSha384, raw_key, 32, kb1, 64);
  otcrypto_word32_buf_t mac384 =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, mac_words, 12);
  check_approved("otcrypto_hmac(SHA2-384, 256-bit key)",
                 otcrypto_hmac(&hmac384, &pt_buf, &mac384), kat_prev);

  otcrypto_blinded_key_t hmac512 =
      make_sym_key(kOtcryptoKeyModeHmacSha512, raw_key, 32, kb1, 64);
  otcrypto_word32_buf_t mac512 =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, mac_words, 16);
  check_approved("otcrypto_hmac(SHA2-512, 256-bit key)",
                 otcrypto_hmac(&hmac512, &pt_buf, &mac512), kat_prev);

  otcrypto_blinded_key_t hmac1 =
      make_sym_key(kOtcryptoKeyModeHmacSha1, raw_key, 20, kb1, 40);
  otcrypto_word32_buf_t mac1 =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, mac_words, 5);
  check_not_approved_ok("otcrypto_hmac_sha1",
                        otcrypto_hmac_sha1(&hmac1, &pt_buf, &mac1), kat_prev);

  // KMAC-128 & KMAC-256 (APPROVED).
  otcrypto_blinded_key_t kmac128_key =
      make_sym_key(kOtcryptoKeyModeKmac128, raw_key, 16, kb1, 32);
  check_approved("otcrypto_kmac(KMAC128)",
                 otcrypto_kmac(&kmac128_key, &pt_buf, &aad, 32, &mac_buf),
                 kat_prev);
  otcrypto_blinded_key_t kmac256_key =
      make_sym_key(kOtcryptoKeyModeKmac256, raw_key, 32, kb1, 64);
  check_approved("otcrypto_kmac(KMAC256)",
                 otcrypto_kmac(&kmac256_key, &pt_buf, &aad, 32, &mac_buf),
                 kat_prev);

  // Row 30: HW-bound key -> NOT_APPROVED (report even if keymgr is not ready).
  uint32_t hw_kb[9] = {0};
  uint32_t salt[8] = {1, 2, 3, 4, 5, 6, 7, 8};
  otcrypto_blinded_key_t hw_key = {
      .config =
          {
              .version = otcrypto_lib_version(),
              .key_mode = kOtcryptoKeyModeAesEcb,
              .key_length = 32,
              .hw_backed = kHardenedBoolTrue,
              .security_level = kOtcryptoKeySecurityLevelLow,
          },
      .keyblob_length = sizeof(hw_kb),
      .keyblob = hw_kb,
  };
  CHECK_STATUS_OK(otcrypto_hw_backed_key(0, salt, &hw_key));
  otcrypto_status_t hw_st = otcrypto_aes(&hw_key, &iv, kOtcryptoAesModeEcb,
                                         kOtcryptoAesOperationEncrypt, &pt_buf,
                                         kOtcryptoAesPaddingNull, &ct_buf);
  otcrypto_cmvp_service_indicator_t hw_ind =
      report_service("otcrypto_aes(HW-backed, row 30)", hw_st, kat_prev);
  CHECK(hw_ind == kOtcryptoCmvpNotApprovedService,
        "HW-backed AES must report NOT_APPROVED, got %s",
        cmvp_indicator_str(hw_ind));

  hw_key.config.key_mode = kOtcryptoKeyModeAesCmac;
  CHECK_STATUS_OK(otcrypto_hw_backed_key(0, salt, &hw_key));
  hw_ind = report_service("otcrypto_cmac(HW-backed, row 30)",
                          otcrypto_cmac(&hw_key, &pt_buf, &tag_buf), kat_prev);
  CHECK(hw_ind == kOtcryptoCmvpNotApprovedService,
        "HW-backed CMAC must report NOT_APPROVED, got %s",
        cmvp_indicator_str(hw_ind));

  hw_key.config.key_mode = kOtcryptoKeyModeKmac256;
  CHECK_STATUS_OK(otcrypto_hw_backed_key(0, salt, &hw_key));
  hw_ind = report_service("otcrypto_kmac(HW-backed, row 30)",
                          otcrypto_kmac(&hw_key, &pt_buf, &aad, 32, &mac_buf),
                          kat_prev);
  CHECK(hw_ind == kOtcryptoCmvpNotApprovedService,
        "HW-backed KMAC must report NOT_APPROVED, got %s",
        cmvp_indicator_str(hw_ind));
}

static void run_kdf_and_drbg_checks(uint32_t *kat_prev) {
  LOG_INFO("\n--- Section: KDFs & DRBGs (rows 12, 13, 23-27, 38) ---");
  uint32_t raw_key[8] = {0x11111111, 0x22222222, 0x33333333, 0x44444444,
                         0x55555555, 0x66666666, 0x77777777, 0x88888888};
  uint32_t kb_in[16] = {0};
  uint32_t kb_out[16] = {0};
  static const uint8_t kLabel[] = {'L', 'A', 'B', 'E', 'L'};
  static const uint8_t kCtx[] = {1, 2, 3, 4};
  otcrypto_const_byte_buf_t label =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, kLabel, sizeof(kLabel));
  otcrypto_const_byte_buf_t ctx =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, kCtx, sizeof(kCtx));
  otcrypto_const_byte_buf_t empty =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, NULL, 0);

  // KDF-CTR-HMAC approved (>=112 bits in & out).
  otcrypto_blinded_key_t kdk =
      make_sym_key(kOtcryptoKeyModeHmacSha256, raw_key, 32, kb_in, 64);
  otcrypto_blinded_key_t okm = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeAesEcb,
                 .key_length = 16,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = 32,
      .keyblob = kb_out,
  };
  check_approved("otcrypto_kdf_ctr_hmac (>=112b)",
                 otcrypto_kdf_ctr_hmac(&kdk, &label, &ctx, &okm), kat_prev);

  // Row 23: KBKDF output key < 112 bits (8 bytes = 64 bits) -> NOT_APPROVED.
  otcrypto_blinded_key_t okm_short = okm;
  okm_short.config.key_length = 8;
  okm_short.keyblob_length = 16;
  check_not_approved_ok("otcrypto_kdf_ctr_hmac (out 64b, row 23)",
                        otcrypto_kdf_ctr_hmac(&kdk, &label, &ctx, &okm_short),
                        kat_prev);

  // Row 24: KBKDF input key < 112 bits (8 bytes = 64 bits) -> NOT_APPROVED.
  otcrypto_blinded_key_t kdk_short =
      make_sym_key(kOtcryptoKeyModeHmacSha256, raw_key, 8, kb_in, 16);
  check_not_approved_ok("otcrypto_kdf_ctr_hmac (in 64b, row 24)",
                        otcrypto_kdf_ctr_hmac(&kdk_short, &label, &ctx, &okm),
                        kat_prev);

  // KMAC-KDF approved + short output (row 23).
  otcrypto_blinded_key_t kmac_kdk =
      make_sym_key(kOtcryptoKeyModeKdfKmac256, raw_key, 32, kb_in, 64);
  check_approved("otcrypto_kmac_kdf (>=112b)",
                 otcrypto_kmac_kdf(&kmac_kdk, &label, &ctx, &okm), kat_prev);
  check_not_approved_ok("otcrypto_kmac_kdf (out 64b, row 23)",
                        otcrypto_kmac_kdf(&kmac_kdk, &label, &ctx, &okm_short),
                        kat_prev);

  // CMAC-KDF & HKDF (NOT_APPROVED).
  otcrypto_blinded_key_t cmac_kdk =
      make_sym_key(kOtcryptoKeyModeAesCmac, raw_key, 16, kb_in, 32);
  check_not_approved_ok("otcrypto_cmac_kdf",
                        otcrypto_cmac_kdf(&cmac_kdk, &label, &ctx, &okm),
                        kat_prev);
  otcrypto_blinded_key_t hkdf_kdk =
      make_sym_key(kOtcryptoKeyModeHmacSha256, raw_key, 32, kb_in, 64);
  check_not_approved_ok("otcrypto_hkdf",
                        otcrypto_hkdf(&hkdf_kdk, &label, &ctx, &okm), kat_prev);

  // Row 25: CSRNG DRBG instantiate/generate -> APPROVED.
  uint32_t rnd[8] = {0};
  otcrypto_word32_buf_t rnd_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, rnd, ARRAYSIZE(rnd));
  check_approved("otcrypto_drbg_instantiate", otcrypto_drbg_instantiate(&empty),
                 kat_prev);
  check_approved("otcrypto_drbg_generate (CSRNG, row 25)",
                 otcrypto_drbg_generate(&empty, &rnd_buf), kat_prev);
  check_approved("otcrypto_drbg_uninstantiate", otcrypto_drbg_uninstantiate(),
                 kat_prev);

  // Symmetric keygen (APPROVED). It instantiates CSRNG internally, so
  // uninstantiate afterward before testing manual instantiation below.
  check_approved("otcrypto_symmetric_keygen",
                 otcrypto_symmetric_keygen(&empty, &okm), kat_prev);
  CHECK_STATUS_OK(otcrypto_drbg_uninstantiate());

  // Row 26: HMAC-DRBG generate -> NOT_APPROVED.
  otcrypto_hmac_drbg_context_t hdrbg;
  uint8_t entropy[48] = {0x42};
  uint8_t nonce[16] = {0x24};
  uint8_t h_out[32] = {0};
  otcrypto_const_byte_buf_t ent_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, entropy, sizeof(entropy));
  otcrypto_const_byte_buf_t nonce_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, nonce, sizeof(nonce));
  otcrypto_byte_buf_t h_out_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_byte_buf_t, h_out, sizeof(h_out));
  check_not_approved_ok(
      "otcrypto_hmac_drbg_init",
      otcrypto_hmac_drbg_init(&hdrbg, &ent_buf, &nonce_buf, &empty, 100,
                              kOtcryptoHashModeSha256),
      kat_prev);
  check_not_approved_ok("otcrypto_hmac_drbg_generate (row 26)",
                        otcrypto_hmac_drbg_generate(&hdrbg, &empty, &h_out_buf),
                        kat_prev);
  check_not_approved_ok("otcrypto_hmac_drbg_deinit",
                        otcrypto_hmac_drbg_deinit(&hdrbg), kat_prev);

  // Row 27: Manual CSRNG instantiate + generate -> NOT_APPROVED.
  check_not_approved_ok("otcrypto_drbg_manual_instantiate (row 27)",
                        otcrypto_drbg_manual_instantiate(&ent_buf, &empty),
                        kat_prev);
  check_not_approved_ok("otcrypto_drbg_manual_generate (row 27)",
                        otcrypto_drbg_manual_generate(&empty, &rnd_buf),
                        kat_prev);
  check_approved("otcrypto_drbg_uninstantiate (post-manual)",
                 otcrypto_drbg_uninstantiate(), kat_prev);
}

static void run_asymmetric_checks(uint32_t *kat_prev) {
  LOG_INFO("\n--- Section: ECC & RSA (rows 12, 13, 18-22, 38) ---");
  static const uint8_t kMsg[] = "CMVP test message";
  otcrypto_const_byte_buf_t msg =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, kMsg, sizeof(kMsg) - 1);

  // ECDSA P-256 keygen + hash_sign_verify_final + hash_verify_final (APPROVED).
  uint32_t p256_kb[20] = {0};
  uint32_t p256_pk_w[16] = {0};
  otcrypto_blinded_key_t p256_sk = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeEcdsaP256,
                 .key_length = 32,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(p256_kb),
      .keyblob = p256_kb,
  };
  otcrypto_unblinded_key_t p256_pk = {
      .key_mode = kOtcryptoKeyModeEcdsaP256,
      .key_length = sizeof(p256_pk_w),
      .key = p256_pk_w,
  };
  check_approved("otcrypto_ecdsa_p256_keygen",
                 otcrypto_ecdsa_p256_keygen(&p256_sk, &p256_pk), kat_prev);

  uint32_t p256_sig_w[16] = {0};
  otcrypto_word32_buf_t p256_sig =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, p256_sig_w, 16);
  otcrypto_hash_context_t hctx;
  CHECK_STATUS_OK(otcrypto_hash_init(&hctx, kOtcryptoHashModeSha256));
  CHECK_STATUS_OK(otcrypto_hash_update(&hctx, &msg));
  check_approved("otcrypto_ecdsa_p256_hash_sign_verify_final",
                 otcrypto_ecdsa_p256_hash_sign_verify_final(&p256_sk, &p256_pk,
                                                            &hctx, &p256_sig),
                 kat_prev);

  hardened_bool_t ok = kHardenedBoolFalse;
  otcrypto_const_word32_buf_t p256_sig_in =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, p256_sig_w, 16);
  CHECK_STATUS_OK(otcrypto_hash_init(&hctx, kOtcryptoHashModeSha256));
  CHECK_STATUS_OK(otcrypto_hash_update(&hctx, &msg));
  check_approved(
      "otcrypto_ecdsa_p256_hash_verify_final",
      otcrypto_ecdsa_p256_hash_verify_final(&p256_pk, &hctx, &p256_sig_in, &ok),
      kat_prev);
  CHECK(ok == kHardenedBoolTrue, "ECDSA P-256 verify failed");

  // Row 21: ECDSA P-256 with mismatched hash (SHA-1) rejected / P-384 w/ SHA256
  uint32_t dummy_d[12] = {0};
  otcrypto_hash_digest_t bad_d = {
      .mode = kOtcryptoHashXofModeShake128, .len = 8, .data = dummy_d};
  check_rejected("ECDSA P-256 mismatched hash (row 21)",
                 otcrypto_ecdsa_p256_sign(&p256_sk, bad_d, &p256_sig),
                 kat_prev);

  // Row 22: ECDSA P-256 verify with off-curve public key rejected.
  uint32_t bad_pk_w[16];
  memcpy(bad_pk_w, p256_pk_w, sizeof(bad_pk_w));
  bad_pk_w[0] ^= 1;
  otcrypto_unblinded_key_t bad_pk = {
      .key_mode = kOtcryptoKeyModeEcdsaP256,
      .key_length = sizeof(bad_pk_w),
      .key = bad_pk_w,
  };
  bad_pk.checksum = otcrypto_integrity_unblinded_checksum(&bad_pk);
  CHECK_STATUS_OK(otcrypto_hash_init(&hctx, kOtcryptoHashModeSha256));
  CHECK_STATUS_OK(otcrypto_hash_update(&hctx, &msg));
  check_rejected(
      "ECDSA P-256 off-curve pubkey (row 22)",
      otcrypto_ecdsa_p256_hash_verify_final(&bad_pk, &hctx, &p256_sig_in, &ok),
      kat_prev);

  // ECDH P-256 keygen + shared secret (APPROVED).
  uint32_t p256_ecdh_kb[20] = {0};
  uint32_t p256_ecdh_pk_w[16] = {0};
  uint32_t p256_ss_kb[16] = {0};
  otcrypto_blinded_key_t p256_ecdh_sk = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeEcdhP256,
                 .key_length = 32,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(p256_ecdh_kb),
      .keyblob = p256_ecdh_kb,
  };
  otcrypto_unblinded_key_t p256_ecdh_pk = {
      .key_mode = kOtcryptoKeyModeEcdhP256,
      .key_length = sizeof(p256_ecdh_pk_w),
      .key = p256_ecdh_pk_w,
  };
  otcrypto_blinded_key_t p256_ss = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeAesCtr,
                 .key_length = 32,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(p256_ss_kb),
      .keyblob = p256_ss_kb,
  };
  check_approved("otcrypto_ecdh_p256_keygen",
                 otcrypto_ecdh_p256_keygen(&p256_ecdh_sk, &p256_ecdh_pk),
                 kat_prev);
  check_approved("otcrypto_ecdh_p256",
                 otcrypto_ecdh_p256(&p256_ecdh_sk, &p256_ecdh_pk, &p256_ss),
                 kat_prev);

  // ECDSA P-384 keygen + hash_sign_verify_final + hash_verify_final (APPROVED).
  uint32_t p384_kb[28] = {0};
  uint32_t p384_pk_w[24] = {0};
  otcrypto_blinded_key_t p384_sk = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeEcdsaP384,
                 .key_length = 48,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(p384_kb),
      .keyblob = p384_kb,
  };
  otcrypto_unblinded_key_t p384_pk = {
      .key_mode = kOtcryptoKeyModeEcdsaP384,
      .key_length = sizeof(p384_pk_w),
      .key = p384_pk_w,
  };
  check_approved("otcrypto_ecdsa_p384_keygen",
                 otcrypto_ecdsa_p384_keygen(&p384_sk, &p384_pk), kat_prev);
  uint32_t p384_sig_w[24] = {0};
  otcrypto_word32_buf_t p384_sig =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, p384_sig_w, 24);
  CHECK_STATUS_OK(otcrypto_hash_init(&hctx, kOtcryptoHashModeSha384));
  CHECK_STATUS_OK(otcrypto_hash_update(&hctx, &msg));
  check_approved("otcrypto_ecdsa_p384_hash_sign_verify_final",
                 otcrypto_ecdsa_p384_hash_sign_verify_final(&p384_sk, &p384_pk,
                                                            &hctx, &p384_sig),
                 kat_prev);
  otcrypto_const_word32_buf_t p384_sig_in =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, p384_sig_w, 24);
  CHECK_STATUS_OK(otcrypto_hash_init(&hctx, kOtcryptoHashModeSha384));
  CHECK_STATUS_OK(otcrypto_hash_update(&hctx, &msg));
  check_approved(
      "otcrypto_ecdsa_p384_hash_verify_final",
      otcrypto_ecdsa_p384_hash_verify_final(&p384_pk, &hctx, &p384_sig_in, &ok),
      kat_prev);
  CHECK(ok == kHardenedBoolTrue, "ECDSA P-384 verify failed");

  // ECDH P-384 keygen + shared secret (APPROVED).
  uint32_t p384_ecdh_kb[28] = {0};
  uint32_t p384_ecdh_pk_w[24] = {0};
  uint32_t p384_ss_kb[24] = {0};
  otcrypto_blinded_key_t p384_ecdh_sk = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeEcdhP384,
                 .key_length = 48,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(p384_ecdh_kb),
      .keyblob = p384_ecdh_kb,
  };
  otcrypto_unblinded_key_t p384_ecdh_pk = {
      .key_mode = kOtcryptoKeyModeEcdhP384,
      .key_length = sizeof(p384_ecdh_pk_w),
      .key = p384_ecdh_pk_w,
  };
  otcrypto_blinded_key_t p384_ss = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeAesCtr,
                 .key_length = 48,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(p384_ss_kb),
      .keyblob = p384_ss_kb,
  };
  check_approved("otcrypto_ecdh_p384_keygen",
                 otcrypto_ecdh_p384_keygen(&p384_ecdh_sk, &p384_ecdh_pk),
                 kat_prev);
  check_approved("otcrypto_ecdh_p384",
                 otcrypto_ecdh_p384(&p384_ecdh_sk, &p384_ecdh_pk, &p384_ss),
                 kat_prev);

  // ECDSA P-384 mismatched hash (SHA-256 < P-384 strength, row 21).
  otcrypto_hash_digest_t sha256_d = {
      .mode = kOtcryptoHashModeSha256, .len = 8, .data = dummy_d};
  check_rejected(
      "ECDSA P-384 verify w/ SHA-256 (row 21)",
      otcrypto_ecdsa_p384_verify(&p384_pk, sha256_d, &p384_sig_in, &ok),
      kat_prev);

  // Ed25519 keygen + sign + verify (APPROVED).
  // 2 * (32 + 8) = 80 bytes for masked Curve25519 private keyblob (20 words).
  uint32_t ed_kb[20] = {0};
  uint32_t ed_pk_w[8] = {0};
  otcrypto_blinded_key_t ed_sk = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeEd25519,
                 .key_length = 32,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(ed_kb),
      .keyblob = ed_kb,
  };
  otcrypto_unblinded_key_t ed_pk = {
      .key_mode = kOtcryptoKeyModeEd25519,
      .key_length = sizeof(ed_pk_w),
      .key = ed_pk_w,
  };
  check_approved("otcrypto_ed25519_keygen",
                 otcrypto_ed25519_keygen(&ed_sk, &ed_pk), kat_prev);
  uint32_t ed_sig_w[16] = {0};
  otcrypto_word32_buf_t ed_sig =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, ed_sig_w, 16);
  check_approved(
      "otcrypto_ed25519_sign",
      otcrypto_ed25519_sign(&ed_sk, &msg, kOtcryptoEddsaSignModeEddsa, &ed_sig),
      kat_prev);
  otcrypto_const_word32_buf_t ed_sig_in =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, ed_sig_w, 16);
  check_approved(
      "otcrypto_ed25519_verify",
      otcrypto_ed25519_verify(&ed_pk, &msg, kOtcryptoEddsaSignModeEddsa,
                              &ed_sig_in, &ok),
      kat_prev);
  CHECK(ok == kHardenedBoolTrue, "Ed25519 verify failed");

  // X25519 keygen (NOT_APPROVED).
  otcrypto_blinded_key_t x_sk = ed_sk;
  x_sk.config.key_mode = kOtcryptoKeyModeX25519;
  otcrypto_unblinded_key_t x_pk = ed_pk;
  x_pk.key_mode = kOtcryptoKeyModeX25519;
  check_not_approved_ok("otcrypto_x25519_keygen",
                        otcrypto_x25519_keygen(&x_sk, &x_pk), kat_prev);

  // Row 18: RSA keygen < 3072 bits (2048) -> NOT_APPROVED.
  static uint32_t rsa2k_pk_w[kOtcryptoRsa2048PublicKeyBytes / 4];
  static uint32_t rsa2k_kb[kOtcryptoRsa2048PrivateKeyblobBytes / 4];
  otcrypto_unblinded_key_t rsa2k_pk = {
      .key_mode = kOtcryptoKeyModeRsaSignPkcs,
      .key_length = sizeof(rsa2k_pk_w),
      .key = rsa2k_pk_w,
  };
  otcrypto_blinded_key_t rsa2k_sk = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeRsaSignPkcs,
                 .key_length = kOtcryptoRsa2048PrivateKeyBytes,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(rsa2k_kb),
      .keyblob = rsa2k_kb,
  };
  check_not_approved_ok(
      "otcrypto_rsa_keygen(2048, row 18)",
      otcrypto_rsa_keygen(kOtcryptoRsaSize2048, &rsa2k_pk, &rsa2k_sk),
      kat_prev);

  // Row 20: RSA sigver with invalid pubkey failing SP 800-89 §5.3.3 (even N).
  static uint32_t rsa4k_mod[128];
  memset(rsa4k_mod, 0, sizeof(rsa4k_mod));
  rsa4k_mod[127] = 0x80000000u;  // MSB set, LSB = 0 (even -> invalid).
  static uint32_t rsa4k_pk_w[kOtcryptoRsa4096PublicKeyBytes / 4];
  otcrypto_unblinded_key_t rsa4k_pk = {
      .key_mode = kOtcryptoKeyModeRsaSignPkcs,
      .key_length = sizeof(rsa4k_pk_w),
      .key = rsa4k_pk_w,
  };
  otcrypto_const_word32_buf_t mod_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, rsa4k_mod, 128);
  otcrypto_status_t pk_st = otcrypto_rsa_public_key_construct(
      kOtcryptoRsaSize4096, &mod_buf, &rsa4k_pk);
  (void)report_service("otcrypto_rsa_public_key_construct(even N)", pk_st,
                       kat_prev);
  if (!status_ok(pk_st)) {
    memcpy(rsa4k_pk_w, rsa4k_mod, sizeof(rsa4k_mod));
    rsa4k_pk.checksum = otcrypto_integrity_unblinded_checksum(&rsa4k_pk);
  }
  static uint32_t rsa4k_sig_w[128] = {0};
  otcrypto_const_word32_buf_t rsa4k_sig_in =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, rsa4k_sig_w, 128);
  CHECK_STATUS_OK(otcrypto_hash_init(&hctx, kOtcryptoHashModeSha512));
  CHECK_STATUS_OK(otcrypto_hash_update(&hctx, &msg));
  check_rejected(
      "RSA sigver even N (SP 800-89 §5.3.3, row 20)",
      otcrypto_rsa_hash_verify_final(&rsa4k_pk, &hctx, kOtcryptoRsaPaddingPkcs,
                                     &rsa4k_sig_in, &ok),
      kat_prev);

  // Row 19: RSA-4096 sigver/siggen with SHA2-256 -> rejected.
  // Use a valid RSA-4096 keypair (same vector as rsa_4096_signature_functest)
  // so SP 800-89 modulus validation passes and the SHA2-256 check fires.
  static const uint32_t kRsa4096Mod[128] = {
      0x3114efe5, 0x85c4bdcf, 0x02cdc82c, 0xde80fc8b, 0xea50031c, 0x7c4ceeb0,
      0x17488f53, 0xf071b30b, 0xb1d4b69c, 0xa86ad866, 0xd33d1707, 0xa970c3dc,
      0xf22b2197, 0x2ab3eb21, 0xf9699bf2, 0x4f473ba5, 0xef92361d, 0xcf348dfb,
      0x8dfeae93, 0xc7b2b40c, 0x4ab8c5fc, 0x964c7c04, 0x74fe316c, 0x3a9c60c4,
      0xdea0d12f, 0xff3fed73, 0xf9ae495a, 0xcaacc7d0, 0x19567c96, 0xebead54f,
      0x8ad109a2, 0xa272f676, 0x6398b8b1, 0x3cdee7b2, 0x065717ba, 0x43a405d3,
      0xd476a753, 0x5428afc5, 0x69c52607, 0x0b87bef1, 0x95e0d71a, 0xf63d8d44,
      0xcc710705, 0x43957974, 0x04c40c5f, 0xb02f8766, 0x0d87195e, 0x4a690b24,
      0x21712525, 0xbf4a036b, 0xef593e46, 0x69f8e760, 0x1f538ee5, 0x456b541d,
      0x9d589400, 0x59c05b94, 0x5b26d7fb, 0xb9543c03, 0x78fc971e, 0xd214c970,
      0x87bf02a1, 0xf405ca03, 0x678acef1, 0x9ead0010, 0x92da7874, 0x68ae9ea5,
      0x5d772fa1, 0xae584a1c, 0xa341b921, 0xf9795da6, 0x84137166, 0xd94c6f9a,
      0xe9366e3f, 0xf7b2fe46, 0x371e6534, 0x9a16aa5e, 0x741a0a13, 0xcf2c938d,
      0x164bdfe9, 0xf41e8e1a, 0x76b81c66, 0xfb970138, 0xe4605201, 0x6c4bc2bc,
      0x48ba51ca, 0x910a8698, 0x52b6aeb4, 0x301ba271, 0x7d4b42e4, 0x9a20f366,
      0x456d1b34, 0x2ac2bfcf, 0xa9db50ec, 0x5e2494c3, 0xda83238c, 0x0733ddac,
      0xc11a4611, 0xe6f54599, 0xa080a8de, 0xa83522b7, 0x28f41846, 0xc5c7c09e,
      0xdf176908, 0x2797e007, 0x78c11056, 0xe616c668, 0xf7d34763, 0x94274031,
      0x81890d97, 0xb7975de6, 0xcaa24b43, 0xee537161, 0x5096eb55, 0xc93741ae,
      0xf3b55b92, 0xa911acb9, 0xca9ec1c8, 0x8711d18b, 0xbdff524f, 0x149f474a,
      0xca455764, 0xf5cff3d6, 0x74a00192, 0xbb56c41e, 0xb7b12778, 0xc52ceccb,
      0xb8100867, 0x923d26b1,
  };
  static const uint32_t kRsa4096Exp[128] = {
      0x2605e651, 0x2109108d, 0x4c0f18d0, 0xed4cacbe, 0x6b11c61d, 0xbdbc9c78,
      0x2fcbfb38, 0xe077dea9, 0x4a977ff1, 0x90a218e0, 0x010cc1af, 0xed1cf5db,
      0x0a86efb9, 0xf0f0ec3a, 0xdb656795, 0xa6bca8d4, 0x1fc075d6, 0xccb95bca,
      0x1707763e, 0xdb82a4c1, 0x9255f7ad, 0x252a9da3, 0xf3c16658, 0x248f7d36,
      0xcf40085e, 0x01204058, 0xea48ce78, 0x9d1bf875, 0xa40c8a12, 0x4eb8bd8a,
      0xe62df4f6, 0xf29cbee4, 0xe3a10c0e, 0x6a6ed6f1, 0xbd010750, 0xf87aa3cc,
      0x1aa75fe8, 0xfb339c32, 0x7af1eeb7, 0x9e895046, 0xff0f46e5, 0xeeb31968,
      0x3130ab1b, 0xeda00eb9, 0x7955470f, 0xcda8258a, 0x3409f25c, 0x087d75f5,
      0xe9371f6d, 0x73fb2898, 0x1b146fdb, 0x9c7269f6, 0xbc4e0726, 0x3a019ce8,
      0x63a211a9, 0x53d53ac4, 0x56bc03a5, 0x7a62418a, 0x008462ec, 0x08edc6ec,
      0x9ea004b7, 0x297fec02, 0x658a898c, 0x17fecf98, 0xbbdf8614, 0x35d62e48,
      0x732733f0, 0xfab68add, 0xd5f33769, 0x20c3e544, 0x6fb994e6, 0xd6e33454,
      0xe5f47481, 0xd71feec2, 0xfa652698, 0x3f799a71, 0x7c3a04ca, 0x30486fe6,
      0x431e12a1, 0x2c603f8b, 0x5a7d0299, 0x99f6bd53, 0x524c38a0, 0x8282029e,
      0xca2f0fa3, 0xaadc68d6, 0x7ceeccf7, 0xe138bc78, 0x5013f95b, 0x1ac64d4a,
      0xb1280f06, 0x08c35154, 0x145b46d7, 0xcbde4a51, 0x9870bb78, 0x47a61a12,
      0xdd537df8, 0xd4333901, 0x13a2f960, 0xe4d19cb4, 0xc1d4e3fc, 0x787050b5,
      0x16a63e7c, 0x145c7309, 0x1611b6cb, 0x5739689e, 0x87d2a8bd, 0xfd442d5f,
      0x5f977d4f, 0x6b291165, 0xb5fee9cc, 0x450616c8, 0x1ede7a54, 0x4f45584d,
      0x22ab1275, 0x0d47a9a4, 0xd732a9ab, 0xeb225cbf, 0xd043c3bf, 0xd673c558,
      0x71829dad, 0x5bc721d2, 0x66375e47, 0x63a53d3b, 0x16d9ec66, 0x18a2c3b6,
      0x965d9408, 0x19aacb83,
  };
  static const uint32_t kZero128[128] = {0};
  otcrypto_const_word32_buf_t valid_mod =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, kRsa4096Mod, 128);
  otcrypto_const_word32_buf_t d0 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, kRsa4096Exp, 128);
  otcrypto_const_word32_buf_t d1 =
      OTCRYPTO_MAKE_BUF(otcrypto_const_word32_buf_t, kZero128, 128);
  CHECK_STATUS_OK(otcrypto_rsa_public_key_construct(kOtcryptoRsaSize4096,
                                                    &valid_mod, &rsa4k_pk));
  CHECK_STATUS_OK(otcrypto_hash_init(&hctx, kOtcryptoHashModeSha256));
  CHECK_STATUS_OK(otcrypto_hash_update(&hctx, &msg));
  check_rejected(
      "RSA-4096 sigver w/ SHA2-256 (row 19)",
      otcrypto_rsa_hash_verify_final(&rsa4k_pk, &hctx, kOtcryptoRsaPaddingPkcs,
                                     &rsa4k_sig_in, &ok),
      kat_prev);
  static uint32_t rsa4k_kb[kOtcryptoRsa4096PrivateKeyblobBytes / 4] = {0};
  otcrypto_blinded_key_t rsa4k_sk = {
      .config = {.version = otcrypto_lib_version(),
                 .key_mode = kOtcryptoKeyModeRsaSignPkcs,
                 .key_length = kOtcryptoRsa4096PrivateKeyBytes,
                 .hw_backed = kHardenedBoolFalse,
                 .security_level = kOtcryptoKeySecurityLevelLow},
      .keyblob_length = sizeof(rsa4k_kb),
      .keyblob = rsa4k_kb,
  };
  CHECK_STATUS_OK(otcrypto_rsa_private_key_from_exponents(
      kOtcryptoRsaSize4096, &valid_mod, &d0, &d1, &rsa4k_sk));
  otcrypto_word32_buf_t rsa4k_sig =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, rsa4k_sig_w, 128);
  CHECK_STATUS_OK(otcrypto_hash_init(&hctx, kOtcryptoHashModeSha256));
  CHECK_STATUS_OK(otcrypto_hash_update(&hctx, &msg));
  check_rejected(
      "RSA-4096 siggen w/ SHA2-256 (row 19)",
      otcrypto_rsa_hash_sign_verify_final(&rsa4k_sk, &rsa4k_pk, &hctx,
                                          kOtcryptoRsaPaddingPkcs, &rsa4k_sig),
      kat_prev);
}

bool test_main(void) {
  LOG_INFO("Starting CMVP Service Indicator & Parameter Demo (rows 12-30, 38)");

  uint32_t kat_prev = 0;
  CHECK_STATUS_OK(otcrypto_init(kOtcryptoKeySecurityLevelLow, &g_crypto_state));
  CSR_CLEAR_BITS(CSR_REG_CPUCTRL, 0x4);
  cmvp_log_kat_diff(kat_prev, cmvp_state_cview(&g_crypto_state)->kat_state,
                    "otcrypto_init");
  kat_prev = cmvp_state_cview(&g_crypto_state)->kat_state;

  // Verify indicator starts as NO_SERVICE after init.
  otcrypto_cmvp_service_indicator_t ind = kOtcryptoCmvpApprovedService;
  CHECK_STATUS_OK(otcrypto_cmvp_service_indicator(&ind));
  CHECK(ind == kOtcryptoCmvpNoService, "Expected NO_SERVICE after init, got %s",
        cmvp_indicator_str(ind));

  run_hash_and_xof_checks(&kat_prev);
  run_symmetric_and_mac_checks(&kat_prev);
  run_kdf_and_drbg_checks(&kat_prev);
  run_asymmetric_checks(&kat_prev);

  LOG_INFO("Final kat_state=0x%08x",
           cmvp_state_cview(&g_crypto_state)->kat_state);
  LOG_INFO("Test: PASSED");
  return true;
}
