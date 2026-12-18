// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <cstddef>
#include <cstdint>
#include <cstring>

#include "gtest/gtest.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/ownership/datatypes.h"
#include "sw/device/silicon_creator/lib/ownership/owner_block.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

extern "C" {
rom_error_t owner_block_application_key_check(
    const owner_application_key_t *key);
}

namespace owner_app_key_unittest {
namespace {

class OwnerAppKeyTest : public rom_test::RomTest {};

hmac_sha384_digest_t MakeCommitment(uint32_t word0, uint32_t tail_seed) {
  hmac_sha384_digest_t c = {};
  c.digest[0] = word0;
  for (size_t i = 1; i < kHmacSha384DigestNumWords; ++i) {
    c.digest[i] = tail_seed + static_cast<uint32_t>(i);
  }
  return c;
}

owner_block_t MakeOwnerBlockWithMldsaKeys(size_t num_keys, uint32_t id_base) {
  owner_block_t block;
  memset(&block, 0x5a, sizeof(block));
  block.header.tag = kTlvTagOwner;
  block.header.length = sizeof(owner_block_t);
  block.header.version.major = 0;
  block.header.version.minor = 0;
  block.sram_exec_mode = kOwnerSramExecModeDisabledLocked;
  block.boot_svc_after_wakeup = kHardenedBoolFalse;

  size_t offset = 0;
  for (size_t i = 0; i < num_keys; ++i) {
    owner_application_key_t key = {};
    key.header.tag = kTlvTagApplicationKey;
    key.header.length = kTlvLenApplicationKeyMldsa87;
    key.key_alg = kOwnershipKeyAlgMldsa87Only;
    key.key_domain = kOwnerAppDomainProd;
    hmac_sha384_digest_t c =
        MakeCommitment(id_base + static_cast<uint32_t>(i),
                       0x10000u + static_cast<uint32_t>(i) * 16u);
    memcpy(key.data.commitment.digest, c.digest, sizeof(c.digest));
    memcpy(block.data + offset, &key, kTlvLenApplicationKeyMldsa87);
    offset += kTlvLenApplicationKeyMldsa87;
  }
  return block;
}

TEST_F(OwnerAppKeyTest, ExactLengthsAndTruncatedTlvCheck) {
  struct Case {
    ownership_key_alg_t alg;
    uint16_t len;
    rom_error_t expected;
  };
  const Case kCases[] = {
      {kOwnershipKeyAlgEcdsaP256, kTlvLenApplicationKeyEcdsa, kErrorOk},
      {kOwnershipKeyAlgHybridSpxPure, kTlvLenApplicationKeyHybrid, kErrorOk},
      {kOwnershipKeyAlgHybridSpxPrehash, kTlvLenApplicationKeyHybrid, kErrorOk},
      {kOwnershipKeyAlgMldsa87Only, kTlvLenApplicationKeyMldsa87, kErrorOk},
      {kOwnershipKeyAlgMldsa87Hybrid, kTlvLenApplicationKeyMldsa87, kErrorOk},
      // Truncated 8-byte APPK TLV must fail length check before reading
      // key_alg, even if bytes 8..11 contain an invalid algorithm value.
      {static_cast<ownership_key_alg_t>(0xdeadbeefu), 8,
       kErrorOwnershipInvalidTagLength},
      {kOwnershipKeyAlgMldsa87Only, offsetof(owner_application_key_t, data) - 4,
       kErrorOwnershipInvalidTagLength},
      // Wrong lengths for valid algorithms.
      {kOwnershipKeyAlgEcdsaP256, sizeof(owner_application_key_t),
       kErrorOwnershipInvalidTagLength},
      {kOwnershipKeyAlgMldsa87Only, kTlvLenApplicationKeyEcdsa,
       kErrorOwnershipInvalidTagLength},
      {kOwnershipKeyAlgMldsa87Hybrid, kTlvLenApplicationKeyHybrid,
       kErrorOwnershipInvalidTagLength},
      {kOwnershipKeyAlgMldsa87Hybrid, kTlvLenApplicationKeyEcdsa,
       kErrorOwnershipInvalidTagLength},
      // Unsupported algorithms.
      {kOwnershipKeyAlgSpxPure, sizeof(owner_application_key_t),
       kErrorOwnershipInvalidAlgorithm},
      {kOwnershipKeyAlgSpxPrehash, sizeof(owner_application_key_t),
       kErrorOwnershipInvalidAlgorithm},
  };

  for (const auto &tc : kCases) {
    owner_application_key_t key = {};
    key.header.tag = kTlvTagApplicationKey;
    key.header.length = tc.len;
    key.key_alg = tc.alg;
    EXPECT_EQ(owner_block_application_key_check(&key), tc.expected)
        << "alg=" << tc.alg << " len=" << tc.len;
  }
}

TEST_F(OwnerAppKeyTest, ParseRejectsTruncated8ByteAppkBeforeReadingKeyAlg) {
  owner_block_t block;
  memset(&block, 0xff, sizeof(block));
  block.header.tag = kTlvTagOwner;
  block.header.length = sizeof(owner_block_t);
  block.header.version.major = 0;

  // Place an 8-byte truncated APPK TLV followed by non-FourCC bytes and verify
  // owner_block_parse returns kErrorOwnershipInvalidTagLength rather than
  // reading past the TLV into bytes 8..11 and returning InvalidAlgorithm.
  tlv_header_t trunc = {};
  trunc.tag = kTlvTagApplicationKey;
  trunc.length = 8;
  memcpy(block.data, &trunc, sizeof(trunc));
  uint32_t garbage = 0x12345678u;
  memcpy(block.data + 8, &garbage, sizeof(garbage));

  owner_config_t config = {};
  owner_application_keyring_t keyring = {};
  EXPECT_EQ(owner_block_parse(&block, kHardenedBoolTrue, &config, &keyring),
            kErrorOwnershipInvalidTagLength);
}

TEST_F(OwnerAppKeyTest, KeyringMergesTwoPagesAndFindsMldsaByFullCommitment) {
  owner_block_t page0 = MakeOwnerBlockWithMldsaKeys(/*num_keys=*/10, 0x1000u);
  owner_block_t page1 = MakeOwnerBlockWithMldsaKeys(/*num_keys=*/10, 0x2000u);

  // Add two hybrid keys sharing the same word-0 prefix (0x33334444u) but
  // different trailing commitment words, plus a same-word-0 ML-DSA-only key.
  size_t page1_offset = 10 * kTlvLenApplicationKeyMldsa87;
  hmac_sha384_digest_t hybrid_c0 = MakeCommitment(0x33334444u, 0xaaaa0000u);
  hmac_sha384_digest_t hybrid_c1 = MakeCommitment(0x33334444u, 0xbbbb0000u);

  owner_application_key_t hybrid0 = {};
  hybrid0.header.tag = kTlvTagApplicationKey;
  hybrid0.header.length = kTlvLenApplicationKeyMldsa87;
  hybrid0.key_alg = kOwnershipKeyAlgMldsa87Hybrid;
  hybrid0.key_domain = kOwnerAppDomainDev;
  memcpy(hybrid0.data.commitment.digest, hybrid_c0.digest,
         sizeof(hybrid_c0.digest));
  memcpy(page1.data + page1_offset, &hybrid0, kTlvLenApplicationKeyMldsa87);
  page1_offset += kTlvLenApplicationKeyMldsa87;

  owner_application_key_t hybrid1 = {};
  hybrid1.header.tag = kTlvTagApplicationKey;
  hybrid1.header.length = kTlvLenApplicationKeyMldsa87;
  hybrid1.key_alg = kOwnershipKeyAlgMldsa87Hybrid;
  hybrid1.key_domain = kOwnerAppDomainProd;
  memcpy(hybrid1.data.commitment.digest, hybrid_c1.digest,
         sizeof(hybrid_c1.digest));
  memcpy(page1.data + page1_offset, &hybrid1, kTlvLenApplicationKeyMldsa87);

  owner_config_t config = {};
  owner_application_keyring_t keyring = {};
  EXPECT_EQ(owner_block_parse(&page0, kHardenedBoolFalse, &config, &keyring),
            kErrorOk);
  EXPECT_EQ(keyring.length, 10u);
  EXPECT_EQ(owner_block_parse(&page1, kHardenedBoolFalse, &config, &keyring),
            kErrorOk);
  EXPECT_EQ(keyring.length, 22u);

  // Legacy 32-bit lookup must skip ML-DSA entries.
  size_t idx = 0;
  EXPECT_EQ(owner_keyring_find_key(&keyring, 0x1005u, &idx),
            kErrorOwnershipKeyNotFound);
  EXPECT_EQ(owner_keyring_find_key(&keyring, 0x33334444u, &idx),
            kErrorOwnershipKeyNotFound);

  // Full 48-byte commitment lookup finds ML-DSA-only entries across both pages.
  hmac_sha384_digest_t c5 = MakeCommitment(0x1005u, 0x10000u + 5u * 16u);
  EXPECT_EQ(owner_keyring_find_mldsa_key(&keyring, kOwnershipKeyAlgMldsa87Only,
                                         &c5, &idx),
            kErrorOk);
  EXPECT_EQ(idx, 5u);
  EXPECT_EQ(keyring.key[idx]->key_alg, kOwnershipKeyAlgMldsa87Only);

  hmac_sha384_digest_t c19 = MakeCommitment(0x2009u, 0x10000u + 9u * 16u);
  EXPECT_EQ(owner_keyring_find_mldsa_key(&keyring, kOwnershipKeyAlgMldsa87Only,
                                         &c19, &idx),
            kErrorOk);
  EXPECT_EQ(idx, 19u);

  // Colliding word-0 prefix is disambiguated across all 48 bytes.
  EXPECT_EQ(owner_keyring_find_mldsa_key(
                &keyring, kOwnershipKeyAlgMldsa87Hybrid, &hybrid_c0, &idx),
            kErrorOk);
  EXPECT_EQ(idx, 20u);
  EXPECT_EQ(keyring.key[idx]->key_alg, kOwnershipKeyAlgMldsa87Hybrid);

  EXPECT_EQ(owner_keyring_find_mldsa_key(
                &keyring, kOwnershipKeyAlgMldsa87Hybrid, &hybrid_c1, &idx),
            kErrorOk);
  EXPECT_EQ(idx, 21u);

  // Single-bit flip in the last word of the commitment must fail.
  hmac_sha384_digest_t flipped = hybrid_c1;
  flipped.digest[kHmacSha384DigestNumWords - 1] ^= 0x1u;
  EXPECT_EQ(owner_keyring_find_mldsa_key(
                &keyring, kOwnershipKeyAlgMldsa87Hybrid, &flipped, &idx),
            kErrorOwnershipKeyNotFound);

  // Same commitment queried with wrong algorithm must not match.
  EXPECT_EQ(owner_keyring_find_mldsa_key(&keyring, kOwnershipKeyAlgMldsa87Only,
                                         &hybrid_c0, &idx),
            kErrorOwnershipKeyNotFound);

  // Non-ML-DSA algorithm is rejected.
  EXPECT_EQ(owner_keyring_find_mldsa_key(&keyring, kOwnershipKeyAlgEcdsaP256,
                                         &hybrid_c0, &idx),
            kErrorOwnershipInvalidAlgorithm);
}

TEST_F(OwnerAppKeyTest, KeyringRejectsOverflowPast32Keys) {
  owner_block_t full_page =
      MakeOwnerBlockWithMldsaKeys(/*num_keys=*/16, 0x4000u);
  owner_block_t extra_page =
      MakeOwnerBlockWithMldsaKeys(/*num_keys=*/1, 0x5000u);

  owner_config_t config = {};
  owner_application_keyring_t keyring = {};
  EXPECT_EQ(
      owner_block_parse(&full_page, kHardenedBoolFalse, &config, &keyring),
      kErrorOk);
  EXPECT_EQ(
      owner_block_parse(&full_page, kHardenedBoolFalse, &config, &keyring),
      kErrorOk);
  EXPECT_EQ(keyring.length, 32u);
  EXPECT_EQ(
      owner_block_parse(&extra_page, kHardenedBoolFalse, &config, &keyring),
      kErrorOwnershipInvalidTagLength);
}

}  // namespace
}  // namespace owner_app_key_unittest
