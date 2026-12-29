// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/cert/dice_storage_rram.h"

#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <vector>

#include "gmock/gmock.h"
#include "gtest/gtest.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/silicon_creator/lib/drivers/mock_hmac.h"
#include "sw/device/silicon_creator/lib/drivers/mock_rram_ctrl.h"
#include "sw/device/silicon_creator/lib/drivers/rram_ctrl.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

namespace dice_storage_rram_unittest {
namespace {

using ::testing::_;
using ::testing::Each;
using ::testing::Invoke;

// Simple deterministic 48-byte digest over (data, len) for unit testing.
void FakeSha384(const void *data, size_t len, hmac_sha384_digest_t *digest) {
  const auto *bytes = static_cast<const uint8_t *>(data);
  for (uint32_t w = 0; w < kHmacSha384DigestNumWords; ++w) {
    uint32_t acc = 0x811c9dc5u ^ (w * 0x9e3779b9u) ^ static_cast<uint32_t>(len);
    for (size_t i = 0; i < len; ++i) {
      acc ^= bytes[i];
      acc *= 0x01000193u;
      acc = (acc << 7) | (acc >> 25);
    }
    digest->digest[w] = acc;
  }
}

class DiceStorageRramTest : public rom_test::RomTest {
 protected:
  static constexpr uint32_t kRegionABaseByte =
      kRramCtrlEmulPageBaseA * RRAM_CTRL_PARAM_BYTES_PER_PAGE;
  static constexpr uint32_t kRegionASizeBytes =
      kRramCtrlReservedPageCount * RRAM_CTRL_PARAM_BYTES_PER_PAGE;
  static constexpr uint32_t kGranuleBytes = 16;

  DiceStorageRramTest() {
    mem_.fill(0xff);
    written_.fill(false);

    ON_CALL(hmac_, sha384(_, _, _)).WillByDefault(Invoke(FakeSha384));
    ON_CALL(rram_, DataRead(_, _, _))
        .WillByDefault(Invoke(this, &DiceStorageRramTest::FakeDataRead));
    ON_CALL(rram_, DataReadZerosOnReadError(_, _, _))
        .WillByDefault(
            Invoke(this, &DiceStorageRramTest::FakeDataReadZerosOnReadError));
    ON_CALL(rram_, DataWrite(_, _, _))
        .WillByDefault(Invoke(this, &DiceStorageRramTest::FakeDataWrite));
  }

  rom_error_t FakeDataReadImpl(uint32_t addr, uint32_t word_count, void *data,
                               bool zero_on_blank) {
    if (word_count == 0) {
      return kErrorOk;
    }
    if (addr < kRegionABaseByte) {
      ADD_FAILURE() << "Read addr below EmulRegionA: " << addr;
      return kErrorRramCtrlDataRead;
    }
    uint32_t rel = addr - kRegionABaseByte;
    uint32_t byte_count = word_count * sizeof(uint32_t);
    if (rel > kRegionASizeBytes || byte_count > kRegionASizeBytes - rel) {
      ADD_FAILURE() << "Read range out of EmulRegionA bounds: rel=" << rel
                    << " bytes=" << byte_count;
      return kErrorRramCtrlDataRead;
    }

    // Simulate blank-RRAM reliability RD_ERR whenever any granule in the read
    // range has never been written.
    uint32_t first_g = rel / kGranuleBytes;
    uint32_t last_g = (rel + byte_count - 1) / kGranuleBytes;
    for (uint32_t g = first_g; g <= last_g; ++g) {
      if (!written_[g]) {
        if (zero_on_blank) {
          std::memset(data, 0, byte_count);
          return kErrorOk;
        }
        return kErrorRramCtrlDataRead;
      }
    }
    std::memcpy(data, &mem_[rel], byte_count);
    return kErrorOk;
  }

  rom_error_t FakeDataRead(uint32_t addr, uint32_t word_count, void *data) {
    return FakeDataReadImpl(addr, word_count, data, /*zero_on_blank=*/false);
  }

  rom_error_t FakeDataReadZerosOnReadError(uint32_t addr, uint32_t word_count,
                                           void *data) {
    return FakeDataReadImpl(addr, word_count, data, /*zero_on_blank=*/true);
  }

  rom_error_t FakeDataWrite(uint32_t addr, uint32_t word_count,
                            const void *data) {
    if (word_count == 0) {
      return kErrorOk;
    }
    if (addr < kRegionABaseByte) {
      ADD_FAILURE() << "Write addr below EmulRegionA: " << addr;
      return kErrorRramCtrlDataWrite;
    }
    uint32_t rel = addr - kRegionABaseByte;
    uint32_t byte_count = word_count * sizeof(uint32_t);
    if (rel > kRegionASizeBytes || byte_count > kRegionASizeBytes - rel) {
      ADD_FAILURE() << "Write range out of EmulRegionA bounds: rel=" << rel
                    << " bytes=" << byte_count;
      return kErrorRramCtrlDataWrite;
    }
    // Verify 16-byte granule alignment so rram_ctrl stays on write_aligned().
    EXPECT_EQ(addr % kGranuleBytes, 0u);
    EXPECT_EQ(byte_count % kGranuleBytes, 0u);

    write_addrs_.push_back(addr);
    memcpy(&mem_[rel], data, byte_count);
    uint32_t first_g = rel / kGranuleBytes;
    uint32_t last_g = (rel + byte_count - 1) / kGranuleBytes;
    for (uint32_t g = first_g; g <= last_g; ++g) {
      written_[g] = true;
    }
    return kErrorOk;
  }

  static std::vector<uint8_t> MakeFakeDerCert(size_t total_len, uint8_t seed) {
    EXPECT_GE(total_len, 260u);
    std::vector<uint8_t> der(total_len, 0);
    uint16_t body_len = static_cast<uint16_t>(total_len - 4);
    der[0] = 0x30;
    der[1] = 0x82;
    der[2] = static_cast<uint8_t>(body_len >> 8);
    der[3] = static_cast<uint8_t>(body_len & 0xff);
    for (size_t i = 4; i < total_len; ++i) {
      der[i] = static_cast<uint8_t>((i * 37 + seed) & 0xff);
    }
    return der;
  }

  testing::NiceMock<rom_test::internal::MockHmac> hmac_;
  rom_test::NiceMockRramCtrl rram_;
  std::array<uint8_t, kRegionASizeBytes> mem_;
  std::array<bool, kRegionASizeBytes / kGranuleBytes> written_;
  std::vector<uint32_t> write_addrs_;
};

TEST_F(DiceStorageRramTest, EmulRegionALayoutAndUdsTopAnchoring) {
  EXPECT_EQ(kRramCtrlInfoPageCreatorReserved0.page_id,
            kRramCtrlEmulPageBaseA + 0);
  EXPECT_EQ(kRramCtrlInfoPageCreatorReserved0.num_pages, 4u);

  EXPECT_EQ(kRramCtrlInfoPageDiceMetaCdi0.page_id, kRramCtrlEmulPageBaseA + 4);
  EXPECT_EQ(kRramCtrlInfoPageDiceMetaCdi0.num_pages, 1u);

  EXPECT_EQ(kRramCtrlInfoPageDiceMetaCdi1.page_id, kRramCtrlEmulPageBaseA + 5);
  EXPECT_EQ(kRramCtrlInfoPageDiceMetaCdi1.num_pages, 1u);

  EXPECT_EQ(kRramCtrlInfoPageDiceMldsaCdi0.page_id, kRramCtrlEmulPageBaseA + 8);
  EXPECT_EQ(kRramCtrlInfoPageDiceMldsaCdi0.num_pages, 16u);

  EXPECT_EQ(kRramCtrlInfoPageDiceMldsaCdi1.page_id,
            kRramCtrlEmulPageBaseA + 24);
  EXPECT_EQ(kRramCtrlInfoPageDiceMldsaCdi1.num_pages, 16u);

  // UDS is top-anchored at EndA and spans 16 pages (8 KiB), leaving Pages
  // 40..47 (4 KiB) unallocated.
  EXPECT_EQ(kRramCtrlInfoPageDiceMldsaUds.page_id, kRramCtrlEmulPageEndA - 16);
  EXPECT_EQ(kRramCtrlInfoPageDiceMldsaUds.num_pages, 16u);
  EXPECT_GE(kRramCtrlInfoPageDiceMldsaUds.page_id,
            kRramCtrlInfoPageDiceMldsaCdi1.page_id +
                kRramCtrlInfoPageDiceMldsaCdi1.num_pages);
}

TEST_F(DiceStorageRramTest, BlankPageReturnsCacheMissAndZerosKeyId) {
  alignas(4) uint8_t scratch[kDiceStorageMaxCertBytes];
  cert_key_id_t key_id;
  std::memset(&key_id, 0xaa, sizeof(key_id));
  hardened_bool_t valid = kHardenedBoolTrue;

  EXPECT_EQ(dice_storage_rram_check(kDiceStorageStageCdi0, scratch,
                                    sizeof(scratch), &key_id, &valid),
            kErrorOk);
  EXPECT_EQ(valid, kHardenedBoolFalse);
  EXPECT_THAT(key_id, Each(0u));
}

TEST_F(DiceStorageRramTest, ReadErrorIsNotTreatedAsBlankPage) {
  alignas(4) uint8_t scratch[kDiceStorageMaxCertBytes];
  cert_key_id_t key_id;
  hardened_bool_t valid = kHardenedBoolTrue;

  EXPECT_CALL(rram_, DataReadZerosOnReadError(_, _, _))
      .WillOnce(Invoke(
          [](uint32_t, uint32_t, void *) { return kErrorRramCtrlDataRead; }));

  EXPECT_EQ(dice_storage_rram_check(kDiceStorageStageCdi0, scratch,
                                    sizeof(scratch), &key_id, &valid),
            kErrorRramCtrlDataRead);
  EXPECT_EQ(valid, kHardenedBoolFalse);
}

TEST_F(DiceStorageRramTest, WritePadsTo16BytesWritesCertBeforeMetaAndVerifies) {
  // Non-16-byte-multiple length (7654 % 16 == 6) matching ML-DSA-87 CDI_0.
  constexpr size_t kCertLen = 7654;
  auto der = MakeFakeDerCert(kCertLen, /*seed=*/0x11);
  alignas(16) uint8_t buf[kDiceStorageMaxCertBytes];
  memset(buf, 0xcc, sizeof(buf));
  memcpy(buf, der.data(), kCertLen);

  cert_key_id_t expected_key_id;
  for (size_t i = 0; i < sizeof(expected_key_id); ++i) {
    expected_key_id[i] = static_cast<uint8_t>(0x30 + i);
  }

  EXPECT_EQ(dice_storage_rram_write(kDiceStorageStageCdi0, &expected_key_id,
                                    buf, sizeof(buf), kCertLen),
            kErrorOk);

  // Verify cert slot was written before metadata page.
  ASSERT_EQ(write_addrs_.size(), 2u);
  EXPECT_EQ(write_addrs_[0], kRramCtrlInfoPageDiceMldsaCdi0.page_id *
                                 RRAM_CTRL_PARAM_BYTES_PER_PAGE);
  EXPECT_EQ(write_addrs_[1], kRramCtrlInfoPageDiceMetaCdi0.page_id *
                                 RRAM_CTRL_PARAM_BYTES_PER_PAGE);

  // Verify trailing padding bytes (7654..7664) were zeroed on RRAM.
  uint32_t cdi0_rel =
      (kRramCtrlInfoPageDiceMldsaCdi0.page_id - kRramCtrlEmulPageBaseA) *
      RRAM_CTRL_PARAM_BYTES_PER_PAGE;
  for (size_t i = kCertLen; i < 7664; ++i) {
    EXPECT_EQ(mem_[cdi0_rel + i], 0u) << "at offset " << i;
  }
  // Verify unwritten trailing pages beyond 7664 stay blank and check still
  // succeeds without reading past ceil(cert_len / 4) words.
  EXPECT_FALSE(written_[(cdi0_rel + 7664) / kGranuleBytes]);

  alignas(4) uint8_t scratch[kDiceStorageMaxCertBytes];
  cert_key_id_t read_key_id;
  hardened_bool_t valid = kHardenedBoolFalse;
  EXPECT_EQ(dice_storage_rram_check(kDiceStorageStageCdi0, scratch,
                                    sizeof(scratch), &read_key_id, &valid),
            kErrorOk);
  EXPECT_EQ(valid, kHardenedBoolTrue);
  EXPECT_EQ(memcmp(read_key_id, expected_key_id, sizeof(expected_key_id)), 0);
  EXPECT_EQ(memcmp(scratch, der.data(), kCertLen), 0);
}

TEST_F(DiceStorageRramTest, TornCdi1WriteDoesNotAffectCdi0) {
  // Commit a valid CDI_0 first.
  constexpr size_t kCdi0Len = 7654;
  auto cdi0_der = MakeFakeDerCert(kCdi0Len, /*seed=*/0x22);
  alignas(16) uint8_t buf[kDiceStorageMaxCertBytes];
  memcpy(buf, cdi0_der.data(), kCdi0Len);
  cert_key_id_t cdi0_key_id;
  memset(&cdi0_key_id, 0x55, sizeof(cdi0_key_id));
  ASSERT_EQ(dice_storage_rram_write(kDiceStorageStageCdi0, &cdi0_key_id, buf,
                                    sizeof(buf), kCdi0Len),
            kErrorOk);

  // Simulate a torn/corrupted CDI_1 write whose read-back fails verification.
  constexpr size_t kCdi1Len = 7752;
  auto cdi1_der = MakeFakeDerCert(kCdi1Len, /*seed=*/0x33);
  memcpy(buf, cdi1_der.data(), kCdi1Len);
  cert_key_id_t cdi1_key_id;
  memset(&cdi1_key_id, 0x77, sizeof(cdi1_key_id));

  uint32_t cdi1_addr =
      kRramCtrlInfoPageDiceMldsaCdi1.page_id * RRAM_CTRL_PARAM_BYTES_PER_PAGE;
  EXPECT_CALL(rram_, DataWrite(cdi1_addr, _, _))
      .WillOnce(Invoke([this](uint32_t addr, uint32_t wc, const void *data) {
        rom_error_t err = FakeDataWrite(addr, wc, data);
        // Flip one byte in RRAM to simulate a torn/corrupted CDI_1 write.
        mem_[addr - kRegionABaseByte + 100] ^= 0x01;
        return err;
      }));

  EXPECT_EQ(dice_storage_rram_write(kDiceStorageStageCdi1, &cdi1_key_id, buf,
                                    sizeof(buf), kCdi1Len),
            kErrorDiceCertSlotCorrupted);

  // CDI_1 check must report invalid, while CDI_0 remains intact and valid.
  alignas(4) uint8_t scratch[kDiceStorageMaxCertBytes];
  cert_key_id_t out_key_id;
  hardened_bool_t valid = kHardenedBoolTrue;
  EXPECT_EQ(dice_storage_rram_check(kDiceStorageStageCdi1, scratch,
                                    sizeof(scratch), &out_key_id, &valid),
            kErrorOk);
  EXPECT_EQ(valid, kHardenedBoolFalse);

  EXPECT_EQ(dice_storage_rram_check(kDiceStorageStageCdi0, scratch,
                                    sizeof(scratch), &out_key_id, &valid),
            kErrorOk);
  EXPECT_EQ(valid, kHardenedBoolTrue);
  EXPECT_EQ(memcmp(out_key_id, cdi0_key_id, sizeof(cdi0_key_id)), 0);
}

TEST_F(DiceStorageRramTest, CorruptedCertDetected) {
  constexpr size_t kCertLen = 7752;
  auto der = MakeFakeDerCert(kCertLen, /*seed=*/0x44);
  alignas(16) uint8_t buf[kDiceStorageMaxCertBytes];
  memcpy(buf, der.data(), kCertLen);
  cert_key_id_t key_id;
  memset(&key_id, 0x99, sizeof(key_id));
  ASSERT_EQ(dice_storage_rram_write(kDiceStorageStageCdi1, &key_id, buf,
                                    sizeof(buf), kCertLen),
            kErrorOk);

  // Flip a byte in the stored certificate payload.
  uint32_t cert_rel =
      (kRramCtrlInfoPageDiceMldsaCdi1.page_id - kRramCtrlEmulPageBaseA) *
      RRAM_CTRL_PARAM_BYTES_PER_PAGE;
  mem_[cert_rel + 256] ^= 0x80;

  alignas(4) uint8_t scratch[kDiceStorageMaxCertBytes];
  cert_key_id_t out_key_id;
  hardened_bool_t valid = kHardenedBoolTrue;
  EXPECT_EQ(dice_storage_rram_check(kDiceStorageStageCdi1, scratch,
                                    sizeof(scratch), &out_key_id, &valid),
            kErrorOk);
  EXPECT_EQ(valid, kHardenedBoolFalse);
}

TEST_F(DiceStorageRramTest, CorruptedMetadataDetected) {
  constexpr size_t kCertLen = 7752;
  auto der = MakeFakeDerCert(kCertLen, /*seed=*/0x45);
  alignas(16) uint8_t buf[kDiceStorageMaxCertBytes];
  memcpy(buf, der.data(), kCertLen);
  cert_key_id_t key_id;
  memset(&key_id, 0x99, sizeof(key_id));
  ASSERT_EQ(dice_storage_rram_write(kDiceStorageStageCdi1, &key_id, buf,
                                    sizeof(buf), kCertLen),
            kErrorOk);

  // Flip a bit in metadata key_id so meta_sha384 no longer matches.
  uint32_t meta_rel =
      (kRramCtrlInfoPageDiceMetaCdi1.page_id - kRramCtrlEmulPageBaseA) *
      RRAM_CTRL_PARAM_BYTES_PER_PAGE;
  mem_[meta_rel + offsetof(dice_stage_meta_t, key_id)] ^= 0x01;

  alignas(4) uint8_t scratch[kDiceStorageMaxCertBytes];
  cert_key_id_t out_key_id;
  hardened_bool_t valid = kHardenedBoolTrue;
  EXPECT_EQ(dice_storage_rram_check(kDiceStorageStageCdi1, scratch,
                                    sizeof(scratch), &out_key_id, &valid),
            kErrorOk);
  EXPECT_EQ(valid, kHardenedBoolFalse);
}

TEST_F(DiceStorageRramTest, WriteDetectsMetadataReadbackCorruption) {
  constexpr size_t kCertLen = 7654;
  auto der = MakeFakeDerCert(kCertLen, /*seed=*/0x51);
  alignas(16) uint8_t buf[kDiceStorageMaxCertBytes];
  memcpy(buf, der.data(), kCertLen);
  cert_key_id_t key_id;
  memset(&key_id, 0x42, sizeof(key_id));

  uint32_t cert_addr =
      kRramCtrlInfoPageDiceMldsaCdi0.page_id * RRAM_CTRL_PARAM_BYTES_PER_PAGE;
  uint32_t meta_addr =
      kRramCtrlInfoPageDiceMetaCdi0.page_id * RRAM_CTRL_PARAM_BYTES_PER_PAGE;
  EXPECT_CALL(rram_, DataWrite(cert_addr, _, _))
      .WillOnce(Invoke([this](uint32_t addr, uint32_t wc, const void *data) {
        return FakeDataWrite(addr, wc, data);
      }));
  EXPECT_CALL(rram_, DataWrite(meta_addr, _, _))
      .WillOnce(Invoke([this](uint32_t addr, uint32_t wc, const void *data) {
        rom_error_t err = FakeDataWrite(addr, wc, data);
        mem_[addr - kRegionABaseByte + offsetof(dice_stage_meta_t, key_id)] ^=
            0x01;
        return err;
      }));

  EXPECT_EQ(dice_storage_rram_write(kDiceStorageStageCdi0, &key_id, buf,
                                    sizeof(buf), kCertLen),
            kErrorDiceMetaCorrupted);
}

TEST_F(DiceStorageRramTest, WriteRejectsInvalidInputsAndBadAsn1Header) {
  constexpr size_t kCertLen = 7654;
  auto der = MakeFakeDerCert(kCertLen, /*seed=*/0x61);
  alignas(16) uint8_t buf[kDiceStorageMaxCertBytes + 4];
  memcpy(buf, der.data(), kCertLen);
  cert_key_id_t key_id;
  memset(&key_id, 0x12, sizeof(key_id));

  // Misaligned buffer rejected.
  EXPECT_EQ(dice_storage_rram_write(kDiceStorageStageCdi0, &key_id, buf + 1,
                                    kDiceStorageMaxCertBytes, kCertLen),
            kErrorDiceInternal);
  // Capacity smaller than 16-byte padded length rejected.
  EXPECT_EQ(dice_storage_rram_write(kDiceStorageStageCdi0, &key_id, buf,
                                    kCertLen, kCertLen),
            kErrorDiceInternal);
  // Oversized certificate rejected.
  EXPECT_EQ(dice_storage_rram_write(kDiceStorageStageCdi0, &key_id, buf,
                                    sizeof(buf), kDiceStorageMaxCertBytes + 1),
            kErrorDiceInternal);

  // Corrupted ASN.1 SEQUENCE tag rejected before touching RRAM.
  buf[0] = 0x31;
  EXPECT_EQ(dice_storage_rram_write(kDiceStorageStageCdi0, &key_id, buf,
                                    kDiceStorageMaxCertBytes, kCertLen),
            kErrorDiceCertSlotCorrupted);
  EXPECT_TRUE(write_addrs_.empty());
}

TEST_F(DiceStorageRramTest, CheckRejectsNonZeroMetadataPadAndReserved) {
  constexpr size_t kCertLen = 7654;
  auto der = MakeFakeDerCert(kCertLen, /*seed=*/0x71);
  alignas(16) uint8_t buf[kDiceStorageMaxCertBytes];
  memcpy(buf, der.data(), kCertLen);
  cert_key_id_t key_id;
  memset(&key_id, 0x34, sizeof(key_id));
  ASSERT_EQ(dice_storage_rram_write(kDiceStorageStageCdi0, &key_id, buf,
                                    sizeof(buf), kCertLen),
            kErrorOk);

  uint32_t meta_rel =
      (kRramCtrlInfoPageDiceMetaCdi0.page_id - kRramCtrlEmulPageBaseA) *
      RRAM_CTRL_PARAM_BYTES_PER_PAGE;
  dice_stage_meta_t forged;
  memcpy(&forged, &mem_[meta_rel], sizeof(forged));
  // Set non-zero padding byte AND recompute meta_sha384 to verify pad check.
  forged.pad[3] = 0x01;
  FakeSha384(&forged, offsetof(dice_stage_meta_t, meta_sha384),
             &forged.meta_sha384);
  memcpy(&mem_[meta_rel], &forged, sizeof(forged));

  alignas(4) uint8_t scratch[kDiceStorageMaxCertBytes];
  cert_key_id_t out_key_id;
  hardened_bool_t valid = kHardenedBoolTrue;
  EXPECT_EQ(dice_storage_rram_check(kDiceStorageStageCdi0, scratch,
                                    sizeof(scratch), &out_key_id, &valid),
            kErrorOk);
  EXPECT_EQ(valid, kHardenedBoolFalse);

  // Clear pad, set non-zero reserved field with valid meta_sha384.
  forged.pad[3] = 0;
  forged.reserved = 1;
  FakeSha384(&forged, offsetof(dice_stage_meta_t, meta_sha384),
             &forged.meta_sha384);
  memcpy(&mem_[meta_rel], &forged, sizeof(forged));
  valid = kHardenedBoolTrue;
  EXPECT_EQ(dice_storage_rram_check(kDiceStorageStageCdi0, scratch,
                                    sizeof(scratch), &out_key_id, &valid),
            kErrorOk);
  EXPECT_EQ(valid, kHardenedBoolFalse);
}

TEST_F(DiceStorageRramTest, CheckRejectsAsn1HeaderLengthMismatch) {
  constexpr size_t kCertLen = 7654;
  auto der = MakeFakeDerCert(kCertLen, /*seed=*/0x81);
  alignas(16) uint8_t buf[kDiceStorageMaxCertBytes];
  memcpy(buf, der.data(), kCertLen);
  cert_key_id_t key_id;
  memset(&key_id, 0x56, sizeof(key_id));
  ASSERT_EQ(dice_storage_rram_write(kDiceStorageStageCdi0, &key_id, buf,
                                    sizeof(buf), kCertLen),
            kErrorOk);

  // Alter stored ASN.1 outer length by -1 and re-sign metadata hashes so only
  // the ASN.1 header length check catches the mismatch.
  uint32_t cert_rel =
      (kRramCtrlInfoPageDiceMldsaCdi0.page_id - kRramCtrlEmulPageBaseA) *
      RRAM_CTRL_PARAM_BYTES_PER_PAGE;
  mem_[cert_rel + 3] -= 1;

  uint32_t meta_rel =
      (kRramCtrlInfoPageDiceMetaCdi0.page_id - kRramCtrlEmulPageBaseA) *
      RRAM_CTRL_PARAM_BYTES_PER_PAGE;
  dice_stage_meta_t forged;
  memcpy(&forged, &mem_[meta_rel], sizeof(forged));
  FakeSha384(&mem_[cert_rel], kCertLen, &forged.cert_sha384);
  FakeSha384(&forged, offsetof(dice_stage_meta_t, meta_sha384),
             &forged.meta_sha384);
  memcpy(&mem_[meta_rel], &forged, sizeof(forged));

  alignas(4) uint8_t scratch[kDiceStorageMaxCertBytes];
  cert_key_id_t out_key_id;
  hardened_bool_t valid = kHardenedBoolTrue;
  EXPECT_EQ(dice_storage_rram_check(kDiceStorageStageCdi0, scratch,
                                    sizeof(scratch), &out_key_id, &valid),
            kErrorOk);
  EXPECT_EQ(valid, kHardenedBoolFalse);
}

}  // namespace
}  // namespace dice_storage_rram_unittest
