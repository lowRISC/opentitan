// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/ownership/ownership_key.h"

#include <algorithm>
#include <array>
#include <cstring>
#include <vector>

#include "gtest/gtest.h"
#include "hw/top/dt/api.h"
#include "hw/top/dt/kmac.h"
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/mock_abs_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/mock_hmac.h"
#include "sw/device/silicon_creator/lib/drivers/mock_rram_ctrl.h"
#include "sw/device/silicon_creator/lib/ownership/owner_block.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/kmac_regs.h"  // Generated.

// There is no device library for the host, so define the device type here.
extern "C" const device_type_t kDeviceType = kDeviceFpgaCw340;

// Copies `num_words` words, which can belong to more than one array.
static std::vector<uint32_t> Words(const void *data, size_t num_words) {
  std::vector<uint32_t> words(num_words);
  std::memcpy(words.data(), data, num_words * sizeof(uint32_t));
  return words;
}

// Contents of the last buffer that was shredded, before and after the call.
static std::vector<uint32_t> shred_before, shred_after;

// The linker redirects the calls of `hardened_memshred()` to this wrapper.
extern "C" {
decltype(hardened_memshred) __real_hardened_memshred;
void __wrap_hardened_memshred(uint32_t *dest, size_t word_len) {
  shred_before = Words(dest, word_len);
  __real_hardened_memshred(dest, word_len);
  shred_after = Words(dest, word_len);
}
}

namespace ownership_key_unittest {
namespace {
using ::rom_test::ExpectRramInfoErase;
using ::rom_test::RramPerms;
using ::testing::_;
using ::testing::AnyOf;
using ::testing::AnyOfArray;
using ::testing::Assign;
using ::testing::Contains;
using ::testing::DoAll;
using ::testing::Each;
using ::testing::ElementsAreArray;
using ::testing::Not;
using ::testing::Return;
using ::testing::ReturnPointee;

constexpr size_t kSecretPageWords =
    sizeof(owner_secret_page_t) / sizeof(uint32_t);

// Values of every word of the secret page fields. All bytes of a word are equal
// since `ownership_secret_new()` reverses the bytes of the history.
constexpr uint32_t kPriorWord = 0x11111111;
constexpr uint32_t kNewHistoryWord = 0x22222222;
constexpr uint32_t kNewSecretWord = 0x33333333;

constexpr owner_keydata_t kPriorOwnerKey = {};

class OwnershipSecretNewTest : public rom_test::RomTest {
 protected:
  rom_test::MockHmac hmac_;
  rom_test::MockRramCtrl rram_ctrl_;

  // Buffer of `ownership_secret_new()` that holds the secret page.
  const void *buffer_ = nullptr;

  /**
   * Expects the hash of a secret page field and the prior owner key.
   *
   * @param prior Expected value of every word of the field.
   * @param result Value of every word of the digest.
   */
  void ExpectHash(uint32_t prior, uint32_t result) {
    EXPECT_CALL(hmac_, sha256_init());
    EXPECT_CALL(hmac_, sha256_update(_, sizeof(hmac_digest_t)))
        .WillOnce([=](const void *data, size_t) {
          EXPECT_THAT(Words(data, kHmacDigestNumWords), Each(prior));
        });
    EXPECT_CALL(hmac_,
                sha256_update(&kPriorOwnerKey, sizeof(kPriorOwnerKey.ecdsa)));
    EXPECT_CALL(hmac_, sha256_process());
    EXPECT_CALL(hmac_, sha256_final(_)).WillOnce([=](hmac_digest_t *digest) {
      std::fill_n(digest->digest, kHmacDigestNumWords, result);
    });
  }

  /**
   * Expects an update of the secret page.
   *
   * @param write_error Value to be returned by the write of the new secret.
   */
  void ExpectSecretNew(rom_error_t write_error) {
    const rram_ctrl_info_page_t *page = &kRramCtrlInfoPageOwnerSecret;

    EXPECT_CALL(rram_ctrl_, InfoPermsSet(page, RramPerms(kMultiBitBool4True,
                                                         kMultiBitBool4True)));
    EXPECT_CALL(rram_ctrl_, InfoRead(page, 0, kSecretPageWords, _))
        .WillOnce([this](auto, auto, auto, void *data) {
          buffer_ = data;
          std::vector<uint32_t> page(kSecretPageWords, kPriorWord);
          std::memcpy(data, page.data(), sizeof(owner_secret_page_t));
          return kErrorOk;
        });
    ExpectHash(kPriorWord, kNewHistoryWord);
    ExpectHash(kPriorWord, kNewSecretWord);
    ExpectRramInfoErase(rram_ctrl_, kRramCtrlInfoPageOwnerSecret);
    EXPECT_CALL(rram_ctrl_, InfoWrite(page, 0, kSecretPageWords, _))
        .WillOnce([=](auto, auto, auto, const void *data) {
          auto *secret = static_cast<const owner_secret_page_t *>(data);
          EXPECT_THAT(Words(&secret->owner_secret, kHmacDigestNumWords),
                      Each(kNewSecretWord));
          EXPECT_THAT(Words(&secret->owner_history, kHmacDigestNumWords),
                      Each(kNewHistoryWord));
          return write_error;
        });
    // This is the last call, so the secret has to be gone from the stack.
    EXPECT_CALL(rram_ctrl_, InfoPermsSet(page, RramPerms(kMultiBitBool4False,
                                                         kMultiBitBool4False)))
        .WillOnce([this](auto, auto) {
          EXPECT_THAT(Words(buffer_, kSecretPageWords),
                      Not(Contains(
                          AnyOf(kPriorWord, kNewHistoryWord, kNewSecretWord))));
        });
  }

  rom_error_t SecretNew() {
    return ownership_secret_new(kOwnershipKeyAlgEcdsaP256, &kPriorOwnerKey);
  }
};

TEST_F(OwnershipSecretNewTest, Success) {
  ExpectSecretNew(kErrorOk);
  EXPECT_EQ(SecretNew(), kErrorOk);
}

TEST_F(OwnershipSecretNewTest, WriteError) {
  ExpectSecretNew(kErrorRramCtrlInfoWrite);
  EXPECT_EQ(SecretNew(), kErrorRramCtrlInfoWrite);
}

// Seal that the KMAC block returns for every owner page.
constexpr std::array<uint32_t, 8> kSeal = {
    0x51000000, 0x51111111, 0x51222222, 0x51333333,
    0x51444444, 0x51555555, 0x51666666, 0x51777777,
};

class OwnershipSealCheckTest : public rom_test::RomTest {
 protected:
  rom_test::NiceMockAbsMmio mmio_;
  uint32_t kmac_base_ = dt_kmac_primary_reg_block(kDtKmac);
  uint32_t intr_state_ = 0;

  OwnershipSealCheckTest() {
    ON_CALL(mmio_, Read32(kmac_base_ + KMAC_STATUS_REG_OFFSET))
        .WillByDefault(Return(UINT32_MAX));
    ON_CALL(mmio_, Read32(kmac_base_ + KMAC_INTR_STATE_REG_OFFSET))
        .WillByDefault(ReturnPointee(&intr_state_));
    for (size_t i = 0; i < kSeal.size(); ++i) {
      ON_CALL(mmio_, Read32(SealWordAddr(i))).WillByDefault(Return(kSeal[i]));
    }
    std::copy(kSeal.begin(), kSeal.end(), owner_page[0].seal);
  }

  uint32_t SealWordAddr(size_t i) {
    return kmac_base_ + KMAC_STATE_REG_OFFSET + i * sizeof(uint32_t);
  }

  // Checks the seal of page 0. The computed seal has to be shredded, and the
  // seal in the page has to stay.
  void ExpectSealCheck(rom_error_t error) {
    std::vector<uint32_t> page_seal = Words(owner_page[0].seal, kSeal.size());
    shred_before.clear();
    EXPECT_EQ(ownership_seal_check(0), error);
    EXPECT_THAT(shred_before, ElementsAreArray(kSeal));
    EXPECT_THAT(shred_after, Each(Not(AnyOfArray(kSeal))));
    EXPECT_THAT(owner_page[0].seal, ElementsAreArray(page_seal));
  }
};

TEST_F(OwnershipSealCheckTest, Match) { ExpectSealCheck(kErrorOk); }

TEST_F(OwnershipSealCheckTest, Mismatch) {
  owner_page[0].seal[7] ^= 1;
  ExpectSealCheck(kErrorOwnershipInvalidInfoPage);
}

TEST_F(OwnershipSealCheckTest, KmacErrorAfterRead) {
  owner_page[0].seal[7] ^= 1;
  // The error shows up when the last word of the seal has been read.
  ON_CALL(mmio_, Read32(SealWordAddr(7)))
      .WillByDefault(
          DoAll(Assign(&intr_state_, 1u << KMAC_INTR_STATE_KMAC_ERR_BIT),
                Return(kSeal[7])));
  ExpectSealCheck(kErrorKmacInvalidStatus);
}

}  // namespace
}  // namespace ownership_key_unittest
