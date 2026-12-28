// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <algorithm>
#include <cstdint>
#include <functional>
#include <set>
#include <vector>

#include "gtest/gtest.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/base/status.h"
#include "sw/device/lib/crypto/drivers/entropy.h"
#include "sw/device/lib/dif/dif_lc_ctrl.h"
#include "sw/device/lib/dif/dif_otp_ctrl.h"
#include "sw/device/lib/testing/json/provisioning_data.h"
#include "sw/device/silicon_creator/lib/attestation.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"

extern "C" {
#include "sw/device/lib/testing/lc_ctrl_testutils.h"
#include "sw/device/lib/testing/nvm_testutils.h"
#include "sw/device/lib/testing/otp_ctrl_testutils.h"
#include "sw/device/silicon_creator/manuf/lib/nvm_info_field.h"
#include "sw/device/silicon_creator/manuf/lib/personalize.h"
}

namespace {

/** State of the fake drivers below. */
struct Fakes {
  // The words of an info page. Blank words read as all ones.
  std::vector<uint32_t> page = std::vector<uint32_t>(64, UINT32_MAX);
  // The OTP partition under test. The ones before it are locked.
  dif_otp_ctrl_partition_t partition = kDifOtpCtrlPartitionSecret2;
  // The words in RAM that hold a secret.
  std::set<const uint32_t *> secrets;
  // Number of NVM and OTP operations so far, and the one that fails.
  int num_ops = 0;
  int failing_op = 0;
  // Whether info pages return wrong data.
  bool wrong_readback = false;

  void AddSecret(const uint32_t *data, size_t len) {
    for (size_t i = 0; i < len; ++i) {
      secrets.insert(&data[i]);
    }
  }

  status_t Operation() {
    return ++num_ops == failing_op ? INTERNAL() : OK_STATUS();
  }
};

Fakes fakes;

}  // namespace

extern "C" {

const nvm_page_perms_t kPageReadWrite = {};
const nvm_page_cfg_t kPageScrambleCfg = {};

void hardened_memshred(uint32_t *dest, size_t word_len) {
  for (size_t i = 0; i < word_len; ++i) {
    fakes.secrets.erase(&dest[i]);
  }
}

status_t entropy_complex_init(hardened_bool_t) { return OK_STATUS(); }

status_t entropy_csrng_instantiate(hardened_bool_t,
                                   const entropy_seed_material_t *) {
  return OK_STATUS();
}

status_t entropy_csrng_reseed(hardened_bool_t,
                              const entropy_seed_material_t *) {
  return OK_STATUS();
}

status_t entropy_csrng_generate(const entropy_seed_material_t *, uint32_t *buf,
                                size_t len, hardened_bool_t) {
  static uint32_t next_word = 1;
  std::generate_n(buf, len, [] { return next_word++; });
  fakes.AddSecret(buf, len);
  return OK_STATUS();
}

status_t entropy_csrng_uninstantiate(void) { return OK_STATUS(); }

status_t nvm_testutils_info_page_setup(nvm_info_page_t, nvm_page_perms_t,
                                       nvm_page_cfg_t) {
  return fakes.Operation();
}

status_t nvm_testutils_write_info_page(nvm_info_page_t, uint32_t byte_offset,
                                       const uint32_t *data, size_t word_count,
                                       bool, bool readback) {
  // The real function logs the data if its readback finds a mismatch.
  EXPECT_FALSE(readback);
  std::copy_n(data, word_count,
              fakes.page.begin() + byte_offset / sizeof(uint32_t));
  return fakes.Operation();
}

status_t nvm_testutils_read_info_page(nvm_info_page_t, uint32_t byte_offset,
                                      uint32_t *data, size_t word_count) {
  std::copy_n(fakes.page.begin() + byte_offset / sizeof(uint32_t), word_count,
              data);
  if (fakes.wrong_readback && word_count != 0) {
    data[0] ^= 1;
  }
  fakes.AddSecret(data, word_count);
  return fakes.Operation();
}

status_t lc_ctrl_testutils_operational_state_check(const dif_lc_ctrl_t *) {
  return OK_STATUS();
}

dif_result_t dif_otp_ctrl_is_digest_computed(const dif_otp_ctrl_t *,
                                             dif_otp_ctrl_partition_t partition,
                                             bool *is_computed) {
  *is_computed = partition < fakes.partition;
  return kDifOk;
}

status_t otp_ctrl_testutils_dai_read32(const dif_otp_ctrl_t *,
                                       dif_otp_ctrl_partition_t, uint32_t,
                                       uint32_t *result) {
  // DIS_RV_DM_LATE_DEBUG must read as true.
  *result = kMultiBitBool8True * 0x01010101u;
  return fakes.Operation();
}

status_t otp_ctrl_testutils_dai_write64(const dif_otp_ctrl_t *,
                                        dif_otp_ctrl_partition_t, uint32_t,
                                        const uint64_t *, size_t) {
  return fakes.Operation();
}

status_t otp_ctrl_testutils_lock_partition(const dif_otp_ctrl_t *,
                                           dif_otp_ctrl_partition_t, uint64_t) {
  return fakes.Operation();
}

}  // extern "C"

namespace personalize_unittest {
namespace {

TEST(PersonalizeTest, SeedLength) {
  fakes = Fakes();
  EXPECT_TRUE(status_ok(manuf_personalize_nvm_asymm_key_seed(
      kNvmInfoFieldUdsAttestationKeySeed, /*len=*/8)));
  EXPECT_EQ(std::count(fakes.page.begin(), fakes.page.end(), UINT32_MAX),
            64 - 8);
}

TEST(PersonalizeTest, SeedTooLong) {
  fakes = Fakes();
  EXPECT_FALSE(status_ok(manuf_personalize_nvm_asymm_key_seed(
      kNvmInfoFieldUdsAttestationKeySeed, kAttestationSeedWords + 1)));
  EXPECT_EQ(std::count(fakes.page.begin(), fakes.page.end(), UINT32_MAX), 64);
}

/**
 * Checks that every tracked secret word is passed to `hardened_memshred()`, on
 * success and when any one NVM or OTP test utility returns an error. Errors of
 * the entropy source and of the digest check are not covered.
 */
void ExpectNoSecretLeft(dif_otp_ctrl_partition_t partition,
                        std::function<status_t()> personalize) {
  for (int failing_op = 1;; ++failing_op) {
    fakes = Fakes();
    fakes.partition = partition;
    fakes.failing_op = failing_op;
    bool ok = status_ok(personalize());
    EXPECT_TRUE(fakes.secrets.empty()) << "failing operation: " << failing_op;
    // Stop after the first run in which no operation failed.
    if (fakes.num_ops < failing_op) {
      EXPECT_TRUE(ok);
      break;
    }
    EXPECT_FALSE(ok);
  }
}

TEST(PersonalizeTest, AttestationSeedCleared) {
  ExpectNoSecretLeft(kDifOtpCtrlPartitionSecret2, [] {
    return manuf_personalize_nvm_asymm_key_seed(
        kNvmInfoFieldUdsAttestationKeySeed, kAttestationSeedWords);
  });
}

TEST(PersonalizeTest, WrongReadback) {
  fakes = Fakes();
  fakes.wrong_readback = true;
  EXPECT_FALSE(status_ok(manuf_personalize_nvm_asymm_key_seed(
      kNvmInfoFieldUdsAttestationKeySeed, kAttestationSeedWords)));
  EXPECT_TRUE(fakes.secrets.empty());

  // The first secret here is a key manager seed.
  lc_token_hash_t token_hash = {};
  EXPECT_FALSE(status_ok(manuf_personalize_device_secrets(
      /*lc_ctrl=*/nullptr, /*otp_ctrl=*/nullptr, &token_hash)));
  EXPECT_TRUE(fakes.secrets.empty());
}

TEST(PersonalizeTest, Secret1Cleared) {
  ExpectNoSecretLeft(kDifOtpCtrlPartitionSecret1, [] {
    return manuf_personalize_device_secret1(/*lc_ctrl=*/nullptr,
                                            /*otp_ctrl=*/nullptr);
  });
}

TEST(PersonalizeTest, DeviceSecretsCleared) {
  ExpectNoSecretLeft(kDifOtpCtrlPartitionSecret2, [] {
    lc_token_hash_t token_hash = {};
    return manuf_personalize_device_secrets(/*lc_ctrl=*/nullptr,
                                            /*otp_ctrl=*/nullptr, &token_hash);
  });
}

}  // namespace
}  // namespace personalize_unittest
