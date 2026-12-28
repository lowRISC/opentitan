// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <algorithm>
#include <cstdint>
#include <vector>

#include "gtest/gtest.h"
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
};

Fakes fakes;

}  // namespace

extern "C" {

const nvm_page_perms_t kPageReadWrite = {};
const nvm_page_cfg_t kPageScrambleCfg = {};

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
  std::fill_n(buf, len, 0x12345678);
  return OK_STATUS();
}

status_t entropy_csrng_uninstantiate(void) { return OK_STATUS(); }

status_t nvm_testutils_info_page_setup(nvm_info_page_t, nvm_page_perms_t,
                                       nvm_page_cfg_t) {
  return OK_STATUS();
}

status_t nvm_testutils_write_info_page(nvm_info_page_t, uint32_t byte_offset,
                                       const uint32_t *data, size_t word_count,
                                       bool, bool) {
  std::copy_n(data, word_count,
              fakes.page.begin() + byte_offset / sizeof(uint32_t));
  return OK_STATUS();
}

status_t nvm_testutils_read_info_page(nvm_info_page_t, uint32_t byte_offset,
                                      uint32_t *data, size_t word_count) {
  std::copy_n(fakes.page.begin() + byte_offset / sizeof(uint32_t), word_count,
              data);
  return OK_STATUS();
}

status_t lc_ctrl_testutils_operational_state_check(const dif_lc_ctrl_t *) {
  return OK_STATUS();
}

dif_result_t dif_otp_ctrl_is_digest_computed(const dif_otp_ctrl_t *,
                                             dif_otp_ctrl_partition_t,
                                             bool *is_computed) {
  *is_computed = true;
  return kDifOk;
}

status_t otp_ctrl_testutils_dai_read32(const dif_otp_ctrl_t *,
                                       dif_otp_ctrl_partition_t, uint32_t,
                                       uint32_t *) {
  return OK_STATUS();
}

status_t otp_ctrl_testutils_dai_write64(const dif_otp_ctrl_t *,
                                        dif_otp_ctrl_partition_t, uint32_t,
                                        const uint64_t *, size_t) {
  return OK_STATUS();
}

status_t otp_ctrl_testutils_lock_partition(const dif_otp_ctrl_t *,
                                           dif_otp_ctrl_partition_t, uint64_t) {
  return OK_STATUS();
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

}  // namespace
}  // namespace personalize_unittest
