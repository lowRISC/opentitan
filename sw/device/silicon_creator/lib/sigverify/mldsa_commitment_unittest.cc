// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/sigverify/mldsa_commitment.h"

#include <cstring>

#include "gmock/gmock.h"
#include "gtest/gtest.h"
#include "sw/device/silicon_creator/lib/drivers/mock_hmac.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

namespace mldsa_commitment_unittest {
namespace {

using ::testing::_;
using ::testing::InSequence;
using ::testing::NotNull;

class MldsaCommitmentTest : public rom_test::RomTest {
 protected:
  rom_test::MockHmac hmac_;
};

TEST_F(MldsaCommitmentTest, ComputeOnlyHashesDomainAlgAndMldsaPk) {
  sigverify_mldsa87_key_t mldsa_pk = {};
  hmac_sha384_digest_t digest = {};
  uint32_t captured_alg_id = 0;

  {
    InSequence seq;
    EXPECT_CALL(hmac_, sha384_init());
    EXPECT_CALL(hmac_, sha384_update(kSigverifyAppkCommitmentDomain,
                                     kSigverifyCommitmentDomainBytes));
    EXPECT_CALL(hmac_, sha384_update(NotNull(), sizeof(uint32_t)))
        .WillOnce([&](const void *data, size_t) {
          memcpy(&captured_alg_id, data, sizeof(captured_alg_id));
        });
    EXPECT_CALL(hmac_,
                sha384_update_words(mldsa_pk.data, kSigverifyMldsa87PkWords));
    EXPECT_CALL(hmac_, sha384_process());
    EXPECT_CALL(hmac_, sha384_final(&digest));
  }

  EXPECT_EQ(sigverify_mldsa87_compute_commitment(
                kSigverifyAppkCommitmentDomain, kSigverifyMldsa87AlgOnly,
                &mldsa_pk, /*spx_pk=*/nullptr, &digest),
            kErrorOk);
  EXPECT_EQ(captured_alg_id, kSigverifyMldsa87AlgOnly);
}

TEST_F(MldsaCommitmentTest, ComputeHybridHashesDomainAlgMldsaAndSpxPk) {
  sigverify_mldsa87_key_t mldsa_pk = {};
  sigverify_spx_key_t spx_pk = {};
  hmac_sha384_digest_t digest = {};
  uint32_t captured_alg_id = 0;

  {
    InSequence seq;
    EXPECT_CALL(hmac_, sha384_init());
    EXPECT_CALL(hmac_, sha384_update(kSigverifyRootCommitmentDomain,
                                     kSigverifyCommitmentDomainBytes));
    EXPECT_CALL(hmac_, sha384_update(NotNull(), sizeof(uint32_t)))
        .WillOnce([&](const void *data, size_t) {
          memcpy(&captured_alg_id, data, sizeof(captured_alg_id));
        });
    EXPECT_CALL(hmac_,
                sha384_update_words(mldsa_pk.data, kSigverifyMldsa87PkWords));
    EXPECT_CALL(hmac_,
                sha384_update_words(spx_pk.data, kSigverifySpxKeyNumWords));
    EXPECT_CALL(hmac_, sha384_process());
    EXPECT_CALL(hmac_, sha384_final(&digest));
  }

  EXPECT_EQ(sigverify_mldsa87_compute_commitment(kSigverifyRootCommitmentDomain,
                                                 kSigverifyMldsa87AlgHybrid,
                                                 &mldsa_pk, &spx_pk, &digest),
            kErrorOk);
  EXPECT_EQ(captured_alg_id, kSigverifyMldsa87AlgHybrid);
}

TEST_F(MldsaCommitmentTest, RejectsInvalidArgsAndMismatchedSpxPresence) {
  sigverify_mldsa87_key_t mldsa_pk = {};
  sigverify_spx_key_t spx_pk = {};
  hmac_sha384_digest_t digest = {};

  // Null required arguments.
  EXPECT_EQ(sigverify_mldsa87_compute_commitment(
                nullptr, kSigverifyMldsa87AlgOnly, &mldsa_pk, nullptr, &digest),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(sigverify_mldsa87_compute_commitment(kSigverifyAppkCommitmentDomain,
                                                 kSigverifyMldsa87AlgOnly,
                                                 nullptr, nullptr, &digest),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(sigverify_mldsa87_compute_commitment(kSigverifyAppkCommitmentDomain,
                                                 kSigverifyMldsa87AlgOnly,
                                                 &mldsa_pk, nullptr, nullptr),
            kErrorSigverifyBadMldsaKey);

  // Stray SPX key on ML-DSA-only alg.
  EXPECT_EQ(sigverify_mldsa87_compute_commitment(kSigverifyAppkCommitmentDomain,
                                                 kSigverifyMldsa87AlgOnly,
                                                 &mldsa_pk, &spx_pk, &digest),
            kErrorSigverifyBadMldsaKey);

  // Missing SPX key on Hybrid alg.
  EXPECT_EQ(sigverify_mldsa87_compute_commitment(kSigverifyAppkCommitmentDomain,
                                                 kSigverifyMldsa87AlgHybrid,
                                                 &mldsa_pk, nullptr, &digest),
            kErrorSigverifyBadSpxKey);

  // Unknown algorithm identifier.
  EXPECT_EQ(sigverify_mldsa87_compute_commitment(kSigverifyAppkCommitmentDomain,
                                                 0xdeadbeefu, &mldsa_pk,
                                                 nullptr, &digest),
            kErrorSigverifyBadMldsaKey);
}

}  // namespace
}  // namespace mldsa_commitment_unittest
