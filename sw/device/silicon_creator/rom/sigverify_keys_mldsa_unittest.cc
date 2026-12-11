// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom/sigverify_keys_mldsa.h"

#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>

#include "gmock/gmock.h"
#include "gtest/gtest.h"
#include "hw/top/dt/kmac.h"
#include "sw/device/lib/base/mock_abs_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/drivers/mock_hmac.h"
#include "sw/device/silicon_creator/lib/drivers/mock_otp.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_commitment.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_key.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_verify.h"
#include "sw/device/silicon_creator/rom/mock_sigverify_otp_keys.h"
#include "sw/device/silicon_creator/rom/sigverify_key_types.h"
#include "sw/device/silicon_creator/rom/sigverify_otp_keys.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/kmac_regs.h"
#include "hw/top/otp_ctrl_regs.h"

namespace sigverify_keys_mldsa_unittest {
namespace {
using ::testing::_;
using ::testing::AllOf;
using ::testing::DoAll;
using ::testing::Field;
using ::testing::InSequence;
using ::testing::NotNull;
using ::testing::Return;
using ::testing::SetArgPointee;

class SigverifyKeysMldsaTest : public rom_test::RomTest {
 protected:
  static sigverify_mldsa87_key_t MakeDistinctKey(uint32_t seed) {
    sigverify_mldsa87_key_t key{};
    for (size_t i = 0; i < kSigverifyMldsa87PkWords; ++i) {
      key.data[i] = seed ^ (static_cast<uint32_t>(i) * 0x9e3779b9u);
    }
    return key;
  }

  static sigverify_spx_key_t MakeDistinctSpxKey(uint32_t seed) {
    sigverify_spx_key_t key{};
    for (size_t i = 0; i < kSigverifySpxKeyNumWords; ++i) {
      key.data[i] = seed ^ (static_cast<uint32_t>(i) * 0x517cc1b7u);
    }
    return key;
  }

  void ExpectKmacPoll(uint32_t flag) {
    EXPECT_ABS_READ32(kmac_base_ + KMAC_INTR_STATE_REG_OFFSET, 0);
    EXPECT_ABS_READ32(kmac_base_ + KMAC_STATUS_REG_OFFSET, 1u << flag);
  }

  void ExpectComputeCommitment(uint32_t expected_alg_id,
                               const sigverify_mldsa87_key_t &mldsa_key,
                               const sigverify_spx_key_t *spx_key,
                               const hmac_sha384_digest_t &digest) {
    EXPECT_CALL(hmac_, sha384_init());
    EXPECT_CALL(hmac_, sha384_update(kSigverifyRootCommitmentDomain,
                                     kSigverifyCommitmentDomainBytes));
    EXPECT_CALL(hmac_, sha384_update(NotNull(), sizeof(uint32_t)))
        .WillOnce([expected_alg_id](const void *data, size_t) {
          uint32_t alg = 0;
          std::memcpy(&alg, data, sizeof(alg));
          EXPECT_EQ(alg, expected_alg_id);
        });
    EXPECT_CALL(hmac_,
                sha384_update_words(mldsa_key.data, kSigverifyMldsa87PkWords));
    if (spx_key != nullptr) {
      EXPECT_CALL(hmac_,
                  sha384_update_words(spx_key->data, kSigverifySpxKeyNumWords));
    }
    EXPECT_CALL(hmac_, sha384_process());
    EXPECT_CALL(hmac_, sha384_final(NotNull()))
        .WillOnce(SetArgPointee<0>(digest));
  }

  void ExpectComputeTr(const sigverify_mldsa87_key_t &key,
                       const std::array<uint32_t, kMldsa87TrWords> &tr) {
    // kmac_shake256_configure()
    ExpectKmacPoll(KMAC_STATUS_SHA3_IDLE_BIT);
    EXPECT_CALL(
        abs_mmio_,
        Write32Shadowed(kmac_base_ + KMAC_ENTROPY_CFG_SHADOWED_REG_OFFSET, _));
    EXPECT_CALL(abs_mmio_,
                Write32Shadowed(kmac_base_ + KMAC_CFG_SHADOWED_REG_OFFSET, _));
    ExpectKmacPoll(KMAC_STATUS_ENTROPY_READY_BIT);
    // kmac_shake256_start()
    ExpectKmacPoll(KMAC_STATUS_SHA3_IDLE_BIT);
    EXPECT_ABS_WRITE32(kmac_base_ + KMAC_CMD_REG_OFFSET,
                       KMAC_CMD_CMD_VALUE_START << KMAC_CMD_CMD_OFFSET);
    ExpectKmacPoll(KMAC_STATUS_SHA3_ABSORB_BIT);
    // kmac_shake256_absorb_words(pk)
    for (size_t i = 0; i < kSigverifyMldsa87PkWords; ++i) {
      EXPECT_ABS_WRITE32(kmac_base_ + KMAC_MSG_FIFO_REG_OFFSET, key.data[i]);
    }
    // kmac_shake256_squeeze_start()
    EXPECT_ABS_WRITE32(kmac_base_ + KMAC_CMD_REG_OFFSET,
                       KMAC_CMD_CMD_VALUE_PROCESS << KMAC_CMD_CMD_OFFSET);
    // kmac_shake256_squeeze_end(tr)
    ExpectKmacPoll(KMAC_STATUS_SHA3_SQUEEZE_BIT);
    for (size_t i = 0; i < kMldsa87TrWords; ++i) {
      EXPECT_ABS_READ32(kmac_base_ + KMAC_STATE_REG_OFFSET + i * 4, tr[i]);
      EXPECT_ABS_READ32(kmac_base_ + KMAC_STATE_REG_OFFSET +
                            KMAC_STATE_SIZE_BYTES / 2 + i * 4,
                        0);
    }
    ExpectKmacPoll(KMAC_STATUS_SHA3_SQUEEZE_BIT);
    EXPECT_ABS_WRITE32(kmac_base_ + KMAC_CMD_REG_OFFSET,
                       KMAC_CMD_CMD_VALUE_DONE << KMAC_CMD_CMD_OFFSET);
  }

  uint32_t kmac_base_ = dt_kmac_primary_reg_block(kDtKmac);
  rom_test::MockAbsMmio abs_mmio_;
  rom_test::MockHmac hmac_;
  rom_test::MockOtp otp_;
  rom_test::MockSigverifyOtpKeys otp_keys_;
};

TEST_F(SigverifyKeysMldsaTest, MldsaOnlySuccessRebuildsSecondShare) {
  sigverify_otp_key_ctx_t ctx{};
  sigverify_mldsa87_key_t manifest_key = MakeDistinctKey(0x5a5a0000u);

  hmac_sha384_digest_t expected_commit{};
  for (size_t i = 0; i < kHmacSha384DigestNumWords; ++i) {
    expected_commit.digest[i] = 0xabcd0000u + static_cast<uint32_t>(i);
  }
  std::array<uint32_t, kMldsa87TrWords> expected_tr{};
  for (size_t i = 0; i < kMldsa87TrWords; ++i) {
    expected_tr[i] = 0x12340000u + static_cast<uint32_t>(i);
  }

  ctx.keys.keys[4].entry.key_type = kSigverifyKeyTypeProdMldsaOnly;
  std::memcpy(ctx.keys.keys[4].entry.key.digest, expected_commit.digest,
              sizeof(ctx.keys.keys[4].entry.key.digest));
  ctx.states.keys[4] = kSigVerifyKeyAuthStateProvisioned;

  {
    InSequence seq;
    ExpectComputeCommitment(kSigverifyMldsa87AlgOnly, manifest_key, nullptr,
                            expected_commit);
    EXPECT_CALL(
        otp_keys_,
        OtpKeysGet(
            AllOf(
                Field(&sigverify_otp_keys_get_params_t::key_id,
                      expected_commit.digest[0]),
                Field(&sigverify_otp_keys_get_params_t::lc_state, kLcStateProd),
                Field(&sigverify_otp_keys_get_params_t::expected_alg_id,
                      kSigverifyMldsa87AlgOnly),
                Field(&sigverify_otp_keys_get_params_t::key_array,
                      &ctx.keys.keys[0].key_header),
                Field(&sigverify_otp_keys_get_params_t::key_cnt,
                      kSigVerifyOtpKeysCount),
                Field(&sigverify_otp_keys_get_params_t::key_size,
                      sizeof(sigverify_rom_mldsa_key_t)),
                Field(&sigverify_otp_keys_get_params_t::key_states,
                      &ctx.states.keys[0]),
                Field(&sigverify_otp_keys_get_params_t::extra_digest_offset,
                      offsetof(sigverify_rom_mldsa_key_t, entry.key.digest)),
                Field(&sigverify_otp_keys_get_params_t::extra_digest_words,
                      kSigverifyMldsa87KeyDigestWords),
                testing::Truly([&](const sigverify_otp_keys_get_params_t &p) {
                  return p.extra_digest != nullptr &&
                         std::memcmp(p.extra_digest, expected_commit.digest,
                                     sizeof(expected_commit.digest)) == 0;
                })),
            _))
        .WillOnce(DoAll(SetArgPointee<1>(&ctx.keys.keys[4].key_header),
                        Return(kErrorOk)));
    EXPECT_CALL(otp_,
                read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_SIGVERIFY_SPX_EN_OFFSET))
        .WillOnce(Return(kSigverifyMldsaOnlyAllowGate));
    ExpectComputeTr(manifest_key, expected_tr);
  }

  uint32_t tr[kMldsa87TrWords] = {};
  const sigverify_rom_mldsa_key_t *res_key = nullptr;
  uint32_t second_share = 0;
  EXPECT_EQ(sigverify_mldsa_key_get(&ctx, &manifest_key, nullptr, kLcStateProd,
                                    tr, &res_key, &second_share),
            kErrorOk);
  EXPECT_EQ(res_key, &ctx.keys.keys[4]);
  EXPECT_EQ(second_share, kSigverifySpxSuccess);
  EXPECT_THAT(tr, testing::ElementsAreArray(expected_tr));
}

TEST_F(SigverifyKeysMldsaTest,
       MldsaOnlyTestUnlockedExceptionSkipsOtpAllowGateRead) {
  sigverify_otp_key_ctx_t ctx{};
  sigverify_mldsa87_key_t manifest_key = MakeDistinctKey(0x33330000u);
  hmac_sha384_digest_t expected_commit{};
  expected_commit.digest[0] = 0x77770001u;
  std::array<uint32_t, kMldsa87TrWords> expected_tr{};
  expected_tr[0] = 0x99990001u;

  ctx.keys.keys[0].entry.key_type = kSigverifyKeyTypeTestMldsaOnly;
  std::memcpy(ctx.keys.keys[0].entry.key.digest, expected_commit.digest,
              sizeof(ctx.keys.keys[0].entry.key.digest));
  ctx.states.keys[0] = kSigVerifyKeyAuthStateProvisioned;

  {
    InSequence seq;
    ExpectComputeCommitment(kSigverifyMldsa87AlgOnly, manifest_key, nullptr,
                            expected_commit);
    EXPECT_CALL(otp_keys_, OtpKeysGet(_, _))
        .WillOnce(DoAll(SetArgPointee<1>(&ctx.keys.keys[0].key_header),
                        Return(kErrorOk)));
    // StrictMock otp_ ensures NO read of CREATOR_SW_CFG_SIGVERIFY_SPX_EN.
    ExpectComputeTr(manifest_key, expected_tr);
  }

  uint32_t tr[kMldsa87TrWords] = {};
  const sigverify_rom_mldsa_key_t *res_key = nullptr;
  uint32_t second_share = 0;
  EXPECT_EQ(sigverify_mldsa_key_get(&ctx, &manifest_key, nullptr, kLcStateTest,
                                    tr, &res_key, &second_share),
            kErrorOk);
  EXPECT_EQ(res_key, &ctx.keys.keys[0]);
  EXPECT_EQ(second_share, kSigverifySpxSuccess);
}

TEST_F(SigverifyKeysMldsaTest, MldsaOnlyGateBlankRejected) {
  for (const auto &[slot_idx, key_type, lc_state] :
       std::array<std::tuple<size_t, sigverify_key_type_t, lifecycle_state_t>,
                  3>{
           std::make_tuple(4u, kSigverifyKeyTypeProdMldsaOnly, kLcStateProd),
           std::make_tuple(2u, kSigverifyKeyTypeDevMldsaOnly, kLcStateTest),
           std::make_tuple(0u, kSigverifyKeyTypeTestMldsaOnly, kLcStateRma),
       }) {
    sigverify_otp_key_ctx_t ctx{};
    sigverify_mldsa87_key_t manifest_key = MakeDistinctKey(0x44440000u);
    hmac_sha384_digest_t expected_commit{};
    expected_commit.digest[0] = 0x88880001u;

    ctx.keys.keys[slot_idx].entry.key_type = key_type;
    std::memcpy(ctx.keys.keys[slot_idx].entry.key.digest,
                expected_commit.digest,
                sizeof(ctx.keys.keys[slot_idx].entry.key.digest));
    ctx.states.keys[slot_idx] = kSigVerifyKeyAuthStateProvisioned;

    {
      InSequence seq;
      ExpectComputeCommitment(kSigverifyMldsa87AlgOnly, manifest_key, nullptr,
                              expected_commit);
      EXPECT_CALL(otp_keys_, OtpKeysGet(_, _))
          .WillOnce(DoAll(SetArgPointee<1>(&ctx.keys.keys[slot_idx].key_header),
                          Return(kErrorOk)));
      EXPECT_CALL(otp_,
                  read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_SIGVERIFY_SPX_EN_OFFSET))
          .WillOnce(Return(0u));
    }

    uint32_t tr[kMldsa87TrWords] = {};
    const sigverify_rom_mldsa_key_t *res_key = &ctx.keys.keys[slot_idx];
    uint32_t second_share = 0xdeadbeefu;
    EXPECT_EQ(sigverify_mldsa_key_get(&ctx, &manifest_key, nullptr, lc_state,
                                      tr, &res_key, &second_share),
              kErrorSigverifyBadMldsaKey);
    EXPECT_EQ(res_key, nullptr);
    EXPECT_EQ(second_share, 0u);
  }
}

TEST_F(SigverifyKeysMldsaTest, HybridSuccessReturnsZeroSecondShare) {
  sigverify_otp_key_ctx_t ctx{};
  sigverify_mldsa87_key_t manifest_key = MakeDistinctKey(0x66660000u);
  sigverify_spx_key_t spx_key = MakeDistinctSpxKey(0x77770000u);
  hmac_sha384_digest_t expected_commit{};
  for (size_t i = 0; i < kHmacSha384DigestNumWords; ++i) {
    expected_commit.digest[i] = 0xbeef0000u + static_cast<uint32_t>(i);
  }
  std::array<uint32_t, kMldsa87TrWords> expected_tr{};
  for (size_t i = 0; i < kMldsa87TrWords; ++i) {
    expected_tr[i] = 0x56780000u + static_cast<uint32_t>(i);
  }

  ctx.keys.keys[6].entry.key_type = kSigverifyKeyTypeProdHybrid;
  std::memcpy(ctx.keys.keys[6].entry.key.digest, expected_commit.digest,
              sizeof(ctx.keys.keys[6].entry.key.digest));
  ctx.states.keys[6] = kSigVerifyKeyAuthStateProvisioned;

  {
    InSequence seq;
    ExpectComputeCommitment(kSigverifyMldsa87AlgHybrid, manifest_key, &spx_key,
                            expected_commit);
    EXPECT_CALL(
        otp_keys_,
        OtpKeysGet(
            AllOf(Field(&sigverify_otp_keys_get_params_t::expected_alg_id,
                        kSigverifyMldsa87AlgHybrid),
                  Field(&sigverify_otp_keys_get_params_t::key_id,
                        expected_commit.digest[0])),
            _))
        .WillOnce(DoAll(SetArgPointee<1>(&ctx.keys.keys[6].key_header),
                        Return(kErrorOk)));
    ExpectComputeTr(manifest_key, expected_tr);
  }

  uint32_t tr[kMldsa87TrWords] = {};
  const sigverify_rom_mldsa_key_t *res_key = nullptr;
  uint32_t second_share = 0xdeadbeefu;
  EXPECT_EQ(sigverify_mldsa_key_get(&ctx, &manifest_key, &spx_key, kLcStateProd,
                                    tr, &res_key, &second_share),
            kErrorOk);
  EXPECT_EQ(res_key, &ctx.keys.keys[6]);
  EXPECT_EQ(second_share, 0u);
  EXPECT_THAT(tr, testing::ElementsAreArray(expected_tr));
}

TEST_F(SigverifyKeysMldsaTest, SeparateRevocationCheckRejectsRevokedSlot) {
  sigverify_otp_key_ctx_t ctx{};
  sigverify_mldsa87_key_t manifest_key = MakeDistinctKey(0x5a5a0000u);
  hmac_sha384_digest_t expected_commit{};
  expected_commit.digest[0] = 0xabcd0000u;

  ctx.keys.keys[4].entry.key_type = kSigverifyKeyTypeProdMldsaOnly;
  std::memcpy(ctx.keys.keys[4].entry.key.digest, expected_commit.digest,
              sizeof(ctx.keys.keys[4].entry.key.digest));
  ctx.states.keys[4] = kSigVerifyKeyAuthStateRevoked;

  ExpectComputeCommitment(kSigverifyMldsa87AlgOnly, manifest_key, nullptr,
                          expected_commit);
  EXPECT_CALL(otp_keys_, OtpKeysGet(_, _))
      .WillOnce(DoAll(SetArgPointee<1>(&ctx.keys.keys[4].key_header),
                      Return(kErrorOk)));

  uint32_t tr[kMldsa87TrWords] = {};
  const sigverify_rom_mldsa_key_t *res_key = &ctx.keys.keys[4];
  uint32_t second_share = 0xdeadbeefu;
  EXPECT_EQ(sigverify_mldsa_key_get(&ctx, &manifest_key, nullptr, kLcStateProd,
                                    tr, &res_key, &second_share),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(res_key, nullptr);
  EXPECT_EQ(second_share, 0u);
}

TEST_F(SigverifyKeysMldsaTest, ModeMismatchOnReturnedSlotRejected) {
  sigverify_otp_key_ctx_t ctx{};
  sigverify_mldsa87_key_t manifest_key = MakeDistinctKey(0x5a5a0000u);
  sigverify_spx_key_t spx_key = MakeDistinctSpxKey(0x11110000u);
  hmac_sha384_digest_t expected_commit{};
  expected_commit.digest[0] = 0xabcd0000u;

  // Case 1: ML-DSA-only request matched against Hybrid slot key_type.
  ctx.keys.keys[6].entry.key_type = kSigverifyKeyTypeProdHybrid;
  std::memcpy(ctx.keys.keys[6].entry.key.digest, expected_commit.digest,
              sizeof(ctx.keys.keys[6].entry.key.digest));
  ctx.states.keys[6] = kSigVerifyKeyAuthStateProvisioned;

  ExpectComputeCommitment(kSigverifyMldsa87AlgOnly, manifest_key, nullptr,
                          expected_commit);
  EXPECT_CALL(otp_keys_, OtpKeysGet(_, _))
      .WillOnce(DoAll(SetArgPointee<1>(&ctx.keys.keys[6].key_header),
                      Return(kErrorOk)));

  uint32_t tr[kMldsa87TrWords] = {};
  const sigverify_rom_mldsa_key_t *res_key = nullptr;
  uint32_t second_share = 0xdeadbeefu;
  EXPECT_EQ(sigverify_mldsa_key_get(&ctx, &manifest_key, nullptr, kLcStateProd,
                                    tr, &res_key, &second_share),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(res_key, nullptr);
  EXPECT_EQ(second_share, 0u);

  // Case 2: Hybrid request matched against ML-DSA-only slot key_type.
  ctx.keys.keys[4].entry.key_type = kSigverifyKeyTypeProdMldsaOnly;
  std::memcpy(ctx.keys.keys[4].entry.key.digest, expected_commit.digest,
              sizeof(ctx.keys.keys[4].entry.key.digest));
  ctx.states.keys[4] = kSigVerifyKeyAuthStateProvisioned;

  ExpectComputeCommitment(kSigverifyMldsa87AlgHybrid, manifest_key, &spx_key,
                          expected_commit);
  EXPECT_CALL(otp_keys_, OtpKeysGet(_, _))
      .WillOnce(DoAll(SetArgPointee<1>(&ctx.keys.keys[4].key_header),
                      Return(kErrorOk)));

  second_share = 0xdeadbeefu;
  EXPECT_EQ(sigverify_mldsa_key_get(&ctx, &manifest_key, &spx_key, kLcStateProd,
                                    tr, &res_key, &second_share),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(res_key, nullptr);
  EXPECT_EQ(second_share, 0u);
}

TEST_F(SigverifyKeysMldsaTest, NullArgumentsRejected) {
  sigverify_otp_key_ctx_t ctx{};
  sigverify_mldsa87_key_t manifest_key{};
  uint32_t tr[kMldsa87TrWords] = {};
  sigverify_rom_mldsa_key_t sentinel{};
  const sigverify_rom_mldsa_key_t *res_key = &sentinel;
  uint32_t second_share = 0xdeadbeefu;

  EXPECT_EQ(sigverify_mldsa_key_get(nullptr, &manifest_key, nullptr,
                                    kLcStateProd, tr, &res_key, &second_share),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(res_key, nullptr);
  EXPECT_EQ(second_share, 0u);

  res_key = &sentinel;
  second_share = 0xdeadbeefu;
  EXPECT_EQ(sigverify_mldsa_key_get(&ctx, nullptr, nullptr, kLcStateProd, tr,
                                    &res_key, &second_share),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(res_key, nullptr);
  EXPECT_EQ(second_share, 0u);

  res_key = &sentinel;
  second_share = 0xdeadbeefu;
  EXPECT_EQ(sigverify_mldsa_key_get(&ctx, &manifest_key, nullptr, kLcStateProd,
                                    nullptr, &res_key, &second_share),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(res_key, nullptr);
  EXPECT_EQ(second_share, 0u);

  second_share = 0xdeadbeefu;
  EXPECT_EQ(sigverify_mldsa_key_get(&ctx, &manifest_key, nullptr, kLcStateProd,
                                    tr, nullptr, &second_share),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(second_share, 0u);

  res_key = &sentinel;
  EXPECT_EQ(sigverify_mldsa_key_get(&ctx, &manifest_key, nullptr, kLcStateProd,
                                    tr, &res_key, nullptr),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(res_key, nullptr);
}

TEST_F(SigverifyKeysMldsaTest, ComputeTrFailed) {
  sigverify_otp_key_ctx_t ctx{};
  sigverify_mldsa87_key_t manifest_key = MakeDistinctKey(0x5a5a0000u);

  hmac_sha384_digest_t expected_commit{};
  for (size_t i = 0; i < kHmacSha384DigestNumWords; ++i) {
    expected_commit.digest[i] = 0xabcd0000u + static_cast<uint32_t>(i);
  }
  ctx.keys.keys[4].entry.key_type = kSigverifyKeyTypeProdMldsaOnly;
  std::memcpy(ctx.keys.keys[4].entry.key.digest, expected_commit.digest,
              sizeof(ctx.keys.keys[4].entry.key.digest));
  ctx.states.keys[4] = kSigVerifyKeyAuthStateProvisioned;

  {
    InSequence seq;
    ExpectComputeCommitment(kSigverifyMldsa87AlgOnly, manifest_key, nullptr,
                            expected_commit);
    EXPECT_CALL(otp_keys_,
                OtpKeysGet(Field(&sigverify_otp_keys_get_params_t::key_id,
                                 expected_commit.digest[0]),
                           _))
        .WillOnce(DoAll(SetArgPointee<1>(&ctx.keys.keys[4].key_header),
                        Return(kErrorOk)));
    EXPECT_CALL(otp_,
                read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_SIGVERIFY_SPX_EN_OFFSET))
        .WillOnce(Return(kSigverifyMldsaOnlyAllowGate));
    // Trigger a KMAC error while polling IDLE in kmac_shake256_configure().
    EXPECT_ABS_READ32(kmac_base_ + KMAC_INTR_STATE_REG_OFFSET,
                      1u << KMAC_INTR_STATE_KMAC_ERR_BIT);
    EXPECT_ABS_READ32(kmac_base_ + KMAC_STATUS_REG_OFFSET,
                      1u << KMAC_STATUS_SHA3_IDLE_BIT);
  }

  uint32_t tr[kMldsa87TrWords] = {};
  const sigverify_rom_mldsa_key_t *res_key = &ctx.keys.keys[4];
  uint32_t second_share = 0xdeadbeefu;
  EXPECT_EQ(sigverify_mldsa_key_get(&ctx, &manifest_key, nullptr, kLcStateProd,
                                    tr, &res_key, &second_share),
            kErrorKmacInvalidStatus);
  EXPECT_EQ(res_key, nullptr);
  EXPECT_EQ(second_share, 0u);
}

TEST_F(SigverifyKeysMldsaTest, OtpLookupFailed) {
  sigverify_otp_key_ctx_t ctx{};
  sigverify_mldsa87_key_t manifest_key = MakeDistinctKey(0xa5a50000u);

  hmac_sha384_digest_t expected_commit{};
  expected_commit.digest[0] = 0x73eaee41;

  ExpectComputeCommitment(kSigverifyMldsa87AlgOnly, manifest_key, nullptr,
                          expected_commit);
  EXPECT_CALL(otp_keys_,
              OtpKeysGet(Field(&sigverify_otp_keys_get_params_t::key_id,
                               expected_commit.digest[0]),
                         _))
      .WillOnce(Return(kErrorSigverifyBadKey));

  uint32_t tr[kMldsa87TrWords] = {};
  sigverify_rom_mldsa_key_t sentinel{};
  const sigverify_rom_mldsa_key_t *res_key = &sentinel;
  uint32_t second_share = 0xdeadbeefu;
  EXPECT_EQ(sigverify_mldsa_key_get(&ctx, &manifest_key, nullptr, kLcStateProd,
                                    tr, &res_key, &second_share),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(res_key, nullptr);
  EXPECT_EQ(second_share, 0u);
}

TEST_F(SigverifyKeysMldsaTest, DigestMismatchWithMatchingKeyId) {
  sigverify_otp_key_ctx_t ctx{};
  sigverify_mldsa87_key_t manifest_key = MakeDistinctKey(0x5a5a0000u);

  hmac_sha384_digest_t computed_commit{};
  for (size_t i = 0; i < kHmacSha384DigestNumWords; ++i) {
    computed_commit.digest[i] = 0x12340000u + static_cast<uint32_t>(i);
  }

  ctx.keys.keys[4].entry.key_type = kSigverifyKeyTypeProdMldsaOnly;
  std::memcpy(ctx.keys.keys[4].entry.key.digest, computed_commit.digest,
              sizeof(ctx.keys.keys[4].entry.key.digest));
  // Keep key_id = digest[0] matching, but flip a bit in word 11.
  ctx.keys.keys[4].entry.key.digest[kSigverifyMldsa87KeyDigestWords - 1] ^= 1u;
  ctx.states.keys[4] = kSigVerifyKeyAuthStateProvisioned;

  ExpectComputeCommitment(kSigverifyMldsa87AlgOnly, manifest_key, nullptr,
                          computed_commit);
  EXPECT_CALL(otp_keys_,
              OtpKeysGet(Field(&sigverify_otp_keys_get_params_t::key_id,
                               computed_commit.digest[0]),
                         _))
      .WillOnce(DoAll(SetArgPointee<1>(&ctx.keys.keys[4].key_header),
                      Return(kErrorOk)));

  uint32_t tr[kMldsa87TrWords] = {};
  sigverify_rom_mldsa_key_t sentinel{};
  const sigverify_rom_mldsa_key_t *res_key = &sentinel;
  uint32_t second_share = 0xdeadbeefu;
  EXPECT_EQ(sigverify_mldsa_key_get(&ctx, &manifest_key, nullptr, kLcStateProd,
                                    tr, &res_key, &second_share),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(res_key, nullptr);
  EXPECT_EQ(second_share, 0u);
}

}  // namespace
}  // namespace sigverify_keys_mldsa_unittest
