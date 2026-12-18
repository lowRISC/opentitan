// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/rom/sigverify_otp_keys.h"

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <limits>

#include "gmock/gmock.h"
#include "gtest/gtest.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/drivers/mock_hmac.h"
#include "sw/device/silicon_creator/lib/drivers/mock_otp.h"
#include "sw/device/silicon_creator/lib/drivers/mock_rnd.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_commitment.h"
#include "sw/device/silicon_creator/rom/sigverify_key_types.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/otp_ctrl_regs.h"

namespace sigverify_otp_keys_unittest {
namespace {

using ::testing::NotNull;
using ::testing::Return;
using ::testing::SetArgPointee;

class SigverifyOtpKeysTest : public rom_test::RomTest {
 protected:
  rom_test::MockHmac hmac_;
  rom_test::MockOtp otp_;
  rom_test::MockRnd rnd_;

  static sigverify_otp_keys_get_params_t MakeParams(
      sigverify_otp_key_ctx_t &ctx, uint32_t key_id, lifecycle_state_t lc_state,
      uint32_t expected_alg_id, const uint32_t *digest) {
    return {
        .key_id = key_id,
        .lc_state = lc_state,
        .expected_alg_id = expected_alg_id,
        .key_array = &ctx.keys.keys[0].key_header,
        .key_cnt = kSigVerifyOtpKeysCount,
        .key_size = sizeof(sigverify_rom_mldsa_key_t),
        .key_states = ctx.states.keys,
        .extra_digest = digest,
        .extra_digest_offset =
            offsetof(sigverify_rom_mldsa_key_entry_t, key.digest),
        .extra_digest_words = kSigverifyMldsa87KeyDigestWords,
    };
  }
};

TEST_F(SigverifyOtpKeysTest, InitReadsCodesignAndStatePartitions) {
  constexpr size_t kCodesignWords =
      (OTP_CTRL_PARAM_ROT_CREATOR_AUTH_CODESIGN_SIZE -
       OTP_CTRL_PARAM_ROT_CREATOR_AUTH_CODESIGN_DIGEST_SIZE) /
      sizeof(uint32_t);
  constexpr size_t kStateWords =
      (OTP_CTRL_PARAM_ROT_CREATOR_AUTH_STATE_SIZE -
       OTP_CTRL_PARAM_ROT_CREATOR_AUTH_STATE_DIGEST_SIZE) /
      sizeof(uint32_t);
  hmac_sha384_digest_t expected = {};
  for (size_t i = 0; i < kCodesignWords; ++i) {
    uint32_t word = 0x20000000u + static_cast<uint32_t>(i);
    if (i >= kCodesignWords - kHmacSha384DigestNumWords) {
      expected.digest[i - (kCodesignWords - kHmacSha384DigestNumWords)] = word;
    }
    EXPECT_CALL(otp_, read32(OTP_CTRL_PARAM_ROT_CREATOR_AUTH_CODESIGN_OFFSET +
                             i * sizeof(uint32_t)))
        .WillOnce(Return(word));
  }
  for (size_t i = 0; i < kStateWords; ++i) {
    EXPECT_CALL(otp_, read32(OTP_CTRL_PARAM_ROT_CREATOR_AUTH_STATE_OFFSET +
                             i * sizeof(uint32_t)))
        .WillOnce(Return(0x30000000u + static_cast<uint32_t>(i)));
  }

  sigverify_otp_key_ctx_t ctx = {};
  EXPECT_CALL(
      hmac_, sha384(&ctx.keys,
                    sizeof(sigverify_otp_keys_t) - sizeof(hmac_sha384_digest_t),
                    NotNull()))
      .WillOnce(SetArgPointee<2>(expected));

  EXPECT_EQ(sigverify_otp_keys_init(&ctx), kErrorOk);
  EXPECT_EQ(ctx.states.keys[0], 0x30000000u);
  EXPECT_EQ(ctx.states.keys[kSigVerifyOtpKeysCount - 1],
            0x30000000u + static_cast<uint32_t>(kStateWords - 1));
}

TEST_F(SigverifyOtpKeysTest, CheckAcceptsMatchingSha384Integrity) {
  sigverify_otp_key_ctx_t ctx = {};
  hmac_sha384_digest_t expected = {};
  for (size_t i = 0; i < kHmacSha384DigestNumWords; ++i) {
    expected.digest[i] = 0xa5000000u + static_cast<uint32_t>(i);
  }
  ctx.keys.integrity_measurement = expected;

  EXPECT_CALL(
      hmac_, sha384(&ctx.keys,
                    sizeof(sigverify_otp_keys_t) - sizeof(hmac_sha384_digest_t),
                    NotNull()))
      .WillOnce(SetArgPointee<2>(expected));

  EXPECT_EQ(sigverify_otp_keys_check(&ctx), kErrorOk);
}

TEST_F(SigverifyOtpKeysTest, CheckRejectsMismatchedSha384Integrity) {
  sigverify_otp_key_ctx_t ctx = {};
  hmac_sha384_digest_t expected = {};
  expected.digest[0] = 0x11223344u;
  ctx.keys.integrity_measurement = expected;

  hmac_sha384_digest_t bad = expected;
  bad.digest[kHmacSha384DigestNumWords - 1] ^= 0x01u;

  EXPECT_CALL(
      hmac_, sha384(&ctx.keys,
                    sizeof(sigverify_otp_keys_t) - sizeof(hmac_sha384_digest_t),
                    NotNull()))
      .WillOnce(SetArgPointee<2>(bad));

  EXPECT_EQ(sigverify_otp_keys_check(&ctx), kErrorSigverifyBadAuthPartition);
}

TEST_F(SigverifyOtpKeysTest, GetRejectsInvalidExtraDigestParams) {
  sigverify_otp_key_ctx_t ctx = {};
  uint32_t digest[kSigverifyMldsa87KeyDigestWords] = {};
  sigverify_rom_key_header_t sentinel = {};
  const sigverify_rom_key_header_t *out = &sentinel;

  auto base_params = [&]() {
    return MakeParams(ctx, 0x12345678u, kLcStateProd,
                      kSigverifyMldsa87AlgHybrid, digest);
  };

  auto p = base_params();
  p.extra_digest = nullptr;
  EXPECT_EQ(sigverify_otp_keys_get(p, &out), kErrorSigverifyBadKey);
  EXPECT_EQ(out, &sentinel);

  p = base_params();
  p.extra_digest_offset = 2;
  EXPECT_EQ(sigverify_otp_keys_get(p, &out), kErrorSigverifyBadKey);
  EXPECT_EQ(out, &sentinel);

  p = base_params();
  p.extra_digest_offset = sizeof(sigverify_rom_mldsa_key_t);
  EXPECT_EQ(sigverify_otp_keys_get(p, &out), kErrorSigverifyBadKey);
  EXPECT_EQ(out, &sentinel);

  p = base_params();
  p.extra_digest_words = kSigverifyMldsa87KeyDigestWords + 1;
  EXPECT_EQ(sigverify_otp_keys_get(p, &out), kErrorSigverifyBadKey);
  EXPECT_EQ(out, &sentinel);

  p = base_params();
  p.extra_digest_words =
      std::numeric_limits<size_t>::max() / sizeof(uint32_t) + 1;
  EXPECT_EQ(sigverify_otp_keys_get(p, &out), kErrorSigverifyBadKey);
  EXPECT_EQ(out, &sentinel);
}

TEST_F(SigverifyOtpKeysTest, GetDisambiguatesCollidingKeyIdAcrossEightSlots) {
  sigverify_otp_key_ctx_t ctx = {};
  constexpr uint32_t kSharedId = 0xdeadbeefu;

  // Slot 0 and Slot 6 share key_id, with distinct full 48-byte commitments.
  ctx.keys.keys[0].entry.key_type = kSigverifyKeyTypeProdHybrid;
  ctx.keys.keys[0].entry.key.digest[0] = kSharedId;
  ctx.keys.keys[0].entry.key.digest[1] = 0x11111111u;
  ctx.states.keys[0] = kSigVerifyKeyAuthStateProvisioned;

  ctx.keys.keys[6].entry.key_type = kSigverifyKeyTypeProdHybrid;
  ctx.keys.keys[6].entry.key.digest[0] = kSharedId;
  ctx.keys.keys[6].entry.key.digest[1] = 0x22222222u;
  ctx.states.keys[6] = kSigVerifyKeyAuthStateProvisioned;

  uint32_t target_digest[kSigverifyMldsa87KeyDigestWords];
  std::memcpy(target_digest, ctx.keys.keys[6].entry.key.digest,
              sizeof(target_digest));

  // Start at slot 7 so lookup exercises wrap-around across all 8 slots.
  EXPECT_CALL(rnd_, Uint32()).WillOnce(Return(0xe0000000u));
  sigverify_rom_key_header_t sentinel = {};
  const sigverify_rom_key_header_t *out = &sentinel;
  auto params = MakeParams(ctx, kSharedId, kLcStateProd,
                           kSigverifyMldsa87AlgHybrid, target_digest);
  EXPECT_EQ(sigverify_otp_keys_get(params, &out), kErrorOk);
  EXPECT_EQ(out, &ctx.keys.keys[6].key_header);

  // Flipping one bit in extra_digest rejects both slots.
  uint32_t bad_digest[kSigverifyMldsa87KeyDigestWords];
  std::memcpy(bad_digest, ctx.keys.keys[6].entry.key.digest,
              sizeof(bad_digest));
  bad_digest[kSigverifyMldsa87KeyDigestWords - 1] ^= 0x80u;
  params.extra_digest = bad_digest;
  EXPECT_CALL(rnd_, Uint32()).WillOnce(Return(0u));
  EXPECT_EQ(sigverify_otp_keys_get(params, &out), kErrorSigverifyBadKey);
  EXPECT_EQ(out, &ctx.keys.keys[6].key_header);

  // Blank and revoked slots are rejected even with a matching full commitment.
  params.extra_digest = target_digest;
  for (uint32_t state :
       {static_cast<uint32_t>(kSigVerifyKeyAuthStateBlank),
        static_cast<uint32_t>(kSigVerifyKeyAuthStateRevoked)}) {
    ctx.states.keys[6] = state;
    out = &sentinel;
    EXPECT_CALL(rnd_, Uint32()).WillOnce(Return(0u));
    EXPECT_EQ(sigverify_otp_keys_get(params, &out), kErrorSigverifyBadKey);
    EXPECT_EQ(out, &sentinel);
  }
}

TEST_F(SigverifyOtpKeysTest, GetEnforcesLcMatrixAndModeMatchForHybridSlots) {
  struct Case {
    sigverify_key_type_t key_type;
    lifecycle_state_t lc_state;
    uint32_t alg_id;
    rom_error_t expected;
  };
  const Case kCases[] = {
      // TestHybrid: Test & RMA only, no OTP allow-gate read.
      {kSigverifyKeyTypeTestHybrid, kLcStateTest, kSigverifyMldsa87AlgHybrid,
       kErrorOk},
      {kSigverifyKeyTypeTestHybrid, kLcStateRma, kSigverifyMldsa87AlgHybrid,
       kErrorOk},
      {kSigverifyKeyTypeTestHybrid, kLcStateDev, kSigverifyMldsa87AlgHybrid,
       kErrorSigverifyBadKey},
      {kSigverifyKeyTypeTestHybrid, kLcStateProd, kSigverifyMldsa87AlgHybrid,
       kErrorSigverifyBadKey},
      {kSigverifyKeyTypeTestHybrid, kLcStateProdEnd, kSigverifyMldsa87AlgHybrid,
       kErrorSigverifyBadKey},
      // DevHybrid: Test, Dev, RMA only.
      {kSigverifyKeyTypeDevHybrid, kLcStateTest, kSigverifyMldsa87AlgHybrid,
       kErrorOk},
      {kSigverifyKeyTypeDevHybrid, kLcStateDev, kSigverifyMldsa87AlgHybrid,
       kErrorOk},
      {kSigverifyKeyTypeDevHybrid, kLcStateRma, kSigverifyMldsa87AlgHybrid,
       kErrorOk},
      {kSigverifyKeyTypeDevHybrid, kLcStateProd, kSigverifyMldsa87AlgHybrid,
       kErrorSigverifyBadKey},
      {kSigverifyKeyTypeDevHybrid, kLcStateProdEnd, kSigverifyMldsa87AlgHybrid,
       kErrorSigverifyBadKey},
      // ProdHybrid: all operational LC states.
      {kSigverifyKeyTypeProdHybrid, kLcStateTest, kSigverifyMldsa87AlgHybrid,
       kErrorOk},
      {kSigverifyKeyTypeProdHybrid, kLcStateDev, kSigverifyMldsa87AlgHybrid,
       kErrorOk},
      {kSigverifyKeyTypeProdHybrid, kLcStateProd, kSigverifyMldsa87AlgHybrid,
       kErrorOk},
      {kSigverifyKeyTypeProdHybrid, kLcStateProdEnd, kSigverifyMldsa87AlgHybrid,
       kErrorOk},
      {kSigverifyKeyTypeProdHybrid, kLcStateRma, kSigverifyMldsa87AlgHybrid,
       kErrorOk},
      // Mode mismatch: Hybrid slot requested with AlgOnly fails closed.
      {kSigverifyKeyTypeProdHybrid, kLcStateProd, kSigverifyMldsa87AlgOnly,
       kErrorSigverifyBadKey},
      // Mode mismatch: ML-DSA-only slot requested with AlgHybrid fails closed.
      {kSigverifyKeyTypeProdMldsaOnly, kLcStateProd, kSigverifyMldsa87AlgHybrid,
       kErrorSigverifyBadKey},
      // Legacy / blank key types fail closed.
      {kSigverifyKeyTypeProd, kLcStateProd, kSigverifyMldsa87AlgOnly,
       kErrorSigverifyBadKey},
      {static_cast<sigverify_key_type_t>(0), kLcStateProd,
       kSigverifyMldsa87AlgOnly, kErrorSigverifyBadKey},
  };

  for (const auto &tc : kCases) {
    sigverify_otp_key_ctx_t ctx = {};
    ctx.keys.keys[3].entry.key_type = tc.key_type;
    ctx.keys.keys[3].entry.key.digest[0] = 0x55aa1234u;
    ctx.states.keys[3] = kSigVerifyKeyAuthStateProvisioned;
    uint32_t query_digest[kSigverifyMldsa87KeyDigestWords];
    std::memcpy(query_digest, ctx.keys.keys[3].entry.key.digest,
                sizeof(query_digest));
    const sigverify_rom_key_header_t *out = nullptr;
    EXPECT_CALL(rnd_, Uint32()).WillOnce(Return(0u));
    auto params =
        MakeParams(ctx, 0x55aa1234u, tc.lc_state, tc.alg_id, query_digest);
    EXPECT_EQ(sigverify_otp_keys_get(params, &out), tc.expected);
    if (tc.expected == kErrorOk) {
      EXPECT_EQ(out, &ctx.keys.keys[3].key_header);
    } else {
      EXPECT_EQ(out, nullptr);
    }
  }
}

TEST_F(SigverifyOtpKeysTest, GetEnforcesMldsaOnlyAllowGateAndTestException) {
  // 1. TestMldsaOnly in TEST_UNLOCKED* is accepted WITHOUT reading OTP gate.
  {
    sigverify_otp_key_ctx_t ctx = {};
    ctx.keys.keys[0].entry.key_type = kSigverifyKeyTypeTestMldsaOnly;
    ctx.keys.keys[0].entry.key.digest[0] = 0x10000001u;
    ctx.states.keys[0] = kSigVerifyKeyAuthStateProvisioned;
    uint32_t query_digest[kSigverifyMldsa87KeyDigestWords];
    std::memcpy(query_digest, ctx.keys.keys[0].entry.key.digest,
                sizeof(query_digest));
    const sigverify_rom_key_header_t *out = nullptr;
    EXPECT_CALL(rnd_, Uint32()).WillOnce(Return(0u));
    auto params = MakeParams(ctx, 0x10000001u, kLcStateTest,
                             kSigverifyMldsa87AlgOnly, query_digest);
    EXPECT_EQ(sigverify_otp_keys_get(params, &out), kErrorOk);
    EXPECT_EQ(out, &ctx.keys.keys[0].key_header);
  }

  // 2. All other valid (lc, MldsaOnly) pairs require OTP gate == 0x8d6c8c17,
  //    including DevMldsaOnly/ProdMldsaOnly in TEST_UNLOCKED* and
  //    TestMldsaOnly in RMA.
  const std::pair<sigverify_key_type_t, lifecycle_state_t> kGatedPairs[] = {
      {kSigverifyKeyTypeTestMldsaOnly, kLcStateRma},
      {kSigverifyKeyTypeDevMldsaOnly, kLcStateTest},
      {kSigverifyKeyTypeDevMldsaOnly, kLcStateDev},
      {kSigverifyKeyTypeDevMldsaOnly, kLcStateRma},
      {kSigverifyKeyTypeProdMldsaOnly, kLcStateTest},
      {kSigverifyKeyTypeProdMldsaOnly, kLcStateDev},
      {kSigverifyKeyTypeProdMldsaOnly, kLcStateProd},
      {kSigverifyKeyTypeProdMldsaOnly, kLcStateProdEnd},
      {kSigverifyKeyTypeProdMldsaOnly, kLcStateRma},
  };

  for (const auto &[key_type, lc_state] : kGatedPairs) {
    sigverify_otp_key_ctx_t ctx = {};
    ctx.keys.keys[4].entry.key_type = key_type;
    ctx.keys.keys[4].entry.key.digest[0] = 0x20000004u;
    ctx.states.keys[4] = kSigVerifyKeyAuthStateProvisioned;
    uint32_t query_digest[kSigverifyMldsa87KeyDigestWords];
    std::memcpy(query_digest, ctx.keys.keys[4].entry.key.digest,
                sizeof(query_digest));
    auto params = MakeParams(ctx, 0x20000004u, lc_state,
                             kSigverifyMldsa87AlgOnly, query_digest);

    // Gate == 0x8d6c8c17: read twice (loop + redundant verify) -> accepted.
    const sigverify_rom_key_header_t *out = nullptr;
    EXPECT_CALL(rnd_, Uint32()).WillOnce(Return(0u));
    EXPECT_CALL(otp_,
                read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_SIGVERIFY_SPX_EN_OFFSET))
        .Times(2)
        .WillRepeatedly(Return(kSigverifyMldsaOnlyAllowGate));
    EXPECT_EQ(sigverify_otp_keys_get(params, &out), kErrorOk);
    EXPECT_EQ(out, &ctx.keys.keys[4].key_header);

    // Gate blank (0) or kHardenedBoolTrue (0x739): rejected.
    for (uint32_t bad_gate : {0u, static_cast<uint32_t>(kHardenedBoolTrue)}) {
      out = nullptr;
      EXPECT_CALL(rnd_, Uint32()).WillOnce(Return(0u));
      EXPECT_CALL(otp_,
                  read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_SIGVERIFY_SPX_EN_OFFSET))
          .WillOnce(Return(bad_gate));
      EXPECT_EQ(sigverify_otp_keys_get(params, &out), kErrorSigverifyBadKey);
      EXPECT_EQ(out, nullptr);
    }
  }
}

TEST_F(SigverifyOtpKeysTest, GetAllowsZeroExtraDigestWithNonZeroOffset) {
  sigverify_otp_key_ctx_t ctx = {};
  ctx.keys.keys[1].key_header.key_id = 0x55aa1234u;
  ctx.keys.keys[1].key_header.key_type = kSigverifyKeyTypeProdHybrid;
  ctx.states.keys[1] = kSigVerifyKeyAuthStateProvisioned;

  EXPECT_CALL(rnd_, Uint32()).WillOnce(Return(0u));
  sigverify_rom_key_header_t sentinel = {};
  const sigverify_rom_key_header_t *out = &sentinel;
  sigverify_otp_keys_get_params_t params = {
      .key_id = 0x55aa1234u,
      .lc_state = kLcStateProd,
      .expected_alg_id = kSigverifyMldsa87AlgHybrid,
      .key_array = &ctx.keys.keys[0].key_header,
      .key_cnt = kSigVerifyOtpKeysCount,
      .key_size = sizeof(sigverify_rom_mldsa_key_t),
      .key_states = ctx.states.keys,
      .extra_digest = nullptr,
      // Deliberately non-zero offset while extra_digest_words == 0 to verify
      // no pointer arithmetic is performed on slot_digest.
      .extra_digest_offset = 0xdeadbeefu,
      .extra_digest_words = 0,
  };
  EXPECT_EQ(sigverify_otp_keys_get(params, &out), kErrorOk);
  EXPECT_EQ(out, &ctx.keys.keys[1].key_header);
}

}  // namespace
}  // namespace sigverify_otp_keys_unittest
