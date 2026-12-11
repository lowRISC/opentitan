// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify.h"

#include <array>
#include <cstring>

#include "gtest/gtest.h"
#include "hw/top/dt/kmac.h"
#include "hw/top/dt/otbn.h"
#include "sw/device/lib/base/mock_abs_mmio.h"
#include "sw/device/lib/base/mock_crc32.h"
#include "sw/device/silicon_creator/lib/base/mock_sec_mmio.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/mock_hmac.h"
#include "sw/device/silicon_creator/lib/sigverify/flash_exec.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_mu.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify_otbn_app.h"
#include "sw/device/silicon_creator/lib/sigverify/mock_mldsa_verify_otbn_app.h"
#include "sw/device/silicon_creator/lib/sigverify/spx_verify.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/kmac_regs.h"
#include "hw/top/otbn_regs.h"

static_assert((kSigverifyMldsaSuccess ^ kSigverifySpxSuccess) ==
                  kSigverifyFlashExec,
              "ML-DSA and SPHINCS+ success tokens must XOR to flash_exec.");
static_assert((kSigverifyMldsaSuccess ^ kSigverifySpxDisabledOtp) ==
                  kSigverifyFlashExec,
              "ML-DSA success and SPX-disabled tokens must XOR to flash_exec.");

namespace mldsa_verify_unittest {
namespace {
using ::testing::NotNull;
using ::testing::Return;
using ::testing::SetArgPointee;

constexpr uint32_t kIntrStateDone = 1 << OTBN_INTR_COMMON_DONE_BIT;

class MldsaVerifyTest : public rom_test::RomTest {
 protected:
  void SetUp() override { sec_mmio_ctx = {}; }

  void ExpectKmacPoll(uint32_t flag, bool err = false) {
    EXPECT_ABS_READ32(kmac_base_ + KMAC_INTR_STATE_REG_OFFSET,
                      err ? (1 << KMAC_INTR_STATE_KMAC_ERR_BIT) : 0);
    EXPECT_ABS_READ32(kmac_base_ + KMAC_STATUS_REG_OFFSET, 1 << flag);
  }

  void ExpectKmacConfigureShake256() {
    ExpectKmacPoll(KMAC_STATUS_SHA3_IDLE_BIT);
    uint32_t entropy_cfg =
        (0 << KMAC_ENTROPY_CFG_SHADOWED_ENTROPY_BOOT_MODE_BIT) |
        (KMAC_ENTROPY_CFG_SHADOWED_ENTROPY_MODE_VALUE_EDN_MODE
         << KMAC_ENTROPY_CFG_SHADOWED_ENTROPY_MODE_BIT) |
        (0 << KMAC_ENTROPY_CFG_SHADOWED_IGNORE_CMD_ENTROPY_REQ_BIT) |
        (128 << KMAC_ENTROPY_CFG_SHADOWED_EDN_MODE_REFRESH_THRESHOLD_OFFSET);
    EXPECT_ABS_WRITE32_SHADOWED(
        kmac_base_ + KMAC_ENTROPY_CFG_SHADOWED_REG_OFFSET, entropy_cfg);
    uint32_t cfg =
        (KMAC_CFG_SHADOWED_KSTRENGTH_VALUE_L256
         << KMAC_CFG_SHADOWED_KSTRENGTH_OFFSET) |
        (KMAC_CFG_SHADOWED_MODE_VALUE_SHAKE << KMAC_CFG_SHADOWED_MODE_OFFSET);
    EXPECT_ABS_WRITE32_SHADOWED(kmac_base_ + KMAC_CFG_SHADOWED_REG_OFFSET, cfg);
    ExpectKmacPoll(KMAC_STATUS_ENTROPY_READY_BIT);
  }

  void ExpectKmacStartShake256() {
    ExpectKmacPoll(KMAC_STATUS_SHA3_IDLE_BIT);
    EXPECT_ABS_WRITE32(kmac_base_ + KMAC_CMD_REG_OFFSET,
                       KMAC_CMD_CMD_VALUE_START << KMAC_CMD_CMD_OFFSET);
    ExpectKmacPoll(KMAC_STATUS_SHA3_ABSORB_BIT);
  }

  void ExpectKmacSqueeze(const std::array<uint32_t, 16> &expected_words) {
    EXPECT_ABS_WRITE32(kmac_base_ + KMAC_CMD_REG_OFFSET,
                       KMAC_CMD_CMD_VALUE_PROCESS << KMAC_CMD_CMD_OFFSET);
    ExpectKmacPoll(KMAC_STATUS_SHA3_SQUEEZE_BIT);
    for (size_t i = 0; i < expected_words.size(); ++i) {
      EXPECT_ABS_READ32(kmac_base_ + KMAC_STATE_REG_OFFSET + i * 4,
                        expected_words[i]);
      EXPECT_ABS_READ32(kmac_base_ + KMAC_STATE_REG_OFFSET +
                            KMAC_STATE_SIZE_BYTES / 2 + i * 4,
                        0);
    }
    ExpectKmacPoll(KMAC_STATUS_SHA3_SQUEEZE_BIT);
    EXPECT_ABS_WRITE32(kmac_base_ + KMAC_CMD_REG_OFFSET,
                       KMAC_CMD_CMD_VALUE_DONE << KMAC_CMD_CMD_OFFSET);
  }

  void ExpectOtbnBusyWaitIdle() {
    EXPECT_ABS_READ32(otbn_base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);
    EXPECT_ABS_READ32(otbn_base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);
  }

  void ExpectOtbnBusyWaitLocked() {
    EXPECT_ABS_READ32(otbn_base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusLocked);
  }

  void ExpectOtbnCmdRun(sc_otbn_cmd_t cmd, uint32_t err_bits = 0,
                        sc_otbn_status_t status = kScOtbnStatusIdle) {
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_ERR_BITS_REG_OFFSET, 0);
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_INTR_STATE_REG_OFFSET, kIntrStateDone);
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_CMD_REG_OFFSET, cmd);
    ExpectOtbnCmdFinish(err_bits, status);
  }

  void ExpectOtbnCmdFinish(uint32_t err_bits = 0,
                           sc_otbn_status_t status = kScOtbnStatusIdle) {
    EXPECT_ABS_READ32(otbn_base_ + OTBN_INTR_STATE_REG_OFFSET, kIntrStateDone);
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_INTR_STATE_REG_OFFSET, kIntrStateDone);
    EXPECT_ABS_READ32(otbn_base_ + OTBN_ERR_BITS_REG_OFFSET, err_bits);
    EXPECT_ABS_READ32(otbn_base_ + OTBN_STATUS_REG_OFFSET, status);
    if (err_bits == 0 && status == kScOtbnStatusIdle) {
      EXPECT_ABS_READ32(otbn_base_ + OTBN_STATUS_REG_OFFSET, status);
    }
  }

  void ExpectOtbnExecuteStart() {
    ExpectOtbnBusyWaitIdle();
    EXPECT_SEC_WRITE32(otbn_base_ + OTBN_CTRL_REG_OFFSET,
                       1 << OTBN_CTRL_SOFTWARE_ERRS_FATAL_BIT);
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_ERR_BITS_REG_OFFSET, 0);
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_INTR_STATE_REG_OFFSET, kIntrStateDone);
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_CMD_REG_OFFSET, kScOtbnCmdExecute);
  }

  void ExpectOtbnWritePublic(uint32_t reg_offset, sc_otbn_addr_t dest,
                             const uint32_t *src, size_t num_words,
                             uint32_t expected_checksum = 0x12345678,
                             bool mismatch = false) {
    const bool is_imem = (reg_offset == OTBN_IMEM_REG_OFFSET);
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, 0);
    EXPECT_CALL(crc32_, Init(NotNull()));
    for (size_t i = 0; i < num_words; ++i) {
      size_t idx_word = i * sizeof(uint32_t);
      uint32_t offset =
          (((dest + idx_word) >> 2) & 0x7FFF) | (is_imem ? (1u << 15) : 0u);
      EXPECT_ABS_WRITE32(otbn_base_ + reg_offset + dest + idx_word, src[i]);
      EXPECT_CALL(crc32_, Add32(NotNull(), src[i]));
      EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset)));
      EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset >> 8)));
    }
    EXPECT_CALL(crc32_, Finish(NotNull())).WillOnce(Return(expected_checksum));
    EXPECT_ABS_READ32(otbn_base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET,
                      mismatch ? (expected_checksum ^ 1) : expected_checksum);
  }

  void ExpectResolveOtbnDesc(
      rom_error_t ret = kErrorOk,
      const mldsa87_otbn_desc_t *desc = &rom_test::kMockMldsa87OtbnDesc) {
    if (ret == kErrorOk) {
      EXPECT_CALL(otbn_app_, Resolve(NotNull()))
          .WillOnce(testing::DoAll(SetArgPointee<0>(desc), Return(kErrorOk)));
    } else {
      EXPECT_CALL(otbn_app_, Resolve(NotNull())).WillOnce(Return(ret));
    }
  }

  void ExpectLoadMldsaVerifyApp(bool imem_checksum_mismatch = false) {
    const auto &app = rom_test::kMockMldsa87OtbnDesc.app;
    ExpectOtbnBusyWaitIdle();
    ExpectOtbnCmdRun(kScOtbnCmdSecWipeDmem);
    ExpectOtbnCmdRun(kScOtbnCmdSecWipeImem);
    ExpectOtbnWritePublic(OTBN_IMEM_REG_OFFSET, 0, app.imem_start,
                          static_cast<size_t>(app.imem_end - app.imem_start),
                          0x12345678, imem_checksum_mismatch);
    if (!imem_checksum_mismatch) {
      ExpectOtbnWritePublic(
          OTBN_DMEM_REG_OFFSET, app.dmem_data_start_addr, app.dmem_data_start,
          static_cast<size_t>(app.dmem_data_end - app.dmem_data_start));
    }
  }

  void ExpectWriteMldsaVerifyMode() {
    uint32_t mode = kMldsa87ModeVerify;
    ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                          rom_test::kMockMldsa87OtbnDesc.sym_mode, &mode, 1);
  }

  void ExpectPoisonPass2Outputs(const uint32_t *sig_words) {
    uint32_t fail_status = kMldsa87StatusFail;
    ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                          rom_test::kMockMldsa87OtbnDesc.sym_verify_res_ok,
                          &fail_status, 1);
    std::array<uint32_t, kMldsa87CTildeWords> poison{};
    for (size_t i = 0; i < kMldsa87CTildeWords; ++i) {
      poison[i] = sig_words[i] ^ 0xa5a55a5au;
    }
    ExpectOtbnWritePublic(
        OTBN_DMEM_REG_OFFSET,
        rom_test::kMockMldsa87OtbnDesc.sym_verify_res_c_tilde_prime,
        poison.data(), kMldsa87CTildeWords);
  }

  void ExpectReadVerifyPassSuccess(const uint32_t *c_tilde_words) {
    ExpectOtbnCmdFinish();
    EXPECT_ABS_READ32(otbn_base_ + OTBN_DMEM_REG_OFFSET +
                          rom_test::kMockMldsa87OtbnDesc.sym_verify_res_ok,
                      kMldsa87StatusOk);
    EXPECT_ABS_READ32(otbn_base_ + OTBN_DMEM_REG_OFFSET +
                          rom_test::kMockMldsa87OtbnDesc.sym_verify_res_ok,
                      kMldsa87StatusOk);
    for (size_t i = 0; i < kMldsa87CTildeWords; ++i) {
      EXPECT_ABS_READ32(
          otbn_base_ + OTBN_DMEM_REG_OFFSET +
              rom_test::kMockMldsa87OtbnDesc.sym_verify_res_c_tilde_prime +
              i * 4,
          c_tilde_words[i]);
    }
  }

  void ExpectCleanupDmem(uint32_t wipe_err_bits = 0,
                         sc_otbn_status_t wipe_status = kScOtbnStatusIdle) {
    ExpectOtbnBusyWaitIdle();
    ExpectOtbnCmdRun(kScOtbnCmdSecWipeDmem, wipe_err_bits, wipe_status);
  }

  uint32_t kmac_base_ = dt_kmac_primary_reg_block(kDtKmac);
  uint32_t otbn_base_ = dt_otbn_primary_reg_block(kDtOtbn);
  rom_test::MockAbsMmio abs_mmio_;
  rom_test::MockSecMmio sec_mmio_;
  rom_test::MockCrc32 crc32_;
  rom_test::MockHmac hmac_;
  rom_test::MockMldsaVerifyOtbnApp otbn_app_;
};

TEST_F(MldsaVerifyTest, ConstantsAndSuccessToOk) {
  EXPECT_EQ(sigverify_mldsa87_success_to_ok(kSigverifyMldsaSuccess), kErrorOk);
  EXPECT_NE(sigverify_mldsa87_success_to_ok(kSigverifyMldsaSuccess ^ 1),
            kErrorOk);
  EXPECT_EQ(kSigverifyMldsaSuccess ^ kSigverifySpxSuccess, kSigverifyFlashExec);
  EXPECT_EQ(kSigverifyMldsaSuccess ^ kSigverifySpxDisabledOtp,
            kSigverifyFlashExec);
}

TEST_F(MldsaVerifyTest, ComputeKeyDigestAndKeyId) {
  sigverify_mldsa87_key_t key{};
  hmac_sha384_digest_t expected{};
  expected.digest[0] = 0x11223344;
  expected.digest[11] = 0x99aabbcc;

  EXPECT_CALL(hmac_, sha384(key.data, sizeof(key.data), NotNull()))
      .WillOnce(SetArgPointee<2>(expected));
  hmac_sha384_digest_t actual{};
  EXPECT_EQ(sigverify_mldsa87_compute_key_digest(&key, &actual), kErrorOk);
  EXPECT_EQ(actual.digest[0], 0x11223344u);
  EXPECT_EQ(actual.digest[11], 0x99aabbccu);

  EXPECT_CALL(hmac_, sha384(key.data, sizeof(key.data), NotNull()))
      .WillOnce(SetArgPointee<2>(expected));
  uint32_t key_id = 0;
  EXPECT_EQ(sigverify_mldsa87_key_id_get(&key, &key_id), kErrorOk);
  EXPECT_EQ(key_id, 0x11223344u);

  EXPECT_EQ(sigverify_mldsa87_compute_key_digest(nullptr, &actual),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(sigverify_mldsa87_compute_key_digest(&key, nullptr),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(sigverify_mldsa87_key_id_get(nullptr, &key_id),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(sigverify_mldsa87_key_id_get(&key, nullptr),
            kErrorSigverifyBadMldsaKey);
}

TEST_F(MldsaVerifyTest, ComputeTrSuccessAndError) {
  sigverify_mldsa87_key_t key{};
  key.data[0] = 0x11223344;
  std::array<uint32_t, 16> expected_tr{};
  expected_tr[0] = 0xdeadbeef;
  expected_tr[15] = 0xcafebabe;

  ExpectKmacConfigureShake256();
  ExpectKmacStartShake256();
  for (size_t i = 0; i < kSigverifyMldsa87PkWords; ++i) {
    EXPECT_ABS_WRITE32(kmac_base_ + KMAC_MSG_FIFO_REG_OFFSET, key.data[i]);
  }
  ExpectKmacSqueeze(expected_tr);

  uint32_t tr[kMldsa87TrWords] = {};
  EXPECT_EQ(mldsa87_compute_tr(&key, tr), kErrorOk);
  EXPECT_EQ(tr[0], 0xdeadbeef);
  EXPECT_EQ(tr[15], 0xcafebabe);

  ExpectKmacPoll(KMAC_STATUS_SHA3_IDLE_BIT, /*err=*/true);
  EXPECT_EQ(mldsa87_compute_tr(&key, tr), kErrorKmacInvalidStatus);

  EXPECT_EQ(mldsa87_compute_tr(nullptr, tr), kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(mldsa87_compute_tr(&key, nullptr), kErrorSigverifyBadMldsaKey);
}

TEST_F(MldsaVerifyTest, MuStreamingAbsorbsEmptyContextAndPrefixes) {
  uint32_t tr[kMldsa87TrWords] = {};
  for (size_t i = 0; i < kMldsa87TrWords; ++i) {
    tr[i] = static_cast<uint32_t>(0x100 + i);
  }
  const std::array<uint32_t, 16> expected_mu = {0xa5a55a5a};
  const uint32_t p1 = 0x44332211;
  const uint32_t p2 = 0x88776655;
  const uint32_t msg = 0xccddeeff;

  ExpectKmacConfigureShake256();
  ExpectKmacStartShake256();
  for (size_t i = 0; i < kMldsa87TrWords; ++i) {
    EXPECT_ABS_WRITE32(kmac_base_ + KMAC_MSG_FIFO_REG_OFFSET, tr[i]);
  }
  // Empty context: 0x00 || 0x00.
  EXPECT_ABS_WRITE8(kmac_base_ + KMAC_MSG_FIFO_REG_OFFSET, 0x00);
  EXPECT_ABS_WRITE8(kmac_base_ + KMAC_MSG_FIFO_REG_OFFSET, 0x00);
  EXPECT_ABS_WRITE32(kmac_base_ + KMAC_MSG_FIFO_REG_OFFSET, p1);
  EXPECT_ABS_WRITE32(kmac_base_ + KMAC_MSG_FIFO_REG_OFFSET, p2);
  EXPECT_ABS_WRITE32(kmac_base_ + KMAC_MSG_FIFO_REG_OFFSET, msg);
  ExpectKmacSqueeze(expected_mu);

  uint32_t mu[kMldsa87MuWords] = {};
  EXPECT_EQ(mldsa87_compute_mu(tr, &p1, sizeof(p1), &p2, sizeof(p2), &msg,
                               sizeof(msg), mu),
            kErrorOk);
  EXPECT_EQ(mu[0], 0xa5a55a5a);

  EXPECT_EQ(mldsa87_mu_init(nullptr), kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(mldsa87_mu_update(nullptr, 0), kErrorOk);

  // Idle KMAC: abort observes SHA3_IDLE and exits without issuing commands.
  ExpectKmacPoll(KMAC_STATUS_SHA3_IDLE_BIT);
  EXPECT_EQ(mldsa87_mu_update(nullptr, 4), kErrorSigverifyBadMldsaSignature);
  ExpectKmacPoll(KMAC_STATUS_SHA3_IDLE_BIT);
  EXPECT_EQ(mldsa87_mu_final(nullptr), kErrorSigverifyBadMldsaSignature);
}

TEST_F(MldsaVerifyTest, MuUpdateErrorRecoversKmacFromAbsorb) {
  EXPECT_ABS_READ32(kmac_base_ + KMAC_INTR_STATE_REG_OFFSET, 0);
  EXPECT_ABS_READ32(kmac_base_ + KMAC_STATUS_REG_OFFSET,
                    1u << KMAC_STATUS_SHA3_ABSORB_BIT);
  EXPECT_ABS_WRITE32(kmac_base_ + KMAC_CMD_REG_OFFSET,
                     KMAC_CMD_CMD_VALUE_PROCESS << KMAC_CMD_CMD_OFFSET);
  ExpectKmacPoll(KMAC_STATUS_SHA3_SQUEEZE_BIT);
  EXPECT_ABS_WRITE32(kmac_base_ + KMAC_CMD_REG_OFFSET,
                     KMAC_CMD_CMD_VALUE_DONE << KMAC_CMD_CMD_OFFSET);
  ExpectKmacPoll(KMAC_STATUS_SHA3_IDLE_BIT);

  EXPECT_EQ(mldsa87_mu_update(nullptr, 4), kErrorSigverifyBadMldsaSignature);
}

TEST_F(MldsaVerifyTest, VerifyStartNullArgsAndBadPadding) {
  sigverify_mldsa87_key_t key{};
  sigverify_mldsa87_signature_t sig{};
  uint32_t mu[kMldsa87MuWords] = {};
  uint32_t flash_exec = 0;

  EXPECT_EQ(sigverify_mldsa87_verify_start(nullptr, &sig, mu),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(sigverify_mldsa87_verify_start(&key, &sig, nullptr),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(sigverify_mldsa87_verify_start(&key, nullptr, mu),
            kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(
      sigverify_mldsa87_verify(&key, &sig, mu, kHardenedBoolFalse, nullptr),
      kErrorSigverifyBadMldsaSignature);

  reinterpret_cast<uint8_t *>(sig.data)[kSigverifyMldsa87SigBytes] = 0x01;
  EXPECT_EQ(
      sigverify_mldsa87_verify(&key, &sig, mu, kHardenedBoolFalse, &flash_exec),
      kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(flash_exec, UINT32_MAX);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 0u);
}

TEST_F(MldsaVerifyTest, VerifyStartMidLoadFailureCleansUpDmem) {
  sigverify_mldsa87_key_t key{};
  sigverify_mldsa87_signature_t sig{};
  uint32_t mu[kMldsa87MuWords] = {};

  ExpectResolveOtbnDesc();
  ExpectLoadMldsaVerifyApp(/*imem_checksum_mismatch=*/true);
  ExpectCleanupDmem();

  EXPECT_EQ(sigverify_mldsa87_verify_start(&key, &sig, mu),
            kErrorOtbnBadChecksum);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 0u);
}

TEST_F(MldsaVerifyTest, VerifyStartResolveDescFailure) {
  sigverify_mldsa87_key_t key{};
  sigverify_mldsa87_signature_t sig{};
  uint32_t mu[kMldsa87MuWords] = {};

  ExpectResolveOtbnDesc(kErrorSigverifyBadMldsaOtbnDesc);
  EXPECT_EQ(sigverify_mldsa87_verify_start(&key, &sig, mu),
            kErrorSigverifyBadMldsaOtbnDesc);

  ExpectResolveOtbnDesc(kErrorOk, nullptr);
  EXPECT_EQ(sigverify_mldsa87_verify_start(&key, &sig, mu),
            kErrorSigverifyBadMldsaOtbnDesc);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 0u);
}

TEST_F(MldsaVerifyTest, VerifyStartWriteFailureCleansUpDmem) {
  sigverify_mldsa87_key_t key{};
  sigverify_mldsa87_signature_t sig{};
  uint32_t mu[kMldsa87MuWords] = {};

  ExpectResolveOtbnDesc();
  ExpectLoadMldsaVerifyApp();
  ExpectWriteMldsaVerifyMode();
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                        rom_test::kMockMldsa87OtbnDesc.sym_pk_rho, key.data,
                        kSigverifyMldsa87PkWords);
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                        rom_test::kMockMldsa87OtbnDesc.sym_sig_c_tilde,
                        sig.data, kSigverifyMldsa87SigWords);
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                        rom_test::kMockMldsa87OtbnDesc.sym_mu, mu,
                        kMldsa87MuWords, /*expected_checksum=*/0xdeadbeef,
                        /*mismatch=*/true);
  ExpectCleanupDmem();

  EXPECT_EQ(sigverify_mldsa87_verify_start(&key, &sig, mu),
            kErrorOtbnBadChecksum);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 0u);
}

TEST_F(MldsaVerifyTest, VerifyStartExecuteStartFailureSkipsWipeWhenLocked) {
  sigverify_mldsa87_key_t key{};
  sigverify_mldsa87_signature_t sig{};
  uint32_t mu[kMldsa87MuWords] = {};

  ExpectResolveOtbnDesc();
  ExpectLoadMldsaVerifyApp();
  ExpectWriteMldsaVerifyMode();
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                        rom_test::kMockMldsa87OtbnDesc.sym_pk_rho, key.data,
                        kSigverifyMldsa87PkWords);
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                        rom_test::kMockMldsa87OtbnDesc.sym_sig_c_tilde,
                        sig.data, kSigverifyMldsa87SigWords);
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                        rom_test::kMockMldsa87OtbnDesc.sym_mu, mu,
                        kMldsa87MuWords);
  // `sc_otbn_execute_start()` sees OTBN locked; cleanup also sees locked and
  // does not issue `CmdSecWipeDmem`.
  ExpectOtbnBusyWaitLocked();
  ExpectOtbnBusyWaitLocked();

  EXPECT_EQ(sigverify_mldsa87_verify_start(&key, &sig, mu),
            kErrorOtbnUnavailable);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 0u);
}

TEST_F(MldsaVerifyTest, VerifySuccessSinglePass) {
  sigverify_mldsa87_key_t key{};
  sigverify_mldsa87_signature_t sig{};
  uint32_t mu[kMldsa87MuWords] = {};
  for (size_t i = 0; i < kMldsa87CTildeWords; ++i) {
    sig.data[i] = static_cast<uint32_t>(0xa000 + i);
  }

  ExpectResolveOtbnDesc();
  ExpectLoadMldsaVerifyApp();
  ExpectWriteMldsaVerifyMode();
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                        rom_test::kMockMldsa87OtbnDesc.sym_pk_rho, key.data,
                        kSigverifyMldsa87PkWords);
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                        rom_test::kMockMldsa87OtbnDesc.sym_sig_c_tilde,
                        sig.data, kSigverifyMldsa87SigWords);
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                        rom_test::kMockMldsa87OtbnDesc.sym_mu, mu,
                        kMldsa87MuWords);
  ExpectOtbnExecuteStart();
  ExpectResolveOtbnDesc();
  ExpectReadVerifyPassSuccess(sig.data);
  ExpectCleanupDmem();

  uint32_t flash_exec = kSigverifySpxSuccess;
  EXPECT_EQ(
      sigverify_mldsa87_verify(&key, &sig, mu, kHardenedBoolFalse, &flash_exec),
      kErrorOk);
  EXPECT_EQ(flash_exec, kSigverifyFlashExec);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, kScOtbnSecMmioExecute);
}

TEST_F(MldsaVerifyTest, VerifySuccessDoubleVerify) {
  sigverify_mldsa87_key_t key{};
  sigverify_mldsa87_signature_t sig{};
  uint32_t mu[kMldsa87MuWords] = {};
  for (size_t i = 0; i < kMldsa87CTildeWords; ++i) {
    sig.data[i] = static_cast<uint32_t>(0xa100 + i);
  }

  // Pass 1.
  ExpectResolveOtbnDesc();
  ExpectLoadMldsaVerifyApp();
  ExpectWriteMldsaVerifyMode();
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                        rom_test::kMockMldsa87OtbnDesc.sym_pk_rho, key.data,
                        kSigverifyMldsa87PkWords);
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                        rom_test::kMockMldsa87OtbnDesc.sym_sig_c_tilde,
                        sig.data, kSigverifyMldsa87SigWords);
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                        rom_test::kMockMldsa87OtbnDesc.sym_mu, mu,
                        kMldsa87MuWords);
  ExpectOtbnExecuteStart();
  ExpectResolveOtbnDesc();
  ExpectReadVerifyPassSuccess(sig.data);

  // Inter-pass DMEM poisoning + Pass 2 (mode + sig rewrite, no IMEM reload).
  ExpectPoisonPass2Outputs(sig.data);
  ExpectWriteMldsaVerifyMode();
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                        rom_test::kMockMldsa87OtbnDesc.sym_sig_c_tilde,
                        sig.data, kSigverifyMldsa87SigWords);
  ExpectOtbnExecuteStart();
  ExpectReadVerifyPassSuccess(sig.data);
  ExpectCleanupDmem();

  uint32_t flash_exec = kSigverifySpxDisabledOtp;
  EXPECT_EQ(
      sigverify_mldsa87_verify(&key, &sig, mu, kHardenedBoolTrue, &flash_exec),
      kErrorOk);
  EXPECT_EQ(flash_exec, kSigverifyFlashExec);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 2 * kScOtbnSecMmioExecute);
}

TEST_F(MldsaVerifyTest, VerifyFinishDoubleVerifyPass2MismatchFailsClosed) {
  sigverify_mldsa87_signature_t sig{};
  std::array<uint32_t, kMldsa87CTildeWords> pass2_c_tilde{};
  for (size_t i = 0; i < kMldsa87CTildeWords; ++i) {
    sig.data[i] = static_cast<uint32_t>(0xa200 + i);
    pass2_c_tilde[i] = sig.data[i];
  }
  pass2_c_tilde[7] ^= 1;

  ExpectResolveOtbnDesc();
  ExpectReadVerifyPassSuccess(sig.data);
  ExpectPoisonPass2Outputs(sig.data);
  ExpectWriteMldsaVerifyMode();
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                        rom_test::kMockMldsa87OtbnDesc.sym_sig_c_tilde,
                        sig.data, kSigverifyMldsa87SigWords);
  ExpectOtbnExecuteStart();
  ExpectReadVerifyPassSuccess(pass2_c_tilde.data());
  ExpectCleanupDmem();

  uint32_t flash_exec = kSigverifySpxDisabledOtp;
  EXPECT_EQ(
      sigverify_mldsa87_verify_finish(&sig, kHardenedBoolTrue, &flash_exec),
      kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(flash_exec, kSigverifySpxDisabledOtp ^ UINT32_MAX);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, kScOtbnSecMmioExecute);
}

TEST_F(MldsaVerifyTest, VerifyFinishDoubleVerifyPass2BadStatusFailsClosed) {
  sigverify_mldsa87_signature_t sig{};
  for (size_t i = 0; i < kMldsa87CTildeWords; ++i) {
    sig.data[i] = static_cast<uint32_t>(0xa300 + i);
  }

  ExpectResolveOtbnDesc();
  ExpectReadVerifyPassSuccess(sig.data);
  ExpectPoisonPass2Outputs(sig.data);
  ExpectWriteMldsaVerifyMode();
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET,
                        rom_test::kMockMldsa87OtbnDesc.sym_sig_c_tilde,
                        sig.data, kSigverifyMldsa87SigWords);
  ExpectOtbnExecuteStart();
  ExpectOtbnCmdFinish();
  EXPECT_ABS_READ32(otbn_base_ + OTBN_DMEM_REG_OFFSET +
                        rom_test::kMockMldsa87OtbnDesc.sym_verify_res_ok,
                    kMldsa87StatusFail);
  EXPECT_ABS_READ32(otbn_base_ + OTBN_DMEM_REG_OFFSET +
                        rom_test::kMockMldsa87OtbnDesc.sym_verify_res_ok,
                    kMldsa87StatusFail);
  ExpectCleanupDmem();

  uint32_t flash_exec = kSigverifySpxDisabledOtp;
  EXPECT_EQ(
      sigverify_mldsa87_verify_finish(&sig, kHardenedBoolTrue, &flash_exec),
      kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(flash_exec, kSigverifySpxDisabledOtp ^ UINT32_MAX);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, kScOtbnSecMmioExecute);
}

TEST_F(MldsaVerifyTest, VerifyFinishResolveDescFailureCleansUp) {
  sigverify_mldsa87_signature_t sig{};

  ExpectResolveOtbnDesc(kErrorSigverifyBadMldsaOtbnDesc);
  ExpectCleanupDmem();
  uint32_t flash_exec = kSigverifySpxSuccess;
  EXPECT_EQ(
      sigverify_mldsa87_verify_finish(&sig, kHardenedBoolFalse, &flash_exec),
      kErrorSigverifyBadMldsaOtbnDesc);
  EXPECT_EQ(flash_exec, kSigverifySpxSuccess ^ UINT32_MAX);
}

TEST_F(MldsaVerifyTest, VerifyFinishNullAndInvalidDoubleVerifyCleanUp) {
  sigverify_mldsa87_signature_t sig{};

  // `flash_exec == nullptr` while OTBN is still executing waits for idle before
  // wiping DMEM.
  EXPECT_ABS_READ32(otbn_base_ + OTBN_STATUS_REG_OFFSET,
                    kScOtbnStatusBusyExecute);
  ExpectOtbnBusyWaitIdle();
  ExpectOtbnCmdRun(kScOtbnCmdSecWipeDmem);
  EXPECT_EQ(sigverify_mldsa87_verify_finish(&sig, kHardenedBoolFalse, nullptr),
            kErrorSigverifyBadMldsaSignature);

  // `sig == nullptr` flips `flash_exec` and cleans up DMEM.
  ExpectCleanupDmem();
  uint32_t flash_exec = kSigverifySpxSuccess;
  EXPECT_EQ(
      sigverify_mldsa87_verify_finish(nullptr, kHardenedBoolFalse, &flash_exec),
      kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(flash_exec, kSigverifySpxSuccess ^ UINT32_MAX);

  // Invalid `double_verify` encoding fails closed and cleans up DMEM.
  ExpectCleanupDmem();
  flash_exec = kSigverifySpxSuccess;
  EXPECT_EQ(sigverify_mldsa87_verify_finish(
                &sig, static_cast<hardened_bool_t>(0), &flash_exec),
            kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(flash_exec, kSigverifySpxSuccess ^ UINT32_MAX);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 0u);
}

TEST_F(MldsaVerifyTest, VerifyFinishBadCTildeAndBadOk) {
  sigverify_mldsa87_signature_t sig{};
  for (size_t i = 0; i < kMldsa87CTildeWords; ++i) {
    sig.data[i] = static_cast<uint32_t>(0xb000 + i);
  }

  // Case 1: c_tilde_prime mismatch even when both ok reads equal
  // `kMldsa87StatusOk`.
  ExpectResolveOtbnDesc();
  ExpectOtbnCmdFinish();
  EXPECT_ABS_READ32(otbn_base_ + OTBN_DMEM_REG_OFFSET +
                        rom_test::kMockMldsa87OtbnDesc.sym_verify_res_ok,
                    kMldsa87StatusOk);
  EXPECT_ABS_READ32(otbn_base_ + OTBN_DMEM_REG_OFFSET +
                        rom_test::kMockMldsa87OtbnDesc.sym_verify_res_ok,
                    kMldsa87StatusOk);
  for (size_t i = 0; i < kMldsa87CTildeWords; ++i) {
    EXPECT_ABS_READ32(
        otbn_base_ + OTBN_DMEM_REG_OFFSET +
            rom_test::kMockMldsa87OtbnDesc.sym_verify_res_c_tilde_prime + i * 4,
        i == 5 ? (sig.data[i] ^ 1) : sig.data[i]);
  }
  ExpectCleanupDmem();

  uint32_t flash_exec = 0;
  EXPECT_EQ(
      sigverify_mldsa87_verify_finish(&sig, kHardenedBoolFalse, &flash_exec),
      kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(flash_exec, UINT32_MAX);

  // Case 2: early OTBN rejection (`kMldsa87StatusFail`) with an all-zero
  // signature skips reading `c_tilde_prime`, wipes DMEM, and fails closed.
  sigverify_mldsa87_signature_t zero_sig{};
  ExpectResolveOtbnDesc();
  ExpectOtbnCmdFinish();
  EXPECT_ABS_READ32(otbn_base_ + OTBN_DMEM_REG_OFFSET +
                        rom_test::kMockMldsa87OtbnDesc.sym_verify_res_ok,
                    kMldsa87StatusFail);
  EXPECT_ABS_READ32(otbn_base_ + OTBN_DMEM_REG_OFFSET +
                        rom_test::kMockMldsa87OtbnDesc.sym_verify_res_ok,
                    kMldsa87StatusFail);
  ExpectCleanupDmem();

  flash_exec = kSigverifySpxSuccess;
  EXPECT_EQ(sigverify_mldsa87_verify_finish(&zero_sig, kHardenedBoolTrue,
                                            &flash_exec),
            kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(flash_exec, kSigverifySpxSuccess ^ UINT32_MAX);

  // Case 3: first `ok` read matches but second fails (single-read glitch).
  ExpectResolveOtbnDesc();
  ExpectOtbnCmdFinish();
  EXPECT_ABS_READ32(otbn_base_ + OTBN_DMEM_REG_OFFSET +
                        rom_test::kMockMldsa87OtbnDesc.sym_verify_res_ok,
                    kMldsa87StatusOk);
  EXPECT_ABS_READ32(otbn_base_ + OTBN_DMEM_REG_OFFSET +
                        rom_test::kMockMldsa87OtbnDesc.sym_verify_res_ok,
                    kMldsa87StatusFail);
  ExpectCleanupDmem();

  flash_exec = kSigverifySpxSuccess;
  EXPECT_EQ(sigverify_mldsa87_verify_finish(&zero_sig, kHardenedBoolFalse,
                                            &flash_exec),
            kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(flash_exec, kSigverifySpxSuccess ^ UINT32_MAX);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 0u);
}

TEST_F(MldsaVerifyTest, VerifyFinishRejectsNonZeroPadding) {
  sigverify_mldsa87_signature_t sig{};
  for (size_t i = 0; i < kMldsa87CTildeWords; ++i) {
    sig.data[i] = static_cast<uint32_t>(0xc000 + i);
  }
  reinterpret_cast<uint8_t *>(sig.data)[kSigverifyMldsa87SigBytes] = 0x80;

  ExpectResolveOtbnDesc();
  ExpectReadVerifyPassSuccess(sig.data);
  ExpectCleanupDmem();

  uint32_t flash_exec = kSigverifySpxSuccess;
  EXPECT_EQ(
      sigverify_mldsa87_verify_finish(&sig, kHardenedBoolFalse, &flash_exec),
      kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(flash_exec, kSigverifySpxSuccess ^ UINT32_MAX);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 0u);
}

TEST_F(MldsaVerifyTest, VerifyFinishCleanupFailureFailsClosed) {
  sigverify_mldsa87_signature_t sig{};
  for (size_t i = 0; i < kMldsa87CTildeWords; ++i) {
    sig.data[i] = static_cast<uint32_t>(0xd000 + i);
  }

  ExpectResolveOtbnDesc();
  ExpectReadVerifyPassSuccess(sig.data);
  ExpectCleanupDmem(/*wipe_err_bits=*/0, kScOtbnStatusLocked);

  uint32_t flash_exec = kSigverifySpxSuccess;
  EXPECT_EQ(
      sigverify_mldsa87_verify_finish(&sig, kHardenedBoolFalse, &flash_exec),
      kErrorOtbnSecWipeDmemFailed);
  EXPECT_EQ(flash_exec, kSigverifySpxSuccess ^ UINT32_MAX);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 0u);
}

TEST_F(MldsaVerifyTest, VerifyFinishOtbnExecErrorSkipsWipeWhenLocked) {
  sigverify_mldsa87_signature_t sig{};

  ExpectResolveOtbnDesc();
  ExpectOtbnCmdFinish(1 << OTBN_ERR_BITS_FATAL_SOFTWARE_BIT,
                      kScOtbnStatusLocked);
  // Locked OTBN returns `kErrorOtbnUnavailable` from
  // `sc_otbn_busy_wait_for_done` without issuing `CmdSecWipeDmem`, and
  // `kErrorOtbnExecutionFailed` takes precedence.
  ExpectOtbnBusyWaitLocked();

  uint32_t flash_exec = 0;
  EXPECT_EQ(
      sigverify_mldsa87_verify_finish(&sig, kHardenedBoolFalse, &flash_exec),
      kErrorOtbnExecutionFailed);
  EXPECT_EQ(flash_exec, UINT32_MAX);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 0u);
}

}  // namespace
}  // namespace mldsa_verify_unittest
