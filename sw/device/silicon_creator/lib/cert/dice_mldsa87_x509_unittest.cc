// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/cert/dice_mldsa87_x509.h"

#include <cstdint>
#include <cstring>
#include <limits>

#include "gmock/gmock.h"
#include "gtest/gtest.h"
#include "hw/top/dt/keymgr_dpe.h"
#include "hw/top/dt/otbn.h"
#include "hw/top/dt/otp_ctrl.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/mock_abs_mmio.h"
#include "sw/device/silicon_creator/lib/base/imm_cdi0_handoff.h"
#include "sw/device/silicon_creator/lib/base/mock_sec_mmio.h"
#include "sw/device/silicon_creator/lib/cert/dice_chain.h"
#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"
#include "sw/device/silicon_creator/lib/drivers/mock_hmac.h"
#include "sw/device/silicon_creator/lib/drivers/mock_rnd.h"
#include "sw/device/silicon_creator/lib/drivers/mock_rram_ctrl.h"
#include "sw/device/silicon_creator/lib/drivers/otbn.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/mock_attestation_seed.h"
#include "sw/device/silicon_creator/lib/sigverify/mock_mldsa_verify_otbn_app.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/keymgr_dpe_regs.h"
#include "hw/top/otbn_regs.h"
#include "hw/top/otp_ctrl_regs.h"

namespace dice_mldsa87_x509_unittest {
namespace {

using ::testing::NotNull;
using ::testing::SetArgPointee;

constexpr uint32_t kIntrStateDone = 1u << OTBN_INTR_COMMON_DONE_BIT;

class DiceMldsa87X509Test : public rom_test::RomTest {
 protected:
  void SetUp() override {
    std::memset(&imm_cdi0_handoff, 0, sizeof(imm_cdi0_handoff));
  }

  void ExpectSecret2Locked(bool locked) {
    EXPECT_SEC_READ32(otp_base_ + OTP_CTRL_SECRET2_DIGEST_0_REG_OFFSET,
                      locked ? 0x12345678u : 0u);
    EXPECT_SEC_READ32(otp_base_ + OTP_CTRL_SECRET2_DIGEST_1_REG_OFFSET,
                      locked ? 0x9abcdef0u : 0u);
  }

  void ExpectKeymgrStateCheck(sc_keymgr_dpe_state_t state) {
    EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                      KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE);
    EXPECT_ABS_WRITE32(keymgr_base_ + KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                       KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE);
    EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_ERR_CODE_REG_OFFSET, 0);
    EXPECT_ABS_WRITE32(keymgr_base_ + KEYMGR_DPE_ERR_CODE_REG_OFFSET, 0);
    EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_WORKING_STATE_REG_OFFSET,
                      state);
  }

  void ExpectKeymgrClearOtbn() {
    EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                      KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE);
    EXPECT_ABS_WRITE32(keymgr_base_ + KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET,
                       kScKeymgrDPEDestOtbn);
    EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET,
                      kScKeymgrDPEDestOtbn);
    EXPECT_ABS_WRITE32(keymgr_base_ + KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET,
                       KEYMGR_DPE_SIDELOAD_CLEAR_VAL_VALUE_NONE);
  }

  void ExpectOtbnBusyWait(sc_otbn_status_t status = kScOtbnStatusIdle) {
    EXPECT_ABS_READ32(otbn_base_ + OTBN_STATUS_REG_OFFSET, status);
    if (status == kScOtbnStatusIdle) {
      EXPECT_ABS_READ32(otbn_base_ + OTBN_STATUS_REG_OFFSET, status);
    }
  }

  void ExpectOtbnCmdRun(sc_otbn_cmd_t cmd, uint32_t err_bits = 0,
                        sc_otbn_status_t status = kScOtbnStatusIdle) {
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_ERR_BITS_REG_OFFSET, 0);
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_INTR_STATE_REG_OFFSET, kIntrStateDone);
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_CMD_REG_OFFSET, cmd);
    EXPECT_ABS_READ32(otbn_base_ + OTBN_INTR_STATE_REG_OFFSET, kIntrStateDone);
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_INTR_STATE_REG_OFFSET, kIntrStateDone);
    EXPECT_ABS_READ32(otbn_base_ + OTBN_ERR_BITS_REG_OFFSET, err_bits);
    EXPECT_ABS_READ32(otbn_base_ + OTBN_STATUS_REG_OFFSET, status);
    if (err_bits == 0 && status == kScOtbnStatusIdle) {
      EXPECT_ABS_READ32(otbn_base_ + OTBN_STATUS_REG_OFFSET, status);
    }
  }

  void InitActiveDice() {
    ExpectSecret2Locked(true);
    EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_WORKING_STATE_REG_OFFSET,
                      kScKeymgrDPEStateAvailable);
    EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_WORKING_STATE_REG_OFFSET,
                      kScKeymgrDPEStateAvailable);
    ASSERT_EQ(dice_chain_init(), kErrorOk);
  }

  void InitInactiveDice() {
    ExpectSecret2Locked(false);
    ExpectSecret2Locked(false);
    ExpectKeymgrStateCheck(kScKeymgrDPEStateReset);
    ASSERT_EQ(dice_chain_init(), kErrorOk);
  }

  static void ExpectHandoffShredded() {
    const uint32_t shred_word = hardened_memshred_random_word();
    const auto *words = reinterpret_cast<const uint32_t *>(&imm_cdi0_handoff);
    constexpr size_t kNumWords = sizeof(imm_cdi0_handoff) / sizeof(uint32_t);
    for (size_t i = 0; i < kNumWords; ++i) {
      ASSERT_EQ(words[i], shred_word) << "word " << i;
    }
  }

  const uint32_t otp_base_ = dt_otp_ctrl_primary_reg_block(kDtOtpCtrl);
  const uint32_t keymgr_base_ =
      dt_keymgr_dpe_reg_block(kDtKeymgrDpe, kDtKeymgrDpeRegBlockCore);
  const uint32_t otbn_base_ = dt_otbn_primary_reg_block(kDtOtbn);

  rom_test::MockAbsMmio mmio_;
  rom_test::MockSecMmio sec_mmio_;
  rom_test::MockHmac hmac_;
  rom_test::MockRnd rnd_;
  rom_test::MockRramCtrl rram_;
  rom_test::MockAttestationSeed attestation_seed_;
  rom_test::MockMldsaVerifyOtbnApp otbn_app_;
};

TEST_F(DiceMldsa87X509Test, ComputeKeyIdCopiesFirst20BytesOfSha384) {
  sigverify_mldsa87_key_t pk{};
  hmac_sha384_digest_t fake_digest{};
  for (size_t i = 0; i < ARRAYSIZE(fake_digest.digest); ++i) {
    fake_digest.digest[i] = 0x11220000u + static_cast<uint32_t>(i);
  }
  EXPECT_CALL(hmac_, sha384(pk.data, sizeof(pk.data), NotNull()))
      .WillOnce(SetArgPointee<2>(fake_digest));

  cert_key_id_t key_id{};
  dice_mldsa87_compute_key_id(&pk, &key_id);
  EXPECT_EQ(std::memcmp(key_id, fake_digest.digest, sizeof(key_id)), 0);
}

TEST_F(DiceMldsa87X509Test, CertBuildRejectsInvalidBuffersAndOverlap) {
  hmac_digest_t meas{};
  cert_key_id_t key_id{};
  alignas(4) uint8_t big_buf[sizeof(dice_mldsa87_workspace_t) +
                             kImmCdi0HandoffMaxCertBytes + 16] = {0};
  auto *ws = reinterpret_cast<dice_mldsa87_workspace_t *>(big_buf);
  uint8_t *disjoint_buf = big_buf + sizeof(dice_mldsa87_workspace_t);
  size_t valid_len = kImmCdi0HandoffMaxCertBytes;
  size_t short_len = kImmCdi0HandoffMaxCertBytes - 1;
  size_t wrap_len = std::numeric_limits<size_t>::max();

  // CDI_0 null arguments, undersized buffer, misalignment, wraparound, overlap.
  EXPECT_EQ(dice_mldsa87_cdi_0_cert_build(nullptr, 0, &key_id, 1, ws,
                                          disjoint_buf, &valid_len),
            kErrorDiceInternal);
  EXPECT_EQ(dice_mldsa87_cdi_0_cert_build(&meas, 0, nullptr, 1, ws,
                                          disjoint_buf, &valid_len),
            kErrorDiceInternal);
  EXPECT_EQ(dice_mldsa87_cdi_0_cert_build(&meas, 0, &key_id, 1, nullptr,
                                          disjoint_buf, &valid_len),
            kErrorDiceInternal);
  EXPECT_EQ(dice_mldsa87_cdi_0_cert_build(&meas, 0, &key_id, 1, ws, nullptr,
                                          &valid_len),
            kErrorDiceInternal);
  EXPECT_EQ(dice_mldsa87_cdi_0_cert_build(&meas, 0, &key_id, 1, ws,
                                          disjoint_buf, nullptr),
            kErrorDiceInternal);
  EXPECT_EQ(dice_mldsa87_cdi_0_cert_build(&meas, 0, &key_id, 1, ws,
                                          disjoint_buf, &short_len),
            kErrorDiceInternal);
  EXPECT_EQ(dice_mldsa87_cdi_0_cert_build(&meas, 0, &key_id, 1, ws,
                                          disjoint_buf + 2, &valid_len),
            kErrorDiceInternal);
  EXPECT_EQ(dice_mldsa87_cdi_0_cert_build(&meas, 0, &key_id, 1, ws,
                                          disjoint_buf, &wrap_len),
            kErrorDiceInternal);
  // Exact and partial overlap with `workspace`.
  EXPECT_EQ(dice_mldsa87_cdi_0_cert_build(&meas, 0, &key_id, 1, ws, big_buf,
                                          &valid_len),
            kErrorDiceInternal);
  EXPECT_EQ(dice_mldsa87_cdi_0_cert_build(&meas, 0, &key_id, 1, ws,
                                          disjoint_buf - 4, &valid_len),
            kErrorDiceInternal);

  // CDI_1 null arguments and overlap checks.
  EXPECT_EQ(dice_mldsa87_cdi_1_cert_build(nullptr, &meas, &meas, 0,
                                          kOwnerAppDomainProd, &key_id, 2, ws,
                                          disjoint_buf, &valid_len),
            kErrorDiceInternal);
  EXPECT_EQ(dice_mldsa87_cdi_1_cert_build(&meas, nullptr, &meas, 0,
                                          kOwnerAppDomainProd, &key_id, 2, ws,
                                          disjoint_buf, &valid_len),
            kErrorDiceInternal);
  EXPECT_EQ(dice_mldsa87_cdi_1_cert_build(&meas, &meas, nullptr, 0,
                                          kOwnerAppDomainProd, &key_id, 2, ws,
                                          disjoint_buf, &valid_len),
            kErrorDiceInternal);
  EXPECT_EQ(
      dice_mldsa87_cdi_1_cert_build(&meas, &meas, &meas, 0, kOwnerAppDomainProd,
                                    nullptr, 2, ws, disjoint_buf, &valid_len),
      kErrorDiceInternal);
  EXPECT_EQ(dice_mldsa87_cdi_1_cert_build(&meas, &meas, &meas, 0,
                                          kOwnerAppDomainProd, &key_id, 2, ws,
                                          disjoint_buf - 4, &valid_len),
            kErrorDiceInternal);
}

TEST_F(DiceMldsa87X509Test, InitDegradedSecret2UnlockedRejectsNonResetDpe) {
  ExpectSecret2Locked(false);
  ExpectSecret2Locked(false);
  ExpectKeymgrStateCheck(kScKeymgrDPEStateAvailable);
  EXPECT_EQ(dice_chain_init(), kErrorKeymgrInternal);
}

TEST_F(DiceMldsa87X509Test, InitLockedSecret2RejectsNonAvailableDpe) {
  ExpectSecret2Locked(true);
  EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_WORKING_STATE_REG_OFFSET,
                    kScKeymgrDPEStateReset);
  EXPECT_EQ(dice_chain_init(), kErrorDiceKeymgrSlotInvalid);
}

TEST_F(DiceMldsa87X509Test, InactiveDiceSkipsStagesAndShredsHandoff) {
  InitInactiveDice();

  // Populate handoff with dirty magic; inactive `rom_ext_check` must not write
  // RRAM and must still shred all of `imm_cdi0_handoff`.
  imm_cdi0_handoff.magic = kImmCdi0HandoffMagic;
  imm_cdi0_handoff.flags = kImmCdi0HandoffFlagDirty;
  imm_cdi0_handoff.cert_len = 64;

  ExpectSecret2Locked(false);
  ExpectKeymgrStateCheck(kScKeymgrDPEStateReset);
  EXPECT_EQ(dice_chain_rom_ext_check(), kErrorOk);
  ExpectHandoffShredded();

  ExpectSecret2Locked(false);
  ExpectKeymgrStateCheck(kScKeymgrDPEStateReset);
  EXPECT_EQ(dice_chain_immutable_section_check(), kErrorOk);
}

TEST_F(DiceMldsa87X509Test, RomExtCheckRejectsOversizedHandoffAndShreds) {
  InitActiveDice();

  imm_cdi0_handoff.magic = kImmCdi0HandoffMagic;
  imm_cdi0_handoff.flags = kImmCdi0HandoffFlagDirty;
  imm_cdi0_handoff.cert_len = kImmCdi0HandoffMaxCertBytes + 1;
  imm_cdi0_handoff.cert[0] = 0x30;

  EXPECT_EQ(dice_chain_rom_ext_check(), kErrorDiceCertSlotCorrupted);
  ExpectHandoffShredded();
}

TEST_F(DiceMldsa87X509Test, FlushNvmSkipsImemWipeWhenDmemWipeLocksOtbn) {
  InitActiveDice();
  imm_cdi0_handoff.magic = kImmCdi0HandoffMagic;

  ::testing::InSequence seq;
  ExpectKeymgrClearOtbn();
  ExpectOtbnBusyWait(kScOtbnStatusIdle);
  // DMEM wipe fails and locks OTBN; `otbn_cleanup_best_effort()` must NOT issue
  // `kScOtbnCmdSecWipeImem` afterward.
  ExpectOtbnCmdRun(kScOtbnCmdSecWipeDmem, /*err_bits=*/0x8,
                   kScOtbnStatusLocked);

  EXPECT_EQ(dice_chain_flush_nvm(), kErrorOk);
  ExpectHandoffShredded();
}

TEST_F(DiceMldsa87X509Test, FlushNvmWipesBothDmemAndImemWhenIdle) {
  InitActiveDice();

  ::testing::InSequence seq;
  ExpectKeymgrClearOtbn();
  ExpectOtbnBusyWait(kScOtbnStatusIdle);
  ExpectOtbnCmdRun(kScOtbnCmdSecWipeDmem);
  ExpectOtbnCmdRun(kScOtbnCmdSecWipeImem);

  EXPECT_EQ(dice_chain_flush_nvm(), kErrorOk);
  ExpectHandoffShredded();
}

}  // namespace
}  // namespace dice_mldsa87_x509_unittest
