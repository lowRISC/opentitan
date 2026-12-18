// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/cert/otbn_mldsa_attest.h"

#include <array>
#include <cstdint>
#include <cstring>

#include "gtest/gtest.h"
#include "hw/top/dt/aon_timer.h"
#include "hw/top/dt/keymgr_dpe.h"
#include "hw/top/dt/kmac.h"
#include "hw/top/dt/otbn.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/mock_abs_mmio.h"
#include "sw/device/lib/base/mock_crc32.h"
#include "sw/device/silicon_creator/lib/attestation.h"
#include "sw/device/silicon_creator/lib/base/mock_sec_mmio.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/mock_hmac.h"
#include "sw/device/silicon_creator/lib/drivers/mock_rnd.h"
#include "sw/device/silicon_creator/lib/mock_attestation_seed.h"
#include "sw/device/silicon_creator/lib/sigverify/mock_mldsa_verify_otbn_app.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/aon_timer_regs.h"
#include "hw/top/keymgr_dpe_regs.h"
#include "hw/top/kmac_regs.h"
#include "hw/top/otbn_regs.h"

namespace otbn_mldsa_attest_unittest {
namespace {
using ::testing::_;
using ::testing::DoAll;
using ::testing::NotNull;
using ::testing::Return;
using ::testing::SetArgPointee;

constexpr uint32_t kIntrStateDone = 1u << OTBN_INTR_COMMON_DONE_BIT;
constexpr uint32_t kSigPoisonWord = 0xa5a5a5a5;
constexpr size_t kMldsa87SigZWords = 4480 / sizeof(uint32_t);
constexpr size_t kMldsa87SigHWords =
    kSigverifyMldsa87SigWords - kMldsa87CTildeWords - kMldsa87SigZWords;

const uint32_t kFakeImem[2] = {0x11111111, 0x22222222};
const uint32_t kFakeDmem[1] = {0x33333333};

constexpr mldsa87_otbn_desc_t kFakeDesc = {
    .magic = kMldsa87OtbnDescMagic,
    .version = kMldsa87OtbnDescVersion1,
    .size = sizeof(mldsa87_otbn_desc_t),
    .flags = kMldsa87OtbnFlagKeygenSideload,
    .imm_base_addr = 0,
    .app = {
        .imem_start = kFakeImem,
        .imem_end = kFakeImem + 2,
        .dmem_data_start = kFakeDmem,
        .dmem_data_end = kFakeDmem + 1,
        .dmem_data_start_addr = 0x0,
    },
    .sym_mode = 0x100,
    .sym_pk_rho = 0x200,
    .sym_sig_c_tilde = 0x1000,
    .sym_mu = 0x2800,
    .sym_verify_res_ok = 0x2900,
    .sym_verify_res_c_tilde_prime = 0x2940,
    .sym_sk_tr = 0x2a80,
    .sym_keygen_xi_share0 = 0x2a00,
    .sym_sig_z = 0x1040,
    .sym_sig_h = 0x21c0,
    .reserved = {0, 0, 0, 0},
};

constexpr sc_keymgr_dpe_diversification_t kTestDiv = {
    .salt = {1, 2, 3, 4, 5, 6, 7, 8},
    .sel_src_slot = 0,
    .version = 3,
};

struct FakeTbsCtx {
  cert_key_id_t seen_issuer_key_id{};
  rom_error_t ret = kErrorOk;
  size_t out_len = 4;
  bool invoked = false;
};

rom_error_t FakeBuildTbs(const cert_key_id_t *issuer_key_id, void *ctx,
                         uint8_t *tbs_buf, size_t *tbs_len) {
  auto *tbs_ctx = static_cast<FakeTbsCtx *>(ctx);
  tbs_ctx->invoked = true;
  std::memcpy(tbs_ctx->seen_issuer_key_id, *issuer_key_id,
              sizeof(*issuer_key_id));
  if (tbs_ctx->ret != kErrorOk) {
    return tbs_ctx->ret;
  }
  if (tbs_ctx->out_len <= *tbs_len) {
    for (size_t i = 0; i < tbs_ctx->out_len; ++i) {
      tbs_buf[i] = static_cast<uint8_t>(0x40 + i);
    }
  }
  *tbs_len = tbs_ctx->out_len;
  return kErrorOk;
}

class OtbnMldsaAttestTest : public rom_test::RomTest {
 protected:
  void SetUp() override { sec_mmio_ctx = {}; }

  void ExpectOtbnBusyWait(sc_otbn_status_t status = kScOtbnStatusIdle) {
    EXPECT_ABS_READ32(otbn_base_ + OTBN_STATUS_REG_OFFSET, status);
    if (status == kScOtbnStatusIdle) {
      EXPECT_ABS_READ32(otbn_base_ + OTBN_STATUS_REG_OFFSET, status);
    }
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

  void ExpectOtbnCmdRun(sc_otbn_cmd_t cmd, uint32_t err_bits = 0,
                        sc_otbn_status_t status = kScOtbnStatusIdle) {
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_ERR_BITS_REG_OFFSET, 0);
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_INTR_STATE_REG_OFFSET, kIntrStateDone);
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_CMD_REG_OFFSET, cmd);
    ExpectOtbnCmdFinish(err_bits, status);
  }

  void ExpectOtbnWritePublic(uint32_t reg_offset, sc_otbn_addr_t dest,
                             const uint32_t *src, size_t num_words) {
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, 0);
    EXPECT_CALL(crc32_, Init(NotNull()));
    for (size_t i = 0; i < num_words; ++i) {
      EXPECT_ABS_WRITE32(otbn_base_ + reg_offset + dest + i * 4, src[i]);
      EXPECT_CALL(crc32_, Add32(NotNull(), src[i]));
      EXPECT_CALL(crc32_, Add8(NotNull(), _));
      EXPECT_CALL(crc32_, Add8(NotNull(), _));
    }
    constexpr uint32_t kCrc = 0x12345678;
    EXPECT_CALL(crc32_, Finish(NotNull())).WillOnce(Return(kCrc));
    EXPECT_ABS_READ32(otbn_base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, kCrc);
  }

  void ExpectOtbnDmemWriteSeed(sc_otbn_addr_t dest, const uint32_t *seed,
                               size_t num_words) {
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, 0);
    EXPECT_CALL(crc32_, Init(NotNull()));
    EXPECT_CALL(rnd_, Uint32()).WillOnce(Return(0));
    for (size_t i = 0; i < num_words; ++i) {
      EXPECT_ABS_WRITE32(otbn_base_ + OTBN_DMEM_REG_OFFSET + dest + i * 4,
                         seed[i]);
      EXPECT_CALL(crc32_, Add32(NotNull(), seed[i]));
      EXPECT_CALL(crc32_, Add8(NotNull(), _));
      EXPECT_CALL(crc32_, Add8(NotNull(), _));
    }
    constexpr uint32_t kCrc = 0x23456789;
    EXPECT_CALL(crc32_, Finish(NotNull())).WillOnce(Return(kCrc));
    EXPECT_ABS_READ32(otbn_base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, kCrc);
  }

  void ExpectOtbnDmemSet(sc_otbn_addr_t dest, size_t num_words,
                         uint32_t value) {
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, 0);
    EXPECT_CALL(crc32_, Init(NotNull()));
    for (size_t i = 0; i < num_words; ++i) {
      EXPECT_ABS_WRITE32(otbn_base_ + OTBN_DMEM_REG_OFFSET + dest + i * 4,
                         value);
      EXPECT_CALL(crc32_, Add32(NotNull(), value));
      EXPECT_CALL(crc32_, Add8(NotNull(), _));
      EXPECT_CALL(crc32_, Add8(NotNull(), _));
    }
    constexpr uint32_t kCrc = 0x3456789a;
    EXPECT_CALL(crc32_, Finish(NotNull())).WillOnce(Return(kCrc));
    EXPECT_ABS_READ32(otbn_base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, kCrc);
  }

  void ExpectOtbnDmemRead(sc_otbn_addr_t src, const uint32_t *values,
                          size_t num_words) {
    for (size_t i = 0; i < num_words; ++i) {
      EXPECT_ABS_READ32(otbn_base_ + OTBN_DMEM_REG_OFFSET + src + i * 4,
                        values[i]);
    }
  }

  void ExpectOtbnLoadApp() {
    ExpectOtbnBusyWait();
    ExpectOtbnCmdRun(kScOtbnCmdSecWipeDmem);
    ExpectOtbnCmdRun(kScOtbnCmdSecWipeImem);
    ExpectOtbnWritePublic(OTBN_IMEM_REG_OFFSET, 0, kFakeImem, 2);
    ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET, 0, kFakeDmem, 1);
  }

  void ExpectOtbnExecute(uint32_t err_bits = 0,
                         sc_otbn_status_t status = kScOtbnStatusIdle) {
    ExpectOtbnBusyWait();
    EXPECT_SEC_WRITE32(otbn_base_ + OTBN_CTRL_REG_OFFSET,
                       1u << OTBN_CTRL_SOFTWARE_ERRS_FATAL_BIT);
    ExpectOtbnCmdRun(kScOtbnCmdExecute, err_bits, status);
  }

  void ExpectWatchdogPet() {
    EXPECT_ABS_WRITE32(aon_timer_base_ + AON_TIMER_WDOG_COUNT_REG_OFFSET, 0);
  }

  void ExpectKeymgrGenerateOtbn(uint32_t expected_src_slot,
                                const sc_keymgr_dpe_diversification_t &div) {
    // expected_state_check(kScKeymgrDPEStateAvailable)
    EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                      KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE);
    EXPECT_ABS_WRITE32(keymgr_base_ + KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                       KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE);
    EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_ERR_CODE_REG_OFFSET, 0);
    EXPECT_ABS_WRITE32(keymgr_base_ + KEYMGR_DPE_ERR_CODE_REG_OFFSET, 0);
    EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_WORKING_STATE_REG_OFFSET,
                      kScKeymgrDPEStateAvailable);
    // ensure_kmac_configured(): select KMAC KDF engine matching Earl Grey.
    EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_KDF_ENGINE_SHADOWED_REG_OFFSET,
                      kScKeymgrDPEKdfEngineKmac);
    ExpectKmacKeymgrConfigure();
    // Version + salt.
    EXPECT_ABS_WRITE32(keymgr_base_ + KEYMGR_DPE_KEY_VERSION_REG_OFFSET,
                       div.version);
    for (size_t i = 0; i < kScKeymgrDPESaltNumWords; ++i) {
      EXPECT_ABS_WRITE32(
          keymgr_base_ + KEYMGR_DPE_SALT_0_REG_OFFSET + i * sizeof(uint32_t),
          div.salt[i]);
    }
    // Control register (must select `expected_src_slot` and OTBN dest).
    uint32_t ctrl = 0;
    ctrl = bitfield_field32_write(
        ctrl, KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_FIELD,
        KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_GENERATE_HW_OUTPUT);
    ctrl = bitfield_field32_write(
        ctrl, KEYMGR_DPE_CONTROL_SHADOWED_DEST_SEL_FIELD, kScKeymgrDPEDestOtbn);
    ctrl = bitfield_field32_write(
        ctrl, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_SRC_SEL_FIELD,
        expected_src_slot);
    ctrl = bitfield_field32_write(
        ctrl, KEYMGR_DPE_CONTROL_SHADOWED_SLOT_DST_SEL_FIELD, 0);
    ctrl = bitfield_bit32_write(ctrl,
                                KEYMGR_DPE_CONTROL_SHADOWED_SW_BINDING_ONLY_BIT,
                                kScKeymgrDPEUseAdditionalHwBinding);
    EXPECT_ABS_WRITE32_SHADOWED(
        keymgr_base_ + KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET, ctrl);
    EXPECT_ABS_WRITE32(keymgr_base_ + KEYMGR_DPE_START_REG_OFFSET,
                       1u << KEYMGR_DPE_START_EN_BIT);
    EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                      KEYMGR_DPE_OP_STATUS_STATUS_VALUE_DONE_SUCCESS);
    EXPECT_ABS_WRITE32(keymgr_base_ + KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                       KEYMGR_DPE_OP_STATUS_STATUS_VALUE_DONE_SUCCESS);
  }

  void ExpectKeymgrClearOtbn(bool fail_readback = false) {
    EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                      KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE);
    EXPECT_ABS_WRITE32(keymgr_base_ + KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET,
                       kScKeymgrDPEDestOtbn);
    EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET,
                      fail_readback ? 0 : kScKeymgrDPEDestOtbn);
    if (!fail_readback) {
      EXPECT_ABS_WRITE32(keymgr_base_ + KEYMGR_DPE_SIDELOAD_CLEAR_REG_OFFSET,
                         KEYMGR_DPE_SIDELOAD_CLEAR_VAL_VALUE_NONE);
    }
  }

  void ExpectCleanupOtbnDmem(bool otbn_locked = false) {
    if (otbn_locked) {
      ExpectOtbnBusyWait(kScOtbnStatusLocked);
    } else {
      ExpectOtbnBusyWait(kScOtbnStatusIdle);
      ExpectOtbnCmdRun(kScOtbnCmdSecWipeDmem);
    }
  }

  void ExpectKmacPoll(uint32_t flag) {
    EXPECT_ABS_READ32(kmac_base_ + KMAC_INTR_STATE_REG_OFFSET, 0);
    EXPECT_ABS_READ32(kmac_base_ + KMAC_STATUS_REG_OFFSET, 1u << flag);
  }

  void ExpectKmacKeymgrConfigure() {
    ExpectKmacPoll(KMAC_STATUS_SHA3_IDLE_BIT);
    uint32_t entropy_cfg =
        (KMAC_ENTROPY_CFG_SHADOWED_ENTROPY_MODE_VALUE_EDN_MODE
         << KMAC_ENTROPY_CFG_SHADOWED_ENTROPY_MODE_BIT) |
        (128u << KMAC_ENTROPY_CFG_SHADOWED_EDN_MODE_REFRESH_THRESHOLD_OFFSET);
    EXPECT_ABS_WRITE32_SHADOWED(
        kmac_base_ + KMAC_ENTROPY_CFG_SHADOWED_REG_OFFSET, entropy_cfg);
    uint32_t cfg =
        (KMAC_CFG_SHADOWED_KSTRENGTH_VALUE_L256
         << KMAC_CFG_SHADOWED_KSTRENGTH_OFFSET) |
        (KMAC_CFG_SHADOWED_MODE_VALUE_SHAKE << KMAC_CFG_SHADOWED_MODE_OFFSET) |
        (1u << KMAC_CFG_SHADOWED_SIDELOAD_BIT) |
        (1u << KMAC_CFG_SHADOWED_MSG_MASK_BIT);
    EXPECT_ABS_WRITE32_SHADOWED(kmac_base_ + KMAC_CFG_SHADOWED_REG_OFFSET, cfg);
    ExpectKmacPoll(KMAC_STATUS_ENTROPY_READY_BIT);
  }

  void ExpectMldsaMu(const std::array<uint32_t, kMldsa87TrWords> &tr,
                     const uint8_t *tbs, size_t tbs_len,
                     const std::array<uint32_t, kMldsa87MuWords> &mu_out) {
    // kmac_shake256_configure
    ExpectKmacPoll(KMAC_STATUS_SHA3_IDLE_BIT);
    uint32_t entropy_cfg =
        (KMAC_ENTROPY_CFG_SHADOWED_ENTROPY_MODE_VALUE_EDN_MODE
         << KMAC_ENTROPY_CFG_SHADOWED_ENTROPY_MODE_BIT) |
        (128u << KMAC_ENTROPY_CFG_SHADOWED_EDN_MODE_REFRESH_THRESHOLD_OFFSET);
    EXPECT_ABS_WRITE32_SHADOWED(
        kmac_base_ + KMAC_ENTROPY_CFG_SHADOWED_REG_OFFSET, entropy_cfg);
    uint32_t cfg =
        (KMAC_CFG_SHADOWED_KSTRENGTH_VALUE_L256
         << KMAC_CFG_SHADOWED_KSTRENGTH_OFFSET) |
        (KMAC_CFG_SHADOWED_MODE_VALUE_SHAKE << KMAC_CFG_SHADOWED_MODE_OFFSET);
    EXPECT_ABS_WRITE32_SHADOWED(kmac_base_ + KMAC_CFG_SHADOWED_REG_OFFSET, cfg);
    ExpectKmacPoll(KMAC_STATUS_ENTROPY_READY_BIT);
    // kmac_shake256_start
    ExpectKmacPoll(KMAC_STATUS_SHA3_IDLE_BIT);
    EXPECT_ABS_WRITE32(kmac_base_ + KMAC_CMD_REG_OFFSET,
                       KMAC_CMD_CMD_VALUE_START << KMAC_CMD_CMD_OFFSET);
    ExpectKmacPoll(KMAC_STATUS_SHA3_ABSORB_BIT);
    // tr (16 words)
    for (uint32_t w : tr) {
      EXPECT_ABS_WRITE32(kmac_base_ + KMAC_MSG_FIFO_REG_OFFSET, w);
    }
    // domain_and_len = {0x00, 0x00} (2 bytes)
    EXPECT_ABS_WRITE8(kmac_base_ + KMAC_MSG_FIFO_REG_OFFSET, 0x00);
    EXPECT_ABS_WRITE8(kmac_base_ + KMAC_MSG_FIFO_REG_OFFSET, 0x00);
    // tbs (4-byte aligned word in tests)
    ASSERT_EQ(tbs_len % 4, 0u);
    for (size_t i = 0; i < tbs_len; i += 4) {
      uint32_t word = 0;
      std::memcpy(&word, tbs + i, 4);
      EXPECT_ABS_WRITE32(kmac_base_ + KMAC_MSG_FIFO_REG_OFFSET, word);
    }
    // squeeze
    EXPECT_ABS_WRITE32(kmac_base_ + KMAC_CMD_REG_OFFSET,
                       KMAC_CMD_CMD_VALUE_PROCESS << KMAC_CMD_CMD_OFFSET);
    ExpectKmacPoll(KMAC_STATUS_SHA3_SQUEEZE_BIT);
    for (size_t i = 0; i < mu_out.size(); ++i) {
      EXPECT_ABS_READ32(kmac_base_ + KMAC_STATE_REG_OFFSET + i * 4, mu_out[i]);
      EXPECT_ABS_READ32(kmac_base_ + KMAC_STATE_REG_OFFSET +
                            KMAC_STATE_SIZE_BYTES / 2 + i * 4,
                        0);
    }
    ExpectKmacPoll(KMAC_STATUS_SHA3_SQUEEZE_BIT);
    EXPECT_ABS_WRITE32(kmac_base_ + KMAC_CMD_REG_OFFSET,
                       KMAC_CMD_CMD_VALUE_DONE << KMAC_CMD_CMD_OFFSET);
  }

  void ExpectRunKeygenSideload(
      uint32_t dpe_slot, uint32_t seed_idx, const std::array<uint32_t, 8> &seed,
      uint32_t exec_err_bits = 0,
      sc_otbn_status_t exec_status = kScOtbnStatusIdle) {
    EXPECT_ABS_READ32(keymgr_base_ + KEYMGR_DPE_KDF_ENGINE_SHADOWED_REG_OFFSET,
                      kScKeymgrDPEKdfEngineKmac);
    EXPECT_CALL(attestation_seed_, KeygenSeed(seed_idx, NotNull()))
        .WillOnce([seed](uint32_t, uint32_t *out) {
          std::memcpy(out, seed.data(), seed.size() * sizeof(uint32_t));
          return kErrorOk;
        });
    ExpectOtbnLoadApp();
    uint32_t mode = kMldsa87ModeKeygenSideload;
    ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET, kFakeDesc.sym_mode, &mode, 1);
    ExpectOtbnDmemWriteSeed(kFakeDesc.sym_keygen_xi_share0, seed.data(), 8);
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, 0);
    ExpectWatchdogPet();
    ExpectKeymgrGenerateOtbn(dpe_slot, kTestDiv);
    ExpectOtbnExecute(exec_err_bits, exec_status);
  }

  void ExpectReadSignature(const sigverify_mldsa87_signature_t &sig) {
    ExpectOtbnDmemRead(kFakeDesc.sym_sig_c_tilde, sig.data,
                       kMldsa87CTildeWords);
    ExpectOtbnDmemRead(kFakeDesc.sym_sig_z, sig.data + kMldsa87CTildeWords,
                       kMldsa87SigZWords);
    ExpectOtbnDmemRead(kFakeDesc.sym_sig_h,
                       sig.data + kMldsa87CTildeWords + kMldsa87SigZWords,
                       kMldsa87SigHWords);
  }

  void ExpectPoisonSignature() {
    ExpectOtbnDmemSet(kFakeDesc.sym_sig_c_tilde, kMldsa87CTildeWords,
                      kSigPoisonWord);
    ExpectOtbnDmemSet(kFakeDesc.sym_sig_z, kMldsa87SigZWords, kSigPoisonWord);
    ExpectOtbnDmemSet(kFakeDesc.sym_sig_h, kMldsa87SigHWords, kSigPoisonWord);
    EXPECT_ABS_WRITE32(otbn_base_ + OTBN_INSN_CNT_REG_OFFSET, 0);
  }

  static sigverify_mldsa87_signature_t MakeValidSignature(
      uint32_t base = 0x10) {
    sigverify_mldsa87_signature_t sig{};
    for (size_t i = 0; i < kSigverifyMldsa87SigWords; ++i) {
      sig.data[i] = base + static_cast<uint32_t>(i);
    }
    reinterpret_cast<uint8_t *>(sig.data)[kSigverifyMldsa87SigBytes] = 0;
    return sig;
  }

  static void ExpectShredded(const sigverify_mldsa87_signature_t &sig) {
    const uint32_t shred_word = hardened_memshred_random_word();
    for (size_t i = 0; i < kSigverifyMldsa87SigWords; ++i) {
      ASSERT_EQ(sig.data[i], shred_word) << "word " << i;
    }
  }

  void RunSignDfaCase(uint32_t abridged_insn_cnt, bool mismatch_sig,
                      bool nonzero_pad, rom_error_t expected_err,
                      bool fail_final_clear = false, bool fail_wipe = false) {
    ::testing::InSequence seq;
    std::array<uint32_t, 8> seed = {1, 2, 3, 4, 5, 6, 7, 8};
    sigverify_mldsa87_key_t expected_pk{};
    for (size_t i = 0; i < kSigverifyMldsa87PkWords; ++i) {
      expected_pk.data[i] = 0x70000000u ^ (static_cast<uint32_t>(i) * 0x101u);
    }
    std::array<uint32_t, kMldsa87TrWords> expected_tr{};
    for (size_t i = 0; i < expected_tr.size(); ++i) {
      expected_tr[i] = 0x300u + static_cast<uint32_t>(i);
    }
    hmac_sha384_digest_t fake_digest{};
    for (size_t i = 0; i < ARRAYSIZE(fake_digest.digest); ++i) {
      fake_digest.digest[i] = 0xa0a00000u + static_cast<uint32_t>(i);
    }
    std::array<uint32_t, kMldsa87MuWords> expected_mu{};
    for (size_t i = 0; i < expected_mu.size(); ++i) {
      expected_mu[i] = 0x400u + static_cast<uint32_t>(i);
    }
    const uint8_t expected_tbs[4] = {0x40, 0x41, 0x42, 0x43};
    sigverify_mldsa87_signature_t sig1 = MakeValidSignature(0x100);
    sigverify_mldsa87_signature_t sig2 = sig1;
    if (mismatch_sig) {
      sig2.data[7] ^= 1u;
    }
    if (nonzero_pad) {
      reinterpret_cast<uint8_t *>(sig2.data)[kSigverifyMldsa87SigBytes] = 0xa5;
    }

    EXPECT_CALL(otbn_app_, Resolve(NotNull()))
        .WillOnce(DoAll(SetArgPointee<0>(&kFakeDesc), Return(kErrorOk)));
    ExpectRunKeygenSideload(1, 0, seed);
    ExpectKeymgrClearOtbn();
    ExpectOtbnDmemRead(kFakeDesc.sym_pk_rho, expected_pk.data,
                       kSigverifyMldsa87PkWords);
    ExpectOtbnDmemRead(kFakeDesc.sym_sk_tr, expected_tr.data(),
                       kMldsa87TrWords);
    EXPECT_CALL(hmac_, sha384(NotNull(), sizeof(expected_pk.data), NotNull()))
        .WillOnce([&](const void *data, size_t len, hmac_sha384_digest_t *out) {
          EXPECT_EQ(std::memcmp(data, expected_pk.data, len), 0);
          *out = fake_digest;
        });
    ExpectMldsaMu(expected_tr, expected_tbs, sizeof(expected_tbs), expected_mu);
    ExpectKmacKeymgrConfigure();
    ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET, kFakeDesc.sym_mu,
                          expected_mu.data(), kMldsa87MuWords);
    uint32_t mode_rnd = kMldsa87ModeSignRnd;
    ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET, kFakeDesc.sym_mode, &mode_rnd,
                          1);
    ExpectWatchdogPet();
    ExpectOtbnExecute();
    ExpectReadSignature(sig1);
    ExpectPoisonSignature();
    uint32_t mode_abridged = kMldsa87ModeSignAbridged;
    ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET, kFakeDesc.sym_mode,
                          &mode_abridged, 1);
    ExpectWatchdogPet();
    ExpectOtbnExecute();
    EXPECT_ABS_READ32(otbn_base_ + OTBN_INSN_CNT_REG_OFFSET, abridged_insn_cnt);
    if (abridged_insn_cnt >= kMldsa87SignAbridgedMinInsnCnt) {
      ExpectReadSignature(sig2);
    }
    ExpectKeymgrClearOtbn(fail_final_clear);
    if (fail_wipe) {
      ExpectOtbnBusyWait(kScOtbnStatusIdle);
      ExpectOtbnCmdRun(kScOtbnCmdSecWipeDmem, /*err_bits=*/0,
                       kScOtbnStatusLocked);
    } else {
      ExpectCleanupOtbnDmem();
    }

    alignas(4) uint8_t tbs[16] = {0};
    sigverify_mldsa87_key_t pk_scratch{};
    sigverify_mldsa87_signature_t sig_out{};
    sigverify_mldsa87_signature_t sig_cmp{};
    std::memset(sig_out.data, 0x55, sizeof(sig_out.data));
    std::memset(sig_cmp.data, 0x66, sizeof(sig_cmp.data));
    FakeTbsCtx ctx{.ret = kErrorOk, .out_len = sizeof(expected_tbs)};

    EXPECT_EQ(
        otbn_mldsa_attest_sign(1, &kTestDiv, 0, FakeBuildTbs, &ctx, tbs,
                               sizeof(tbs), &pk_scratch, &sig_out, &sig_cmp),
        expected_err);
    EXPECT_EQ(sec_mmio_ctx.expected_write_count, 3u);
    EXPECT_EQ(std::memcmp(ctx.seen_issuer_key_id, fake_digest.digest,
                          sizeof(ctx.seen_issuer_key_id)),
              0);
    ExpectShredded(sig_cmp);
    if (expected_err == kErrorOk) {
      EXPECT_EQ(std::memcmp(sig_out.data, sig1.data, sizeof(sig1.data)), 0);
    } else {
      ExpectShredded(sig_out);
    }
  }

  const uint32_t otbn_base_ = dt_otbn_primary_reg_block(kDtOtbn);
  const uint32_t keymgr_base_ =
      dt_keymgr_dpe_reg_block(kDtKeymgrDpe, kDtKeymgrDpeRegBlockCore);
  const uint32_t kmac_base_ = dt_kmac_primary_reg_block(kDtKmac);
  const uint32_t aon_timer_base_ = dt_aon_timer_primary_reg_block(kDtAonTimer);

  rom_test::MockAbsMmio mmio_;
  rom_test::MockSecMmio sec_mmio_;
  rom_test::MockCrc32 crc32_;
  rom_test::MockHmac hmac_;
  rom_test::MockRnd rnd_;
  rom_test::MockAttestationSeed attestation_seed_;
  rom_test::MockMldsaVerifyOtbnApp otbn_app_;
};

TEST_F(OtbnMldsaAttestTest, KeygenInvalidArgs) {
  sigverify_mldsa87_key_t pk{};
  EXPECT_EQ(otbn_mldsa_attest_keygen(1, nullptr, 0, &pk, nullptr),
            kErrorSigverifyBadMldsaKey);
  EXPECT_EQ(otbn_mldsa_attest_keygen(1, &kTestDiv, 0, nullptr, nullptr),
            kErrorSigverifyBadMldsaKey);
}

TEST_F(OtbnMldsaAttestTest, KeygenRejectsInvalidDescriptor) {
  sigverify_mldsa87_key_t pk{};

  // Null descriptor returned with kErrorOk.
  EXPECT_CALL(otbn_app_, Resolve(NotNull()))
      .WillOnce(DoAll(SetArgPointee<0>(nullptr), Return(kErrorOk)));
  EXPECT_EQ(otbn_mldsa_attest_keygen(1, &kTestDiv, 0, &pk, nullptr),
            kErrorSigverifyBadMldsaOtbnDesc);

  // Descriptor missing kMldsa87OtbnFlagKeygenSideload.
  mldsa87_otbn_desc_t no_sideload_desc = kFakeDesc;
  no_sideload_desc.flags = 0;
  EXPECT_CALL(otbn_app_, Resolve(NotNull()))
      .WillOnce(DoAll(SetArgPointee<0>(&no_sideload_desc), Return(kErrorOk)));
  EXPECT_EQ(otbn_mldsa_attest_keygen(1, &kTestDiv, 0, &pk, nullptr),
            kErrorSigverifyBadMldsaOtbnDesc);
}

TEST_F(OtbnMldsaAttestTest, KeygenRejectsInvalidSlot) {
  sigverify_mldsa87_key_t pk{};
  EXPECT_EQ(otbn_mldsa_attest_keygen(KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT,
                                     &kTestDiv, 0, &pk, nullptr),
            kErrorDiceKeymgrSlotInvalid);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 0u);
}

TEST_F(OtbnMldsaAttestTest, KeygenSuccessOverridesSrcSlot) {
  sigverify_mldsa87_key_t expected_pk{};
  for (size_t i = 0; i < kSigverifyMldsa87PkWords; ++i) {
    expected_pk.data[i] = 0x1000u + static_cast<uint32_t>(i);
  }
  std::array<uint32_t, kMldsa87TrWords> expected_tr{};
  for (size_t i = 0; i < expected_tr.size(); ++i) {
    expected_tr[i] = 0x2000u + static_cast<uint32_t>(i);
  }
  std::array<uint32_t, 8> seed = {10, 11, 12, 13, 14, 15, 16, 17};

  // Pass dpe_slot = 1 while kTestDiv.sel_src_slot = 0 to prove override.
  EXPECT_CALL(otbn_app_, Resolve(NotNull()))
      .WillOnce(DoAll(SetArgPointee<0>(&kFakeDesc), Return(kErrorOk)));
  ExpectRunKeygenSideload(/*dpe_slot=*/1, /*seed_idx=*/2, seed);
  ExpectOtbnDmemRead(kFakeDesc.sym_pk_rho, expected_pk.data,
                     kSigverifyMldsa87PkWords);
  ExpectOtbnDmemRead(kFakeDesc.sym_sk_tr, expected_tr.data(), kMldsa87TrWords);
  ExpectKeymgrClearOtbn();
  ExpectCleanupOtbnDmem();

  sigverify_mldsa87_key_t pk{};
  uint32_t tr[kMldsa87TrWords] = {0};
  EXPECT_EQ(otbn_mldsa_attest_keygen(/*dpe_slot=*/1, &kTestDiv, /*seed_idx=*/2,
                                     &pk, tr),
            kErrorOk);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 1u);
  EXPECT_EQ(std::memcmp(pk.data, expected_pk.data, sizeof(pk.data)), 0);
  EXPECT_EQ(std::memcmp(tr, expected_tr.data(), sizeof(tr)), 0);
}

TEST_F(OtbnMldsaAttestTest, KeygenLockedOtbnSkipsDmemWipeAndClearsSideload) {
  std::array<uint32_t, 8> seed = {1, 2, 3, 4, 5, 6, 7, 8};

  EXPECT_CALL(otbn_app_, Resolve(NotNull()))
      .WillOnce(DoAll(SetArgPointee<0>(&kFakeDesc), Return(kErrorOk)));
  ExpectRunKeygenSideload(
      /*dpe_slot=*/1, /*seed_idx=*/0, seed,
      /*exec_err_bits=*/1u << OTBN_ERR_BITS_ILLEGAL_INSN_BIT,
      /*exec_status=*/kScOtbnStatusLocked);
  ExpectKeymgrClearOtbn();
  ExpectCleanupOtbnDmem(/*otbn_locked=*/true);

  sigverify_mldsa87_key_t pk{};
  EXPECT_EQ(otbn_mldsa_attest_keygen(1, &kTestDiv, 0, &pk, nullptr),
            kErrorOtbnExecutionFailed);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 1u);
}

TEST_F(OtbnMldsaAttestTest, KeygenSideloadClearFailurePropagates) {
  sigverify_mldsa87_key_t expected_pk{};
  std::array<uint32_t, 8> seed = {1, 2, 3, 4, 5, 6, 7, 8};

  EXPECT_CALL(otbn_app_, Resolve(NotNull()))
      .WillOnce(DoAll(SetArgPointee<0>(&kFakeDesc), Return(kErrorOk)));
  ExpectRunKeygenSideload(/*dpe_slot=*/1, /*seed_idx=*/0, seed);
  ExpectOtbnDmemRead(kFakeDesc.sym_pk_rho, expected_pk.data,
                     kSigverifyMldsa87PkWords);
  ExpectKeymgrClearOtbn(/*fail_readback=*/true);
  ExpectCleanupOtbnDmem();

  sigverify_mldsa87_key_t pk{};
  EXPECT_EQ(otbn_mldsa_attest_keygen(1, &kTestDiv, 0, &pk, nullptr),
            kErrorKeymgrInternal);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 1u);
}

TEST_F(OtbnMldsaAttestTest, SignInvalidArgsAndOverlapChecks) {
  alignas(4) uint8_t tbs[32] = {0};
  sigverify_mldsa87_key_t pk_scratch{};
  alignas(4) uint8_t raw_buf[sizeof(sigverify_mldsa87_signature_t) * 2] = {0};
  auto *sig_out = reinterpret_cast<sigverify_mldsa87_signature_t *>(raw_buf);
  auto *sig_adjacent = reinterpret_cast<sigverify_mldsa87_signature_t *>(
      raw_buf + sizeof(sigverify_mldsa87_signature_t));
  auto *sig_partial_overlap =
      reinterpret_cast<sigverify_mldsa87_signature_t *>(raw_buf + 4);
  FakeTbsCtx ctx{};

  EXPECT_EQ(
      otbn_mldsa_attest_sign(1, nullptr, 0, FakeBuildTbs, &ctx, tbs,
                             sizeof(tbs), &pk_scratch, sig_out, sig_adjacent),
      kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(
      otbn_mldsa_attest_sign(1, &kTestDiv, 0, nullptr, &ctx, tbs, sizeof(tbs),
                             &pk_scratch, sig_out, sig_adjacent),
      kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(
      otbn_mldsa_attest_sign(1, &kTestDiv, 0, FakeBuildTbs, &ctx, nullptr,
                             sizeof(tbs), &pk_scratch, sig_out, sig_adjacent),
      kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(otbn_mldsa_attest_sign(1, &kTestDiv, 0, FakeBuildTbs, &ctx, tbs, 0,
                                   &pk_scratch, sig_out, sig_adjacent),
            kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(otbn_mldsa_attest_sign(1, &kTestDiv, 0, FakeBuildTbs, &ctx, tbs,
                                   sizeof(tbs), nullptr, sig_out, sig_adjacent),
            kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(
      otbn_mldsa_attest_sign(1, &kTestDiv, 0, FakeBuildTbs, &ctx, tbs,
                             sizeof(tbs), &pk_scratch, nullptr, sig_adjacent),
      kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(otbn_mldsa_attest_sign(1, &kTestDiv, 0, FakeBuildTbs, &ctx, tbs,
                                   sizeof(tbs), &pk_scratch, sig_out, nullptr),
            kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(otbn_mldsa_attest_sign(KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT, &kTestDiv,
                                   0, FakeBuildTbs, &ctx, tbs, sizeof(tbs),
                                   &pk_scratch, sig_out, sig_adjacent),
            kErrorDiceKeymgrSlotInvalid);

  // Exact aliasing and partial overlap in both directions must be rejected.
  EXPECT_EQ(otbn_mldsa_attest_sign(1, &kTestDiv, 0, FakeBuildTbs, &ctx, tbs,
                                   sizeof(tbs), &pk_scratch, sig_out, sig_out),
            kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(otbn_mldsa_attest_sign(1, &kTestDiv, 0, FakeBuildTbs, &ctx, tbs,
                                   sizeof(tbs), &pk_scratch, sig_out,
                                   sig_partial_overlap),
            kErrorSigverifyBadMldsaSignature);
  EXPECT_EQ(otbn_mldsa_attest_sign(1, &kTestDiv, 0, FakeBuildTbs, &ctx, tbs,
                                   sizeof(tbs), &pk_scratch,
                                   sig_partial_overlap, sig_out),
            kErrorSigverifyBadMldsaSignature);

  // Exact adjacent boundary (`sig_out + 1`) passes overlap check and reaches
  // descriptor resolution.
  mldsa87_otbn_desc_t bad_desc = kFakeDesc;
  bad_desc.flags = 0;
  EXPECT_CALL(otbn_app_, Resolve(NotNull()))
      .WillOnce(DoAll(SetArgPointee<0>(&bad_desc), Return(kErrorOk)));
  EXPECT_EQ(
      otbn_mldsa_attest_sign(1, &kTestDiv, 0, FakeBuildTbs, &ctx, tbs,
                             sizeof(tbs), &pk_scratch, sig_out, sig_adjacent),
      kErrorSigverifyBadMldsaOtbnDesc);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 0u);
}

TEST_F(OtbnMldsaAttestTest, SignCallbackErrorsShredOutputs) {
  std::array<uint32_t, 8> seed = {1, 2, 3, 4, 5, 6, 7, 8};
  sigverify_mldsa87_key_t expected_pk{};
  std::array<uint32_t, kMldsa87TrWords> expected_tr{};
  hmac_sha384_digest_t fake_digest{};

  struct CbCase {
    rom_error_t cb_ret;
    size_t out_len;
    rom_error_t expected_err;
  };
  const CbCase kCases[] = {
      {kErrorOk, 0, kErrorSigverifyBadMldsaSignature},
      {kErrorOk, 64, kErrorSigverifyBadMldsaSignature},
      {kErrorCertInternal, 4, kErrorCertInternal},
  };

  for (const auto &tc : kCases) {
    sec_mmio_ctx = {};
    ::testing::InSequence seq;
    EXPECT_CALL(otbn_app_, Resolve(NotNull()))
        .WillOnce(DoAll(SetArgPointee<0>(&kFakeDesc), Return(kErrorOk)));
    ExpectRunKeygenSideload(1, 0, seed);
    ExpectKeymgrClearOtbn();
    ExpectOtbnDmemRead(kFakeDesc.sym_pk_rho, expected_pk.data,
                       kSigverifyMldsa87PkWords);
    ExpectOtbnDmemRead(kFakeDesc.sym_sk_tr, expected_tr.data(),
                       kMldsa87TrWords);
    EXPECT_CALL(hmac_, sha384(NotNull(), sizeof(expected_pk.data), NotNull()))
        .WillOnce(SetArgPointee<2>(fake_digest));
    ExpectKeymgrClearOtbn();
    ExpectCleanupOtbnDmem();

    alignas(4) uint8_t tbs[16] = {0};
    sigverify_mldsa87_key_t pk_scratch{};
    sigverify_mldsa87_signature_t sig_out{};
    sigverify_mldsa87_signature_t sig_cmp{};
    std::memset(sig_out.data, 0x55, sizeof(sig_out.data));
    std::memset(sig_cmp.data, 0x66, sizeof(sig_cmp.data));
    FakeTbsCtx ctx{.ret = tc.cb_ret, .out_len = tc.out_len};

    EXPECT_EQ(
        otbn_mldsa_attest_sign(1, &kTestDiv, 0, FakeBuildTbs, &ctx, tbs,
                               sizeof(tbs), &pk_scratch, &sig_out, &sig_cmp),
        tc.expected_err);
    EXPECT_TRUE(ctx.invoked);
    EXPECT_EQ(sec_mmio_ctx.expected_write_count, 1u);
    ExpectShredded(sig_out);
    ExpectShredded(sig_cmp);
  }
}

TEST_F(OtbnMldsaAttestTest, SignSuccess) {
  RunSignDfaCase(kMldsa87SignAbridgedMinInsnCnt, /*mismatch_sig=*/false,
                 /*nonzero_pad=*/false, kErrorOk);
}

TEST_F(OtbnMldsaAttestTest, SignRejectsLowInsnCnt) {
  RunSignDfaCase(kMldsa87SignAbridgedMinInsnCnt - 1, /*mismatch_sig=*/false,
                 /*nonzero_pad=*/false, kErrorDiceMldsaSignMismatch);
}

TEST_F(OtbnMldsaAttestTest, SignRejectsSignatureMismatch) {
  RunSignDfaCase(kMldsa87SignAbridgedMinInsnCnt, /*mismatch_sig=*/true,
                 /*nonzero_pad=*/false, kErrorDiceMldsaSignMismatch);
}

TEST_F(OtbnMldsaAttestTest, SignRejectsNonZeroPaddingByte) {
  RunSignDfaCase(kMldsa87SignAbridgedMinInsnCnt, /*mismatch_sig=*/false,
                 /*nonzero_pad=*/true, kErrorDiceMldsaSignMismatch);
}

TEST_F(OtbnMldsaAttestTest, SignRejectsPass1NonZeroPaddingBeforeAbridged) {
  ::testing::InSequence seq;
  std::array<uint32_t, 8> seed = {1, 2, 3, 4, 5, 6, 7, 8};
  sigverify_mldsa87_key_t expected_pk{};
  std::array<uint32_t, kMldsa87TrWords> expected_tr{};
  hmac_sha384_digest_t fake_digest{};
  std::array<uint32_t, kMldsa87MuWords> expected_mu{};
  const uint8_t expected_tbs[4] = {0x40, 0x41, 0x42, 0x43};
  sigverify_mldsa87_signature_t bad_sig1 = MakeValidSignature(0x100);
  reinterpret_cast<uint8_t *>(bad_sig1.data)[kSigverifyMldsa87SigBytes] = 0x01;

  EXPECT_CALL(otbn_app_, Resolve(NotNull()))
      .WillOnce(DoAll(SetArgPointee<0>(&kFakeDesc), Return(kErrorOk)));
  ExpectRunKeygenSideload(1, 0, seed);
  ExpectKeymgrClearOtbn();
  ExpectOtbnDmemRead(kFakeDesc.sym_pk_rho, expected_pk.data,
                     kSigverifyMldsa87PkWords);
  ExpectOtbnDmemRead(kFakeDesc.sym_sk_tr, expected_tr.data(), kMldsa87TrWords);
  EXPECT_CALL(hmac_, sha384(NotNull(), sizeof(expected_pk.data), NotNull()))
      .WillOnce(SetArgPointee<2>(fake_digest));
  ExpectMldsaMu(expected_tr, expected_tbs, sizeof(expected_tbs), expected_mu);
  ExpectKmacKeymgrConfigure();
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET, kFakeDesc.sym_mu,
                        expected_mu.data(), kMldsa87MuWords);
  uint32_t mode_rnd = kMldsa87ModeSignRnd;
  ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET, kFakeDesc.sym_mode, &mode_rnd, 1);
  ExpectWatchdogPet();
  ExpectOtbnExecute();
  ExpectReadSignature(bad_sig1);
  ExpectKeymgrClearOtbn();
  ExpectCleanupOtbnDmem();

  alignas(4) uint8_t tbs[16] = {0};
  sigverify_mldsa87_key_t pk_scratch{};
  sigverify_mldsa87_signature_t sig_out{};
  sigverify_mldsa87_signature_t sig_cmp{};
  std::memset(sig_out.data, 0x55, sizeof(sig_out.data));
  std::memset(sig_cmp.data, 0x66, sizeof(sig_cmp.data));
  FakeTbsCtx ctx{.ret = kErrorOk, .out_len = sizeof(expected_tbs)};

  EXPECT_EQ(
      otbn_mldsa_attest_sign(1, &kTestDiv, 0, FakeBuildTbs, &ctx, tbs,
                             sizeof(tbs), &pk_scratch, &sig_out, &sig_cmp),
      kErrorDiceMldsaSignMismatch);
  EXPECT_EQ(sec_mmio_ctx.expected_write_count, 2u);
  ExpectShredded(sig_out);
  ExpectShredded(sig_cmp);
}

TEST_F(OtbnMldsaAttestTest, SignLockedOtbnDuringSignRndAndAbridged) {
  for (bool lock_on_abridged : {false, true}) {
    sec_mmio_ctx = {};
    ::testing::InSequence seq;
    std::array<uint32_t, 8> seed = {1, 2, 3, 4, 5, 6, 7, 8};
    sigverify_mldsa87_key_t expected_pk{};
    std::array<uint32_t, kMldsa87TrWords> expected_tr{};
    hmac_sha384_digest_t fake_digest{};
    std::array<uint32_t, kMldsa87MuWords> expected_mu{};
    const uint8_t expected_tbs[4] = {0x40, 0x41, 0x42, 0x43};
    sigverify_mldsa87_signature_t sig1 = MakeValidSignature(0x100);

    EXPECT_CALL(otbn_app_, Resolve(NotNull()))
        .WillOnce(DoAll(SetArgPointee<0>(&kFakeDesc), Return(kErrorOk)));
    ExpectRunKeygenSideload(1, 0, seed);
    ExpectKeymgrClearOtbn();
    ExpectOtbnDmemRead(kFakeDesc.sym_pk_rho, expected_pk.data,
                       kSigverifyMldsa87PkWords);
    ExpectOtbnDmemRead(kFakeDesc.sym_sk_tr, expected_tr.data(),
                       kMldsa87TrWords);
    EXPECT_CALL(hmac_, sha384(NotNull(), sizeof(expected_pk.data), NotNull()))
        .WillOnce([&](const void *data, size_t len, hmac_sha384_digest_t *out) {
          EXPECT_EQ(std::memcmp(data, expected_pk.data, len), 0);
          *out = fake_digest;
        });
    ExpectMldsaMu(expected_tr, expected_tbs, sizeof(expected_tbs), expected_mu);
    ExpectKmacKeymgrConfigure();
    ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET, kFakeDesc.sym_mu,
                          expected_mu.data(), kMldsa87MuWords);
    uint32_t mode_rnd = kMldsa87ModeSignRnd;
    ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET, kFakeDesc.sym_mode, &mode_rnd,
                          1);
    ExpectWatchdogPet();
    if (!lock_on_abridged) {
      ExpectOtbnExecute(/*err_bits=*/1u << OTBN_ERR_BITS_ILLEGAL_INSN_BIT,
                        kScOtbnStatusLocked);
    } else {
      ExpectOtbnExecute();
      ExpectReadSignature(sig1);
      ExpectPoisonSignature();
      uint32_t mode_abridged = kMldsa87ModeSignAbridged;
      ExpectOtbnWritePublic(OTBN_DMEM_REG_OFFSET, kFakeDesc.sym_mode,
                            &mode_abridged, 1);
      ExpectWatchdogPet();
      ExpectOtbnExecute(/*err_bits=*/1u << OTBN_ERR_BITS_ILLEGAL_INSN_BIT,
                        kScOtbnStatusLocked);
    }
    ExpectKeymgrClearOtbn();
    ExpectCleanupOtbnDmem(/*otbn_locked=*/true);

    alignas(4) uint8_t tbs[16] = {0};
    sigverify_mldsa87_key_t pk_scratch{};
    sigverify_mldsa87_signature_t sig_out{};
    sigverify_mldsa87_signature_t sig_cmp{};
    std::memset(sig_out.data, 0x55, sizeof(sig_out.data));
    std::memset(sig_cmp.data, 0x66, sizeof(sig_cmp.data));
    FakeTbsCtx ctx{.ret = kErrorOk, .out_len = sizeof(expected_tbs)};

    EXPECT_EQ(
        otbn_mldsa_attest_sign(1, &kTestDiv, 0, FakeBuildTbs, &ctx, tbs,
                               sizeof(tbs), &pk_scratch, &sig_out, &sig_cmp),
        kErrorOtbnExecutionFailed);
    EXPECT_EQ(sec_mmio_ctx.expected_write_count, lock_on_abridged ? 3u : 2u);
    ExpectShredded(sig_out);
    ExpectShredded(sig_cmp);
  }
}

TEST_F(OtbnMldsaAttestTest, SignFinalClearFailureShredsOutput) {
  RunSignDfaCase(kMldsa87SignAbridgedMinInsnCnt, /*mismatch_sig=*/false,
                 /*nonzero_pad=*/false, kErrorKeymgrInternal,
                 /*fail_final_clear=*/true, /*fail_wipe=*/false);
}

TEST_F(OtbnMldsaAttestTest, SignFinalWipeFailureShredsOutput) {
  RunSignDfaCase(kMldsa87SignAbridgedMinInsnCnt, /*mismatch_sig=*/false,
                 /*nonzero_pad=*/false, kErrorOtbnSecWipeDmemFailed,
                 /*fail_final_clear=*/false, /*fail_wipe=*/true);
}

}  // namespace
}  // namespace otbn_mldsa_attest_unittest
