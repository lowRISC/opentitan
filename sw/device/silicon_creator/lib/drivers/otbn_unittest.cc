// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/drivers/otbn.h"

#include <array>
#include <limits>

#include "gtest/gtest.h"
#include "hw/top/dt/otbn.h"
#include "sw/device/lib/base/mock_abs_mmio.h"
#include "sw/device/lib/base/mock_crc32.h"
#include "sw/device/silicon_creator/lib/base/mock_sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/mock_rnd.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/otbn_regs.h"  // Generated.

namespace otbn_unittest {
namespace {
using ::testing::ElementsAre;
using ::testing::NotNull;
using ::testing::Return;

class OtbnTest : public rom_test::RomTest {
 protected:
  /**
   * Sets expectations for running an OTBN command.
   *
   * @param cmd      Command expected to be run.
   * @param err_bits Error bits to be returned.
   * @param status   Status of OTBN to be returned after the command is done.
   */
  void ExpectCmdRun(sc_otbn_cmd_t cmd, uint32_t err_bits,
                    sc_otbn_status_t status) {
    EXPECT_ABS_WRITE32(base_ + OTBN_ERR_BITS_REG_OFFSET, 0);
    EXPECT_ABS_WRITE32(base_ + OTBN_INTR_STATE_REG_OFFSET,
                       {
                           {OTBN_INTR_COMMON_DONE_BIT, 1},
                       });
    EXPECT_ABS_WRITE32(base_ + OTBN_CMD_REG_OFFSET, cmd);

    EXPECT_ABS_READ32(base_ + OTBN_INTR_STATE_REG_OFFSET, 0);
    EXPECT_ABS_READ32(base_ + OTBN_INTR_STATE_REG_OFFSET,
                      {
                          {OTBN_INTR_COMMON_DONE_BIT, 1},
                      });
    EXPECT_ABS_WRITE32(base_ + OTBN_INTR_STATE_REG_OFFSET,
                       {
                           {OTBN_INTR_COMMON_DONE_BIT, 1},
                       });

    EXPECT_ABS_READ32(base_ + OTBN_ERR_BITS_REG_OFFSET, err_bits);
    EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, status);

    if (err_bits == err_bits_ok_ && status == kScOtbnStatusIdle) {
      EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, status);
    }
  }

  void ExpectDmemWrite(sc_otbn_addr_t dest, const uint32_t *src,
                       size_t num_words, uint32_t rnd_val = 0,
                       uint32_t checksum = 0xabcdef01) {
    EXPECT_ABS_WRITE32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, 0);
    EXPECT_CALL(crc32_, Init(NotNull()));
    EXPECT_CALL(rnd_, Uint32()).WillOnce(Return(rnd_val));
    uint32_t start_idx = ((uint64_t)rnd_val * (uint64_t)num_words) >> 32;
    for (size_t iter = 0; iter < num_words; ++iter) {
      size_t i = (start_idx + iter) % num_words;
      size_t idx_word = i * sizeof(uint32_t);
      uint32_t offset = ((dest + idx_word) >> 2) & 0x7FFF;
      EXPECT_ABS_WRITE32(base_ + OTBN_DMEM_REG_OFFSET + dest + idx_word,
                         src[i]);
      EXPECT_CALL(crc32_, Add32(NotNull(), src[i]));
      EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset)));
      EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset >> 8)));
    }
    EXPECT_CALL(crc32_, Finish(NotNull())).WillOnce(Return(checksum));
    EXPECT_ABS_READ32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, checksum);
  }

  void ExpectDmemWritePublic(sc_otbn_addr_t dest, const uint32_t *src,
                             size_t num_words, uint32_t checksum = 0xabcdef01) {
    EXPECT_ABS_WRITE32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, 0);
    EXPECT_CALL(crc32_, Init(NotNull()));
    for (size_t i = 0; i < num_words; ++i) {
      size_t idx_word = i * sizeof(uint32_t);
      uint32_t offset = ((dest + idx_word) >> 2) & 0x7FFF;
      EXPECT_ABS_WRITE32(base_ + OTBN_DMEM_REG_OFFSET + dest + idx_word,
                         src[i]);
      EXPECT_CALL(crc32_, Add32(NotNull(), src[i]));
      EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset)));
      EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset >> 8)));
    }
    EXPECT_CALL(crc32_, Finish(NotNull())).WillOnce(Return(checksum));
    EXPECT_ABS_READ32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, checksum);
  }

  void ExpectDmemSet(sc_otbn_addr_t dest, uint32_t value, size_t num_words,
                     uint32_t checksum = 0xabcdef01, bool mismatch = false) {
    EXPECT_ABS_WRITE32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, 0);
    EXPECT_CALL(crc32_, Init(NotNull()));
    for (size_t i = 0; i < num_words; ++i) {
      size_t idx_word = i * sizeof(uint32_t);
      uint32_t offset = ((dest + idx_word) >> 2) & 0x7FFF;
      EXPECT_ABS_WRITE32(base_ + OTBN_DMEM_REG_OFFSET + dest + idx_word, value);
      EXPECT_CALL(crc32_, Add32(NotNull(), value));
      EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset)));
      EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset >> 8)));
    }
    EXPECT_CALL(crc32_, Finish(NotNull())).WillOnce(Return(checksum));
    EXPECT_ABS_READ32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET,
                      mismatch ? (checksum ^ 1) : checksum);
  }

  void ExpectImemWrite(sc_otbn_addr_t dest, const uint32_t *src,
                       size_t num_words, uint32_t checksum = 0xabcdef01) {
    EXPECT_ABS_WRITE32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, 0);
    EXPECT_CALL(crc32_, Init(NotNull()));
    for (size_t i = 0; i < num_words; ++i) {
      size_t idx_word = i * sizeof(uint32_t);
      uint32_t offset = (((dest + idx_word) >> 2) & 0x7FFF) | (1 << 15);
      EXPECT_ABS_WRITE32(base_ + OTBN_IMEM_REG_OFFSET + dest + idx_word,
                         src[i]);
      EXPECT_CALL(crc32_, Add32(NotNull(), src[i]));
      EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset)));
      EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset >> 8)));
    }
    EXPECT_CALL(crc32_, Finish(NotNull())).WillOnce(Return(checksum));
    EXPECT_ABS_READ32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, checksum);
  }

  uint32_t base_ = dt_otbn_primary_reg_block(kDtOtbn);
  uint32_t err_bits_ok_ = 0;
  rom_test::MockAbsMmio abs_mmio_;
  rom_test::MockCrc32 crc32_;
  rom_test::MockRnd rnd_;
  rom_test::MockSecMmio sec_mmio_;
};

class ExecuteTest : public OtbnTest {};

TEST_F(ExecuteTest, ExecuteSuccess) {
  // Test assumption.
  static_assert(OTBN_IMEM_SIZE_BYTES >= 8, "OTBN IMEM size too small.");

  // Read twice for hardening.
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);

  EXPECT_SEC_WRITE32(base_ + OTBN_CTRL_REG_OFFSET, 0x1);

  ExpectCmdRun(kScOtbnCmdExecute, err_bits_ok_, kScOtbnStatusIdle);

  EXPECT_EQ(sc_otbn_execute(), kErrorOk);
}

TEST_F(ExecuteTest, ExecuteError) {
  // Read twice for hardening.
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);

  EXPECT_SEC_WRITE32(base_ + OTBN_CTRL_REG_OFFSET, 0x1);

  // Nonzero error bits.
  ExpectCmdRun(kScOtbnCmdExecute, 1 << OTBN_ERR_BITS_FATAL_SOFTWARE_BIT,
               kScOtbnStatusIdle);

  EXPECT_EQ(sc_otbn_execute(), kErrorOtbnExecutionFailed);
}

TEST_F(ExecuteTest, ExecuteBusy) {
  // Read twice for hardening.
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);

  EXPECT_SEC_WRITE32(base_ + OTBN_CTRL_REG_OFFSET, 0x01);

  // Return a busy status after the `done` interrupt.
  ExpectCmdRun(kScOtbnCmdExecute, err_bits_ok_, kScOtbnStatusBusyExecute);

  EXPECT_EQ(sc_otbn_execute(), kErrorOtbnExecutionFailed);
}

TEST_F(ExecuteTest, ExecuteBlockUntilIdle) {
  // Test assumption.
  static_assert(OTBN_IMEM_SIZE_BYTES >= 8, "OTBN IMEM size too small.");

  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET,
                    kScOtbnStatusBusySecWipeDmem);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET,
                    kScOtbnStatusBusySecWipeDmem);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET,
                    kScOtbnStatusBusySecWipeDmem);

  // Read twice for hardening.
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);

  EXPECT_SEC_WRITE32(base_ + OTBN_CTRL_REG_OFFSET, 0x1);

  ExpectCmdRun(kScOtbnCmdExecute, err_bits_ok_, kScOtbnStatusIdle);

  EXPECT_EQ(sc_otbn_execute(), kErrorOk);
}

class IsBusyTest : public OtbnTest {};

TEST_F(IsBusyTest, Success) {
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusBusyExecute);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusBusyExecute);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusBusyExecute);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusBusyExecute);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);

  EXPECT_EQ(sc_otbn_busy_wait_for_done(), kErrorOk);
}

class ImemSecWipeTest : public OtbnTest {};

TEST_F(ImemSecWipeTest, Success) {
  ExpectCmdRun(kScOtbnCmdSecWipeImem, err_bits_ok_, kScOtbnStatusIdle);

  EXPECT_EQ(sc_otbn_imem_sec_wipe(), kErrorOk);
}

TEST_F(ImemSecWipeTest, Failure) {
  ExpectCmdRun(kScOtbnCmdSecWipeImem, 1 << OTBN_ERR_BITS_FATAL_SOFTWARE_BIT,
               kScOtbnStatusIdle);

  EXPECT_EQ(sc_otbn_imem_sec_wipe(), kErrorOtbnSecWipeImemFailed);
}

class DmemSecWipeTest : public OtbnTest {};

TEST_F(DmemSecWipeTest, Success) {
  ExpectCmdRun(kScOtbnCmdSecWipeDmem, err_bits_ok_, kScOtbnStatusIdle);

  EXPECT_EQ(sc_otbn_dmem_sec_wipe(), kErrorOk);
}

TEST_F(DmemSecWipeTest, Failure) {
  ExpectCmdRun(kScOtbnCmdSecWipeDmem, 1 << OTBN_ERR_BITS_FATAL_SOFTWARE_BIT,
               kScOtbnStatusIdle);

  EXPECT_EQ(sc_otbn_dmem_sec_wipe(), kErrorOtbnSecWipeDmemFailed);
}

class DmemWriteTest : public OtbnTest {};

TEST_F(DmemWriteTest, SuccessWithoutOffset) {
  // Test assumption.
  static_assert(OTBN_DMEM_SIZE_BYTES >= 8, "OTBN DMEM size too small.");

  std::array<uint32_t, 2> test_data = {0x12345678, 0xabcdef01};
  sc_otbn_addr_t dest_addr = 0;

  ExpectDmemWrite(dest_addr, test_data.data(), test_data.size());

  EXPECT_EQ(sc_otbn_dmem_write(2, test_data.data(), dest_addr), kErrorOk);
}

TEST_F(DmemWriteTest, SuccessWithOffset) {
  // Test assumption.
  static_assert(OTBN_DMEM_SIZE_BYTES >= 12, "OTBN DMEM size too small.");

  std::array<uint32_t, 2> test_data = {0x12345678, 0xabcdef01};
  sc_otbn_addr_t dest_addr = 4;

  ExpectDmemWrite(dest_addr, test_data.data(), test_data.size());

  EXPECT_EQ(sc_otbn_dmem_write(2, test_data.data(), dest_addr), kErrorOk);
}

TEST_F(DmemWriteTest, PublicSuccessWithoutOffset) {
  // Test assumption.
  static_assert(OTBN_DMEM_SIZE_BYTES >= 8, "OTBN DMEM size too small.");

  std::array<uint32_t, 2> test_data = {0x12345678, 0xabcdef01};
  sc_otbn_addr_t dest_addr = 0;

  ExpectDmemWritePublic(dest_addr, test_data.data(), test_data.size());

  EXPECT_EQ(sc_otbn_dmem_write_public(2, test_data.data(), dest_addr),
            kErrorOk);
}

TEST_F(DmemWriteTest, PublicSuccessWithOffset) {
  // Test assumption.
  static_assert(OTBN_DMEM_SIZE_BYTES >= 12, "OTBN DMEM size too small.");

  std::array<uint32_t, 2> test_data = {0x12345678, 0xabcdef01};
  sc_otbn_addr_t dest_addr = 4;

  ExpectDmemWritePublic(dest_addr, test_data.data(), test_data.size());

  EXPECT_EQ(sc_otbn_dmem_write_public(2, test_data.data(), dest_addr),
            kErrorOk);
}

TEST_F(DmemWriteTest, FailureBadChecksum) {
  std::array<uint32_t, 2> test_data = {0x12345678, 0xabcdef01};
  sc_otbn_addr_t dest_addr = 0;
  constexpr uint32_t kExpectedChecksum = 0x11223344;
  constexpr uint32_t kBadChecksum = 0x55667788;

  EXPECT_ABS_WRITE32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, 0);
  EXPECT_CALL(crc32_, Init(NotNull()));
  EXPECT_CALL(rnd_, Uint32()).WillOnce(Return(0));
  for (size_t i = 0; i < test_data.size(); ++i) {
    size_t idx_word = i * sizeof(uint32_t);
    uint32_t offset = ((dest_addr + idx_word) >> 2) & 0x7FFF;
    EXPECT_ABS_WRITE32(base_ + OTBN_DMEM_REG_OFFSET + dest_addr + idx_word,
                       test_data[i]);
    EXPECT_CALL(crc32_, Add32(NotNull(), test_data[i]));
    EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset)));
    EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset >> 8)));
  }
  EXPECT_CALL(crc32_, Finish(NotNull())).WillOnce(Return(kExpectedChecksum));
  EXPECT_ABS_READ32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, kBadChecksum);

  EXPECT_EQ(sc_otbn_dmem_write(2, test_data.data(), dest_addr),
            kErrorOtbnBadChecksum);
}

TEST_F(DmemWriteTest, PublicFailureBadChecksum) {
  std::array<uint32_t, 2> test_data = {0x12345678, 0xabcdef01};
  sc_otbn_addr_t dest_addr = 0;
  constexpr uint32_t kExpectedChecksum = 0x11223344;
  constexpr uint32_t kBadChecksum = 0x55667788;

  EXPECT_ABS_WRITE32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, 0);
  EXPECT_CALL(crc32_, Init(NotNull()));
  for (size_t i = 0; i < test_data.size(); ++i) {
    size_t idx_word = i * sizeof(uint32_t);
    uint32_t offset = ((dest_addr + idx_word) >> 2) & 0x7FFF;
    EXPECT_ABS_WRITE32(base_ + OTBN_DMEM_REG_OFFSET + dest_addr + idx_word,
                       test_data[i]);
    EXPECT_CALL(crc32_, Add32(NotNull(), test_data[i]));
    EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset)));
    EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset >> 8)));
  }
  EXPECT_CALL(crc32_, Finish(NotNull())).WillOnce(Return(kExpectedChecksum));
  EXPECT_ABS_READ32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, kBadChecksum);

  EXPECT_EQ(sc_otbn_dmem_write_public(2, test_data.data(), dest_addr),
            kErrorOtbnBadChecksum);
}

TEST_F(DmemWriteTest, FailureOutOfRange) {
  std::array<uint32_t, 2> test_data = {0x12345678, 0xabcdef01};
  sc_otbn_addr_t dest_addr = OTBN_DMEM_SIZE_BYTES;

  EXPECT_EQ(sc_otbn_dmem_write(2, test_data.data(), dest_addr),
            kErrorOtbnBadOffsetLen);
}

TEST_F(DmemWriteTest, FailureOverflowNumWords) {
  // Try to trigger an integer overflow with `num_words`.
  size_t num_words =
      (std::numeric_limits<size_t>::max() / sizeof(uint32_t)) + 1;
  sc_otbn_addr_t dest_addr = 0;

  EXPECT_EQ(sc_otbn_dmem_write(num_words, NULL, dest_addr),
            kErrorOtbnBadOffsetLen);
}

TEST_F(DmemWriteTest, FailureOverflowOffset) {
  // Try to trigger an integer overflow with `dest_addr`.
  std::array<uint32_t, 2> test_data = {0x12345678, 0xabcdef01};
  sc_otbn_addr_t dest_addr = std::numeric_limits<uint32_t>::max();

  EXPECT_EQ(sc_otbn_dmem_write(test_data.size(), test_data.data(), dest_addr),
            kErrorOtbnBadOffsetLen);
}

class DmemReadTest : public OtbnTest {};

TEST_F(DmemReadTest, SuccessWithoutOffset) {
  // Assumption in the test.
  ASSERT_GE(OTBN_DMEM_SIZE_BYTES, 8);
  static_assert(OTBN_DMEM_SIZE_BYTES >= 8, "OTBN DMEM size too small.");

  EXPECT_ABS_READ32(base_ + OTBN_DMEM_REG_OFFSET, 0x12345678);
  EXPECT_ABS_READ32(base_ + OTBN_DMEM_REG_OFFSET + 4, 0xabcdef01);

  std::array<uint32_t, 2> test_data = {0};

  sc_otbn_addr_t src_addr = 0;
  EXPECT_EQ(sc_otbn_dmem_read(2, src_addr, test_data.data()), kErrorOk);
  EXPECT_THAT(test_data, ElementsAre(0x12345678, 0xabcdef01));
}

TEST_F(DmemReadTest, SuccessWithOffset) {
  // Assumption in the test.
  static_assert(OTBN_DMEM_SIZE_BYTES >= 12, "OTBN DMEM size too small.");

  EXPECT_ABS_READ32(base_ + OTBN_DMEM_REG_OFFSET + 4, 0x12345678);
  EXPECT_ABS_READ32(base_ + OTBN_DMEM_REG_OFFSET + 8, 0xabcdef01);

  std::array<uint32_t, 2> test_data = {0};

  sc_otbn_addr_t src_addr = 4;
  EXPECT_EQ(sc_otbn_dmem_read(2, src_addr, test_data.data()), kErrorOk);
  EXPECT_THAT(test_data, ElementsAre(0x12345678, 0xabcdef01));
}

class OtbnAppTest : public OtbnTest {};

TEST_F(OtbnAppTest, OtbnLoadAppSuccess) {
  std::array<uint32_t, 2> imem_data = {0x01234567, 0x89abcdef};
  std::array<uint32_t, 2> dmem_data = {0x456789ab, 0xcdef0123};
  sc_otbn_addr_t dmem_data_offset = 0x12;
  sc_otbn_app_t app = {
      .imem_start = imem_data.data(),
      .imem_end = imem_data.data() + imem_data.size(),
      .dmem_data_start = dmem_data.data(),
      .dmem_data_end = dmem_data.data() + dmem_data.size(),
      .dmem_data_start_addr = dmem_data_offset,
  };

  // Test assumption.
  static_assert(OTBN_DMEM_SIZE_BYTES >= sizeof(uint32_t) * dmem_data.size(),
                "OTBN DMEM size too small");
  static_assert(OTBN_IMEM_SIZE_BYTES >= sizeof(uint32_t) * imem_data.size(),
                "OTBN IMEM size too small");

  // `sc_otbn_busy_wait_for_done` - begin with busy to ensure we wait until
  // idle.
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusBusyExecute);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET,
                    kScOtbnStatusBusySecWipeDmem);
  // Read twice for hardening.
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);
  // `sc_otbn_dmem_sec_wipe`
  ExpectCmdRun(kScOtbnCmdSecWipeDmem, err_bits_ok_, kScOtbnStatusIdle);
  // `sc_otbn_imem_sec_wipe`
  ExpectCmdRun(kScOtbnCmdSecWipeImem, err_bits_ok_, kScOtbnStatusIdle);
  // `sc_otbn_imem_write`
  ExpectImemWrite(0, imem_data.data(), imem_data.size());
  // `sc_otbn_dmem_write_public`
  ExpectDmemWritePublic(dmem_data_offset, dmem_data.data(), dmem_data.size());

  EXPECT_EQ(sc_otbn_load_app(app), kErrorOk);
}

TEST_F(OtbnAppTest, OtbnLoadAppFailureBadImemChecksum) {
  std::array<uint32_t, 2> imem_data = {0x01234567, 0x89abcdef};
  std::array<uint32_t, 2> dmem_data = {0x456789ab, 0xcdef0123};
  sc_otbn_addr_t dmem_data_offset = 0x12;
  sc_otbn_app_t app = {
      .imem_start = imem_data.data(),
      .imem_end = imem_data.data() + imem_data.size(),
      .dmem_data_start = dmem_data.data(),
      .dmem_data_end = dmem_data.data() + dmem_data.size(),
      .dmem_data_start_addr = dmem_data_offset,
  };

  // `sc_otbn_busy_wait_for_done`
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);
  // `sc_otbn_dmem_sec_wipe`
  ExpectCmdRun(kScOtbnCmdSecWipeDmem, err_bits_ok_, kScOtbnStatusIdle);
  // `sc_otbn_imem_sec_wipe`
  ExpectCmdRun(kScOtbnCmdSecWipeImem, err_bits_ok_, kScOtbnStatusIdle);
  // `sc_otbn_imem_write` with mismatched checksum
  constexpr uint32_t kExpectedChecksum = 0x11223344;
  constexpr uint32_t kBadChecksum = 0x55667788;
  EXPECT_ABS_WRITE32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, 0);
  EXPECT_CALL(crc32_, Init(NotNull()));
  for (size_t i = 0; i < imem_data.size(); ++i) {
    size_t idx_word = i * sizeof(uint32_t);
    uint32_t offset = (((idx_word) >> 2) & 0x7FFF) | (1 << 15);
    EXPECT_ABS_WRITE32(base_ + OTBN_IMEM_REG_OFFSET + idx_word, imem_data[i]);
    EXPECT_CALL(crc32_, Add32(NotNull(), imem_data[i]));
    EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset)));
    EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset >> 8)));
  }
  EXPECT_CALL(crc32_, Finish(NotNull())).WillOnce(Return(kExpectedChecksum));
  EXPECT_ABS_READ32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, kBadChecksum);

  EXPECT_EQ(sc_otbn_load_app(app), kErrorOtbnBadChecksum);
}

TEST_F(OtbnAppTest, OtbnLoadAppFailureBadDmemChecksum) {
  std::array<uint32_t, 2> imem_data = {0x01234567, 0x89abcdef};
  std::array<uint32_t, 2> dmem_data = {0x456789ab, 0xcdef0123};
  sc_otbn_addr_t dmem_data_offset = 0x12;
  sc_otbn_app_t app = {
      .imem_start = imem_data.data(),
      .imem_end = imem_data.data() + imem_data.size(),
      .dmem_data_start = dmem_data.data(),
      .dmem_data_end = dmem_data.data() + dmem_data.size(),
      .dmem_data_start_addr = dmem_data_offset,
  };

  // `sc_otbn_busy_wait_for_done`
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);
  // `sc_otbn_dmem_sec_wipe`
  ExpectCmdRun(kScOtbnCmdSecWipeDmem, err_bits_ok_, kScOtbnStatusIdle);
  // `sc_otbn_imem_sec_wipe`
  ExpectCmdRun(kScOtbnCmdSecWipeImem, err_bits_ok_, kScOtbnStatusIdle);
  // `sc_otbn_imem_write` succeeds
  ExpectImemWrite(0, imem_data.data(), imem_data.size());
  // `sc_otbn_dmem_write_public` with mismatched checksum
  constexpr uint32_t kExpectedChecksum = 0x11223344;
  constexpr uint32_t kBadChecksum = 0x55667788;
  EXPECT_ABS_WRITE32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, 0);
  EXPECT_CALL(crc32_, Init(NotNull()));
  for (size_t i = 0; i < dmem_data.size(); ++i) {
    size_t idx_word = i * sizeof(uint32_t);
    uint32_t offset = ((dmem_data_offset + idx_word) >> 2) & 0x7FFF;
    EXPECT_ABS_WRITE32(
        base_ + OTBN_DMEM_REG_OFFSET + dmem_data_offset + idx_word,
        dmem_data[i]);
    EXPECT_CALL(crc32_, Add32(NotNull(), dmem_data[i]));
    EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset)));
    EXPECT_CALL(crc32_, Add8(NotNull(), static_cast<uint8_t>(offset >> 8)));
  }
  EXPECT_CALL(crc32_, Finish(NotNull())).WillOnce(Return(kExpectedChecksum));
  EXPECT_ABS_READ32(base_ + OTBN_LOAD_CHECKSUM_REG_OFFSET, kBadChecksum);

  EXPECT_EQ(sc_otbn_load_app(app), kErrorOtbnBadChecksum);
}

TEST_F(OtbnAppTest, OtbnLoadInvalidAppEmptyImem) {
  // Create an invalid app with an empty IMEM range.
  std::array<uint32_t, 0> imem_data = {};
  std::array<uint32_t, 2> dmem_data = {0x456789ab, 0xcdef0123};
  sc_otbn_addr_t dmem_data_offset = 0x12;
  sc_otbn_app_t app = {
      .imem_start = imem_data.data(),
      .imem_end = imem_data.data() + imem_data.size(),
      .dmem_data_start = dmem_data.data(),
      .dmem_data_end = dmem_data.data() + dmem_data.size(),
      .dmem_data_start_addr = dmem_data_offset,
  };

  // Test assumption.
  static_assert(OTBN_DMEM_SIZE_BYTES >= sizeof(uint32_t) * dmem_data.size(),
                "OTBN DMEM size too small");
  static_assert(OTBN_IMEM_SIZE_BYTES >= sizeof(uint32_t) * imem_data.size(),
                "OTBN IMEM size too small");

  EXPECT_EQ(sc_otbn_load_app(app), kErrorOtbnInvalidArgument);
}

TEST_F(OtbnAppTest, OtbnLoadInvalidAppImemOutOfRange) {
  // Create an invalid app with a too-large IMEM range.
  std::array<uint32_t, (OTBN_IMEM_SIZE_BYTES / sizeof(uint32_t)) + 1>
      imem_data = {0};
  std::array<uint32_t, 2> dmem_data = {0x456789ab, 0xcdef0123};
  sc_otbn_addr_t dmem_data_offset = 0x12;
  sc_otbn_app_t app = {
      .imem_start = imem_data.data(),
      .imem_end = imem_data.data() + imem_data.size(),
      .dmem_data_start = dmem_data.data(),
      .dmem_data_end = dmem_data.data() + dmem_data.size(),
      .dmem_data_start_addr = dmem_data_offset,
  };

  // Read twice for hardening.
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);
  EXPECT_ABS_READ32(base_ + OTBN_STATUS_REG_OFFSET, kScOtbnStatusIdle);
  // `sc_otbn_dmem_sec_wipe`
  ExpectCmdRun(kScOtbnCmdSecWipeDmem, err_bits_ok_, kScOtbnStatusIdle);
  // `sc_otbn_imem_sec_wipe`
  ExpectCmdRun(kScOtbnCmdSecWipeImem, err_bits_ok_, kScOtbnStatusIdle);

  EXPECT_EQ(sc_otbn_load_app(app), kErrorOtbnBadOffsetLen);
}

class OtbnWriteTest : public OtbnTest {};

TEST_F(OtbnWriteTest, Success) {
  constexpr uint32_t kDestAddr = 6;
  std::array<uint32_t, 2> test_data = {0x12345678, 0xabcdef01};

  // Test assumption.
  static_assert(
      OTBN_DMEM_SIZE_BYTES >= sizeof(uint32_t) * test_data.size() + kDestAddr,
      "OTBN DMEM size too small.");

  ExpectDmemWrite(kDestAddr, test_data.data(), test_data.size());

  EXPECT_EQ(sc_otbn_dmem_write(2, test_data.data(), kDestAddr), kErrorOk);
}

class OtbnReadTest : public OtbnTest {};

TEST_F(OtbnReadTest, Success) {
  constexpr uint32_t kSrcAddr = 6;
  std::array<uint32_t, 2> test_data = {0};

  // Test assumption.
  static_assert(
      OTBN_DMEM_SIZE_BYTES >= sizeof(uint32_t) * test_data.size() + kSrcAddr,
      "OTBN DMEM size too small.");

  EXPECT_ABS_READ32(base_ + OTBN_DMEM_REG_OFFSET + kSrcAddr, 0x12345678);
  EXPECT_ABS_READ32(base_ + OTBN_DMEM_REG_OFFSET + kSrcAddr + sizeof(uint32_t),
                    0xabcdef01);

  EXPECT_EQ(sc_otbn_dmem_read(2, kSrcAddr, test_data.data()), kErrorOk);
  EXPECT_THAT(test_data, ElementsAre(0x12345678, 0xabcdef01));
}

class DmemSetTest : public OtbnTest {};

TEST_F(DmemSetTest, SuccessWithoutOffset) {
  static_assert(OTBN_DMEM_SIZE_BYTES >= 12, "OTBN DMEM size too small.");
  constexpr uint32_t kPattern = 0xa5a5a5a5;
  ExpectDmemSet(0, kPattern, 3);

  EXPECT_EQ(sc_otbn_dmem_set(3, kPattern, 0), kErrorOk);
}

TEST_F(DmemSetTest, SuccessWithOffset) {
  static_assert(OTBN_DMEM_SIZE_BYTES >= 16, "OTBN DMEM size too small.");
  constexpr uint32_t kPattern = 0x5a5a5a5a;
  constexpr sc_otbn_addr_t kDestAddr = 8;
  ExpectDmemSet(kDestAddr, kPattern, 2);

  EXPECT_EQ(sc_otbn_dmem_set(2, kPattern, kDestAddr), kErrorOk);
}

TEST_F(DmemSetTest, SuccessAtUpperBound) {
  constexpr uint32_t kPattern = 0xa5a5a5a5;
  constexpr sc_otbn_addr_t kDestAddr = OTBN_DMEM_SIZE_BYTES - sizeof(uint32_t);
  ExpectDmemSet(kDestAddr, kPattern, 1);

  EXPECT_EQ(sc_otbn_dmem_set(1, kPattern, kDestAddr), kErrorOk);
}

TEST_F(DmemSetTest, SuccessZeroWords) {
  ExpectDmemSet(0, 0xa5a5a5a5, 0, /*checksum=*/0);

  EXPECT_EQ(sc_otbn_dmem_set(0, 0xa5a5a5a5, 0), kErrorOk);
}

TEST_F(DmemSetTest, FailureBadChecksum) {
  static_assert(OTBN_DMEM_SIZE_BYTES >= 8, "OTBN DMEM size too small.");
  constexpr uint32_t kPattern = 0xa5a5a5a5;
  ExpectDmemSet(0, kPattern, 2, /*checksum=*/0xdeadbeef, /*mismatch=*/true);

  EXPECT_EQ(sc_otbn_dmem_set(2, kPattern, 0), kErrorOtbnBadChecksum);
}

TEST_F(DmemSetTest, FailureOutOfRange) {
  EXPECT_EQ(sc_otbn_dmem_set(2, 0xa5a5a5a5, OTBN_DMEM_SIZE_BYTES),
            kErrorOtbnBadOffsetLen);
}

TEST_F(DmemSetTest, FailureCrossesUpperBound) {
  EXPECT_EQ(
      sc_otbn_dmem_set(2, 0xa5a5a5a5, OTBN_DMEM_SIZE_BYTES - sizeof(uint32_t)),
      kErrorOtbnBadOffsetLen);
}

TEST_F(DmemSetTest, FailureUnalignedDest) {
  EXPECT_EQ(sc_otbn_dmem_set(1, 0xa5a5a5a5, 2), kErrorOtbnBadOffsetLen);
}

TEST_F(DmemSetTest, FailureOverflowNumWords) {
  size_t num_words =
      (std::numeric_limits<uint32_t>::max() / sizeof(uint32_t)) + 1;
  EXPECT_EQ(sc_otbn_dmem_set(num_words, 0xa5a5a5a5, 0), kErrorOtbnBadOffsetLen);
}

TEST_F(DmemSetTest, FailureOverflowOffset) {
  EXPECT_EQ(
      sc_otbn_dmem_set(2, 0xa5a5a5a5, std::numeric_limits<uint32_t>::max()),
      kErrorOtbnBadOffsetLen);
}

class ErrBitsGetTest : public OtbnTest {};

TEST_F(ErrBitsGetTest, Success) {
  constexpr uint32_t kErrBits = (1u << OTBN_ERR_BITS_FATAL_SOFTWARE_BIT) |
                                (1u << OTBN_ERR_BITS_CALL_STACK_BIT);
  EXPECT_ABS_READ32(base_ + OTBN_ERR_BITS_REG_OFFSET, kErrBits);
  EXPECT_EQ(sc_otbn_err_bits_get(), kErrBits);
}
}  // namespace
}  // namespace otbn_unittest
