// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/dif/dif_rram_ctrl.h"

#include "gtest/gtest.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/base/mock_mmio.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/dif/dif_base.h"
#include "sw/device/lib/dif/dif_test_base.h"

#include "hw/top/rram_ctrl_regs.h"  // Generated.

namespace dif_rram_ctrl_unittest {
namespace {
using mock_mmio::MmioTest;
using mock_mmio::MockDevice;
using testing::Test;

class RramCtrlTest : public Test, public MmioTest {
 protected:
  void SetUp() {
    ASSERT_DIF_OK(dif_rram_ctrl_init_state(&dif_rram_ctrl_, dev().region()));
  }

  dif_rram_ctrl_state_t dif_rram_ctrl_;
};

TEST_F(RramCtrlTest, NullArgs) {
  dif_rram_ctrl_state_t *handle = &dif_rram_ctrl_;
  EXPECT_DIF_BADARG(dif_rram_ctrl_init_state(nullptr, dev().region()));

  dif_toggle_t toggle_arg = kDifToggleEnabled;
  EXPECT_DIF_BADARG(dif_rram_ctrl_set_rram_enablement(nullptr, toggle_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_rram_enablement(nullptr, &toggle_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_rram_enablement(handle, nullptr));
  EXPECT_DIF_BADARG(dif_rram_ctrl_set_exec_enablement(nullptr, toggle_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_exec_enablement(nullptr, &toggle_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_exec_enablement(handle, nullptr));

  EXPECT_DIF_BADARG(dif_rram_ctrl_start_controller_init(nullptr));

  dif_rram_ctrl_status_t status_arg{};
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_status(nullptr, &status_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_status(handle, nullptr));

  EXPECT_DIF_BADARG(dif_rram_ctrl_start(nullptr, {}));
  EXPECT_DIF_BADARG(dif_rram_ctrl_start_unsafe(nullptr, {}));

  uint32_t data_arg = 0;
  EXPECT_DIF_BADARG(dif_rram_ctrl_wr_fifo_push_unsafe(nullptr, 1, &data_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_wr_fifo_push_unsafe(handle, 1, nullptr));
  EXPECT_DIF_BADARG(dif_rram_ctrl_wr_fifo_push(nullptr, 1, &data_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_wr_fifo_push(handle, 1, nullptr));
  EXPECT_DIF_BADARG(dif_rram_ctrl_read_fifo_pop_unsafe(nullptr, 1, &data_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_read_fifo_pop_unsafe(handle, 1, nullptr));
  EXPECT_DIF_BADARG(dif_rram_ctrl_read_fifo_pop(nullptr, 1, &data_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_read_fifo_pop(handle, 1, nullptr));

  dif_rram_ctrl_error_t error_arg{};
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_error_codes(nullptr, &error_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_error_codes(handle, nullptr));
  EXPECT_DIF_BADARG(dif_rram_ctrl_clear_error_codes(nullptr, {}));

  dif_rram_ctrl_output_t output_arg{};
  EXPECT_DIF_BADARG(dif_rram_ctrl_end(nullptr, &output_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_end(handle, nullptr));

  EXPECT_DIF_BADARG(
      dif_rram_ctrl_set_data_region_enablement(nullptr, 0, toggle_arg));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_get_data_region_enablement(nullptr, 0, &toggle_arg));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_get_data_region_enablement(handle, 0, nullptr));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_set_info_region_enablement(nullptr, {}, toggle_arg));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_get_info_region_enablement(nullptr, {}, &toggle_arg));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_get_info_region_enablement(handle, {}, nullptr));

  dif_rram_ctrl_region_properties_t mp_arg{};
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_set_default_region_properties(nullptr, mp_arg));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_get_default_region_properties(nullptr, &mp_arg));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_get_default_region_properties(handle, nullptr));

  dif_rram_ctrl_data_region_properties_t data_mp_arg = {.base = 0, .size = 1};
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_set_data_region_properties(nullptr, 0, data_mp_arg));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_get_data_region_properties(nullptr, 0, &data_mp_arg));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_get_data_region_properties(handle, 0, nullptr));

  EXPECT_DIF_BADARG(
      dif_rram_ctrl_set_info_region_properties(nullptr, {}, mp_arg));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_get_info_region_properties(nullptr, {}, &mp_arg));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_get_info_region_properties(handle, {}, nullptr));

  bool bool_arg = false;
  EXPECT_DIF_BADARG(dif_rram_ctrl_lock_data_region_properties(nullptr, 0));
  EXPECT_DIF_BADARG(dif_rram_ctrl_lock_info_region_properties(nullptr, {}));
  EXPECT_DIF_BADARG(dif_rram_ctrl_data_region_is_locked(nullptr, 0, &bool_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_data_region_is_locked(handle, 0, nullptr));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_info_region_is_locked(nullptr, {}, &bool_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_info_region_is_locked(handle, {}, nullptr));

  EXPECT_DIF_BADARG(dif_rram_ctrl_set_wr_fifo_watermark(nullptr, 0));
  EXPECT_DIF_BADARG(dif_rram_ctrl_set_read_fifo_watermark(nullptr, 0));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_get_fifo_watermarks(nullptr, &data_arg, &data_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_clear_wr_fifo(nullptr));
  EXPECT_DIF_BADARG(dif_rram_ctrl_clear_rd_fifo(nullptr));

  dif_rram_ctrl_faults_t faults_arg{};
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_faults(nullptr, &faults_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_faults(handle, nullptr));

  dif_rram_ctrl_ecc_errors_t ecc_errors_arg{};
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_ecc_errors(nullptr, &ecc_errors_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_ecc_errors(handle, nullptr));

  dif_rram_ctrl_phy_status_t phy_status_arg{};
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_phy_status(nullptr, &phy_status_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_phy_status(handle, nullptr));

  EXPECT_DIF_BADARG(dif_rram_ctrl_set_scratch(nullptr, 0));
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_scratch(nullptr, &data_arg));
  EXPECT_DIF_BADARG(dif_rram_ctrl_get_scratch(handle, nullptr));
}

TEST_F(RramCtrlTest, RegionOutOfRange) {
  dif_rram_ctrl_state_t *handle = &dif_rram_ctrl_;
  constexpr uint32_t kDataRegion = RRAM_CTRL_PARAM_NUM_REGIONS;
  constexpr dif_rram_ctrl_info_region_t kInfoRegion = {
      .page = RRAM_CTRL_PARAM_NUM_INFO_PAGES};
  dif_toggle_t toggle = kDifToggleEnabled;
  bool locked;
  dif_rram_ctrl_region_properties_t mp{};
  dif_rram_ctrl_data_region_properties_t data_mp = {.base = 0, .size = 1};

  EXPECT_DIF_BADARG(
      dif_rram_ctrl_set_data_region_enablement(handle, kDataRegion, toggle));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_get_data_region_enablement(handle, kDataRegion, &toggle));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_set_data_region_properties(handle, kDataRegion, data_mp));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_get_data_region_properties(handle, kDataRegion, &data_mp));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_lock_data_region_properties(handle, kDataRegion));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_data_region_is_locked(handle, kDataRegion, &locked));

  EXPECT_DIF_BADARG(
      dif_rram_ctrl_set_info_region_enablement(handle, kInfoRegion, toggle));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_get_info_region_enablement(handle, kInfoRegion, &toggle));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_set_info_region_properties(handle, kInfoRegion, mp));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_get_info_region_properties(handle, kInfoRegion, &mp));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_lock_info_region_properties(handle, kInfoRegion));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_info_region_is_locked(handle, kInfoRegion, &locked));
}

TEST_F(RramCtrlTest, DeviceInfo) {
  const dif_rram_ctrl_device_info_t info = dif_rram_ctrl_get_device_info();
  EXPECT_EQ(info.bytes_per_word, RRAM_CTRL_PARAM_BYTES_PER_WORD);
  EXPECT_EQ(info.bytes_per_page, RRAM_CTRL_PARAM_BYTES_PER_PAGE);
  EXPECT_EQ(info.data_pages, RRAM_CTRL_PARAM_NUM_DATA_PAGES);
  EXPECT_EQ(info.info_pages, RRAM_CTRL_PARAM_NUM_INFO_PAGES);
}

TEST_F(RramCtrlTest, EnableRram) {
  // The other fields of the register must keep their value.
  EXPECT_READ32(RRAM_CTRL_DIS_REG_OFFSET, 0x96969);
  EXPECT_WRITE32(RRAM_CTRL_DIS_REG_OFFSET, 0x96966);
  EXPECT_DIF_OK(
      dif_rram_ctrl_set_rram_enablement(&dif_rram_ctrl_, kDifToggleDisabled));
  EXPECT_READ32(RRAM_CTRL_DIS_REG_OFFSET, 0x96966);
  EXPECT_WRITE32(RRAM_CTRL_DIS_REG_OFFSET, 0x96969);
  EXPECT_DIF_OK(
      dif_rram_ctrl_set_rram_enablement(&dif_rram_ctrl_, kDifToggleEnabled));

  dif_toggle_t toggle;
  EXPECT_READ32(RRAM_CTRL_DIS_REG_OFFSET, 0x99996);
  EXPECT_DIF_OK(dif_rram_ctrl_get_rram_enablement(&dif_rram_ctrl_, &toggle));
  EXPECT_EQ(toggle, kDifToggleDisabled);
  EXPECT_READ32(RRAM_CTRL_DIS_REG_OFFSET, RRAM_CTRL_DIS_REG_RESVAL);
  EXPECT_DIF_OK(dif_rram_ctrl_get_rram_enablement(&dif_rram_ctrl_, &toggle));
  EXPECT_EQ(toggle, kDifToggleEnabled);
  // Invalid multi-bit values are reported as disabled.
  EXPECT_READ32(RRAM_CTRL_DIS_REG_OFFSET, 0x99990);
  EXPECT_DIF_OK(dif_rram_ctrl_get_rram_enablement(&dif_rram_ctrl_, &toggle));
  EXPECT_EQ(toggle, kDifToggleDisabled);
}

TEST_F(RramCtrlTest, EnableFetch) {
  dif_toggle_t toggle;
  EXPECT_WRITE32(RRAM_CTRL_EXEC_REG_OFFSET, 0);
  EXPECT_DIF_OK(
      dif_rram_ctrl_set_exec_enablement(&dif_rram_ctrl_, kDifToggleDisabled));
  EXPECT_READ32(RRAM_CTRL_EXEC_REG_OFFSET, 0);
  EXPECT_DIF_OK(dif_rram_ctrl_get_exec_enablement(&dif_rram_ctrl_, &toggle));
  EXPECT_EQ(toggle, kDifToggleDisabled);

  EXPECT_WRITE32(RRAM_CTRL_EXEC_REG_OFFSET, RRAM_CTRL_PARAM_EXEC_EN);
  EXPECT_DIF_OK(
      dif_rram_ctrl_set_exec_enablement(&dif_rram_ctrl_, kDifToggleEnabled));
  EXPECT_READ32(RRAM_CTRL_EXEC_REG_OFFSET, RRAM_CTRL_PARAM_EXEC_EN);
  EXPECT_DIF_OK(dif_rram_ctrl_get_exec_enablement(&dif_rram_ctrl_, &toggle));
  EXPECT_EQ(toggle, kDifToggleEnabled);
}

TEST_F(RramCtrlTest, ControllerInit) {
  EXPECT_READ32(RRAM_CTRL_INIT_REG_OFFSET, 0);
  EXPECT_WRITE32(RRAM_CTRL_INIT_REG_OFFSET, {{RRAM_CTRL_INIT_VAL_BIT, 1}});
  EXPECT_DIF_OK(dif_rram_ctrl_start_controller_init(&dif_rram_ctrl_));

  // Initialization can only be requested once.
  EXPECT_READ32(RRAM_CTRL_INIT_REG_OFFSET, {{RRAM_CTRL_INIT_VAL_BIT, 1}});
  EXPECT_EQ(dif_rram_ctrl_start_controller_init(&dif_rram_ctrl_), kDifError);
}

class TransactionTest : public RramCtrlTest {
 protected:
  void ExpectFifoStatus(bool rd_empty, bool wr_empty) {
    EXPECT_READ32(RRAM_CTRL_STATUS_REG_OFFSET,
                  {
                      {RRAM_CTRL_STATUS_RD_EMPTY_BIT, rd_empty},
                      {RRAM_CTRL_STATUS_WR_EMPTY_BIT, wr_empty},
                  });
  }

  void ExpectRegwen(bool enabled) {
    EXPECT_READ32(RRAM_CTRL_CTRL_REGWEN_REG_OFFSET,
                  {{RRAM_CTRL_CTRL_REGWEN_EN_BIT, enabled}});
  }

  static uint32_t Control(uint32_t op, bool is_info, uint32_t num) {
    return (op << RRAM_CTRL_CONTROL_OP_OFFSET) |
           (static_cast<uint32_t>(is_info) << RRAM_CTRL_CONTROL_PARTITION_BIT) |
           (num << RRAM_CTRL_CONTROL_NUM_OFFSET);
  }

  void ExpectStart(uint32_t control, uint32_t addr) {
    EXPECT_WRITE32(RRAM_CTRL_CONTROL_REG_OFFSET, control);
    EXPECT_WRITE32(RRAM_CTRL_ADDR_REG_OFFSET, addr);
    EXPECT_WRITE32(RRAM_CTRL_CONTROL_REG_OFFSET,
                   control | (1u << RRAM_CTRL_CONTROL_START_BIT));
  }

  void ExpectOpStatus(bool done, bool error) {
    EXPECT_READ32(RRAM_CTRL_OP_STATUS_REG_OFFSET,
                  {
                      {RRAM_CTRL_OP_STATUS_DONE_BIT, done},
                      {RRAM_CTRL_OP_STATUS_ERR_BIT, error},
                  });
  }
};

TEST_F(TransactionTest, Read) {
  const dif_rram_ctrl_transaction_t transaction = {
      .op = kDifRramCtrlOpRead,
      .partition_type = kDifRramCtrlPartitionTypeInfo,
      .byte_address = 0x84,
      .word_count = 0x21,
  };
  const uint32_t control =
      Control(RRAM_CTRL_CONTROL_OP_VALUE_READ, /*is_info=*/true, 0x20);

  // Read FIFO not empty
  ExpectFifoStatus(/*rd_empty=*/false, /*wr_empty=*/true);
  EXPECT_EQ(dif_rram_ctrl_start(&dif_rram_ctrl_, transaction), kDifIpFifoFull);

  // Control register not writable
  ExpectFifoStatus(/*rd_empty=*/true, /*wr_empty=*/true);
  ExpectRegwen(false);
  EXPECT_EQ(dif_rram_ctrl_start(&dif_rram_ctrl_, transaction), kDifUnavailable);
  EXPECT_FALSE(dif_rram_ctrl_.transaction_pending);

  // Read transaction setup is successful
  ExpectFifoStatus(/*rd_empty=*/true, /*wr_empty=*/true);
  ExpectRegwen(true);
  ExpectStart(control, 0x84);
  EXPECT_DIF_OK(dif_rram_ctrl_start(&dif_rram_ctrl_, transaction));
  EXPECT_TRUE(dif_rram_ctrl_.transaction_pending);

  // No other transaction can be started in the meantime
  EXPECT_EQ(dif_rram_ctrl_start(&dif_rram_ctrl_, transaction), kDifUnavailable);

  // Writing data or reading too much data is rejected
  uint32_t data[0x22] = {0};
  EXPECT_READ32(RRAM_CTRL_CONTROL_REG_OFFSET, control);
  EXPECT_EQ(dif_rram_ctrl_wr_fifo_push(&dif_rram_ctrl_, 1, data), kDifError);
  EXPECT_DIF_BADARG(dif_rram_ctrl_read_fifo_pop(&dif_rram_ctrl_, 0x22, data));

  // Read the data in two steps
  EXPECT_READ32(RRAM_CTRL_CONTROL_REG_OFFSET, control);
  for (uint32_t i = 0; i < 0x20; ++i) {
    EXPECT_READ32(RRAM_CTRL_RD_FIFO_REG_OFFSET, i + 1);
  }
  EXPECT_DIF_OK(dif_rram_ctrl_read_fifo_pop(&dif_rram_ctrl_, 0x20, data));

  // The transaction cannot be completed before all data is read
  dif_rram_ctrl_output_t output;
  ExpectOpStatus(/*done=*/true, /*error=*/false);
  EXPECT_EQ(dif_rram_ctrl_end(&dif_rram_ctrl_, &output), kDifIpFifoFull);

  EXPECT_READ32(RRAM_CTRL_CONTROL_REG_OFFSET, control);
  EXPECT_READ32(RRAM_CTRL_RD_FIFO_REG_OFFSET, 0x21);
  EXPECT_DIF_OK(dif_rram_ctrl_read_fifo_pop(&dif_rram_ctrl_, 1, &data[0x20]));
  for (uint32_t i = 0; i < 0x21; ++i) {
    EXPECT_EQ(data[i], i + 1);
  }

  // Complete the transaction with an error
  ExpectOpStatus(/*done=*/false, /*error=*/false);
  EXPECT_EQ(dif_rram_ctrl_end(&dif_rram_ctrl_, &output), kDifUnavailable);
  EXPECT_TRUE(dif_rram_ctrl_.transaction_pending);

  ExpectOpStatus(/*done=*/true, /*error=*/true);
  EXPECT_READ32(RRAM_CTRL_ERR_CODE_REG_OFFSET,
                {{RRAM_CTRL_ERR_CODE_RD_ERR_BIT, 1}});
  EXPECT_READ32(RRAM_CTRL_ERR_ADDR_REG_OFFSET, 0x90);
  EXPECT_WRITE32(RRAM_CTRL_OP_STATUS_REG_OFFSET, 0);
  EXPECT_DIF_OK(dif_rram_ctrl_end(&dif_rram_ctrl_, &output));
  EXPECT_FALSE(dif_rram_ctrl_.transaction_pending);
  EXPECT_TRUE(output.operation_done);
  EXPECT_TRUE(output.operation_error);
  EXPECT_EQ(output.error_code.address, 0x90);
  EXPECT_FALSE(output.error_code.codes.operation_error);
  EXPECT_FALSE(output.error_code.codes.memory_protection_error);
  EXPECT_TRUE(output.error_code.codes.read_error);
  EXPECT_FALSE(output.error_code.codes.write_error);
}

TEST_F(TransactionTest, Write) {
  const dif_rram_ctrl_transaction_t transaction = {
      .op = kDifRramCtrlOpWrite,
      .partition_type = kDifRramCtrlPartitionTypeData,
      .byte_address = 0x1810,
      .word_count = 0x14,
  };
  const uint32_t control =
      Control(RRAM_CTRL_CONTROL_OP_VALUE_WRITE, /*is_info=*/false, 0x13);

  // Write FIFO not empty
  ExpectFifoStatus(/*rd_empty=*/true, /*wr_empty=*/false);
  EXPECT_EQ(dif_rram_ctrl_start(&dif_rram_ctrl_, transaction), kDifIpFifoFull);

  // Write transaction setup is successful
  ExpectFifoStatus(/*rd_empty=*/true, /*wr_empty=*/true);
  ExpectRegwen(true);
  ExpectStart(control, 0x1810);
  EXPECT_DIF_OK(dif_rram_ctrl_start(&dif_rram_ctrl_, transaction));

  // Reading data or writing too much data is rejected
  uint32_t data[0x15] = {0};
  EXPECT_READ32(RRAM_CTRL_CONTROL_REG_OFFSET, control);
  EXPECT_EQ(dif_rram_ctrl_read_fifo_pop(&dif_rram_ctrl_, 1, data), kDifError);
  EXPECT_DIF_BADARG(dif_rram_ctrl_wr_fifo_push(&dif_rram_ctrl_, 0x15, data));

  // Write out the data
  EXPECT_READ32(RRAM_CTRL_CONTROL_REG_OFFSET, control);
  for (uint32_t i = 0; i < 0x14; ++i) {
    data[i] = i + 1;
    EXPECT_WRITE32(RRAM_CTRL_WR_FIFO_REG_OFFSET, i + 1);
  }
  EXPECT_DIF_OK(dif_rram_ctrl_wr_fifo_push(&dif_rram_ctrl_, 0x14, data));

  // Complete the transaction
  dif_rram_ctrl_output_t output;
  ExpectOpStatus(/*done=*/true, /*error=*/false);
  EXPECT_READ32(RRAM_CTRL_ERR_CODE_REG_OFFSET, 0);
  EXPECT_READ32(RRAM_CTRL_ERR_ADDR_REG_OFFSET, 0);
  EXPECT_WRITE32(RRAM_CTRL_OP_STATUS_REG_OFFSET, 0);
  EXPECT_DIF_OK(dif_rram_ctrl_end(&dif_rram_ctrl_, &output));
  EXPECT_FALSE(dif_rram_ctrl_.transaction_pending);
  EXPECT_TRUE(output.operation_done);
  EXPECT_FALSE(output.operation_error);
}

TEST_F(TransactionTest, Rewrite) {
  const dif_rram_ctrl_transaction_t transaction = {
      .op = kDifRramCtrlOpRewrite,
      .partition_type = kDifRramCtrlPartitionTypeData,
      .byte_address = 0x40,
      .word_count = 1,
  };
  ExpectFifoStatus(/*rd_empty=*/true, /*wr_empty=*/true);
  ExpectRegwen(true);
  ExpectStart(Control(RRAM_CTRL_CONTROL_OP_VALUE_REWRITE, /*is_info=*/false, 0),
              0x40);
  EXPECT_DIF_OK(dif_rram_ctrl_start(&dif_rram_ctrl_, transaction));

  // A rewrite does not use the FIFOs, so it can be completed right away
  dif_rram_ctrl_output_t output;
  ExpectOpStatus(/*done=*/true, /*error=*/false);
  EXPECT_READ32(RRAM_CTRL_ERR_CODE_REG_OFFSET, 0);
  EXPECT_READ32(RRAM_CTRL_ERR_ADDR_REG_OFFSET, 0);
  EXPECT_WRITE32(RRAM_CTRL_OP_STATUS_REG_OFFSET, 0);
  EXPECT_DIF_OK(dif_rram_ctrl_end(&dif_rram_ctrl_, &output));
  EXPECT_FALSE(dif_rram_ctrl_.transaction_pending);
}

TEST_F(TransactionTest, WordCountLimits) {
  constexpr uint32_t kMaxWords = RRAM_CTRL_CONTROL_NUM_MASK + 1;
  dif_rram_ctrl_transaction_t transaction = {
      .op = kDifRramCtrlOpRead,
      .partition_type = kDifRramCtrlPartitionTypeData,
      .byte_address = 0,
      .word_count = 0,
  };
  EXPECT_DIF_BADARG(dif_rram_ctrl_start(&dif_rram_ctrl_, transaction));
  transaction.word_count = kMaxWords + 1;
  EXPECT_DIF_BADARG(dif_rram_ctrl_start(&dif_rram_ctrl_, transaction));

  transaction.word_count = kMaxWords;
  ExpectFifoStatus(/*rd_empty=*/true, /*wr_empty=*/true);
  ExpectRegwen(true);
  ExpectStart(Control(RRAM_CTRL_CONTROL_OP_VALUE_READ, /*is_info=*/false,
                      RRAM_CTRL_CONTROL_NUM_MASK),
              0);
  EXPECT_DIF_OK(dif_rram_ctrl_start(&dif_rram_ctrl_, transaction));
}

TEST_F(TransactionTest, WriteAlignment) {
  // Writes must start at a 16-byte boundary and cover full 16-byte words.
  dif_rram_ctrl_transaction_t transaction = {
      .op = kDifRramCtrlOpWrite,
      .partition_type = kDifRramCtrlPartitionTypeData,
      .byte_address = 0x10,
      .word_count = 3,
  };
  EXPECT_DIF_BADARG(dif_rram_ctrl_start(&dif_rram_ctrl_, transaction));
  transaction.word_count = 4;
  for (uint32_t offset : {4, 8, 12}) {
    transaction.byte_address = 0x10 + offset;
    EXPECT_DIF_BADARG(dif_rram_ctrl_start(&dif_rram_ctrl_, transaction));
  }
}

TEST_F(TransactionTest, NotPending) {
  uint32_t data = 0;
  dif_rram_ctrl_output_t output;
  EXPECT_EQ(dif_rram_ctrl_wr_fifo_push(&dif_rram_ctrl_, 1, &data), kDifError);
  EXPECT_EQ(dif_rram_ctrl_read_fifo_pop(&dif_rram_ctrl_, 1, &data), kDifError);
  EXPECT_EQ(dif_rram_ctrl_end(&dif_rram_ctrl_, &output), kDifError);
}

TEST_F(RramCtrlTest, ClearErrorCodes) {
  EXPECT_WRITE32(RRAM_CTRL_ERR_CODE_REG_OFFSET,
                 {
                     {RRAM_CTRL_ERR_CODE_OP_ERR_BIT, 1},
                     {RRAM_CTRL_ERR_CODE_WR_ERR_BIT, 1},
                 });
  EXPECT_DIF_OK(dif_rram_ctrl_clear_error_codes(
      &dif_rram_ctrl_, {.operation_error = true, .write_error = true}));
  EXPECT_WRITE32(RRAM_CTRL_ERR_CODE_REG_OFFSET,
                 {
                     {RRAM_CTRL_ERR_CODE_MP_ERR_BIT, 1},
                     {RRAM_CTRL_ERR_CODE_RD_ERR_BIT, 1},
                 });
  EXPECT_DIF_OK(dif_rram_ctrl_clear_error_codes(
      &dif_rram_ctrl_, {.memory_protection_error = true, .read_error = true}));
}

TEST_F(RramCtrlTest, DefaultRegion) {
  dif_rram_ctrl_region_properties_t mp = {
      .rd_en = kMultiBitBool4True,
      .wr_en = kMultiBitBool4False,
      .scramble_en = kMultiBitBool4False,
      .ecc_en = kMultiBitBool4True,
  };
  EXPECT_WRITE32(RRAM_CTRL_DEFAULT_REGION_REG_OFFSET, 0x6996);
  EXPECT_DIF_OK(
      dif_rram_ctrl_set_default_region_properties(&dif_rram_ctrl_, mp));

  EXPECT_READ32(RRAM_CTRL_DEFAULT_REGION_REG_OFFSET, 0x9669);
  EXPECT_DIF_OK(
      dif_rram_ctrl_get_default_region_properties(&dif_rram_ctrl_, &mp));
  EXPECT_EQ(mp.rd_en, kMultiBitBool4False);
  EXPECT_EQ(mp.wr_en, kMultiBitBool4True);
  EXPECT_EQ(mp.scramble_en, kMultiBitBool4True);
  EXPECT_EQ(mp.ecc_en, kMultiBitBool4False);
}

TEST_F(RramCtrlTest, ConfigureDataRegion) {
  // Uses a few different regions throughout to test the addressing
  dif_rram_ctrl_data_region_properties_t data_mp = {
      .base = 0x48,
      .size = 0x9a,
      .properties =
          {
              .rd_en = kMultiBitBool4False,
              .wr_en = kMultiBitBool4True,
              .scramble_en = kMultiBitBool4False,
              .ecc_en = kMultiBitBool4True,
          },
  };

  // The enable field must keep its value.
  // The hardware includes the page at `BASE + SIZE` in the region.
  EXPECT_READ32(RRAM_CTRL_REGION_CFG_REGWEN_2_REG_OFFSET, 1);
  EXPECT_READ32(RRAM_CTRL_MP_REGION_CFG_2_REG_OFFSET, 0x99996);
  EXPECT_WRITE32(RRAM_CTRL_MP_REGION_CFG_2_REG_OFFSET, 0x69696);
  EXPECT_WRITE32(RRAM_CTRL_MP_REGION_2_REG_OFFSET,
                 {
                     {RRAM_CTRL_MP_REGION_2_BASE_2_OFFSET, 0x48},
                     {RRAM_CTRL_MP_REGION_2_SIZE_2_OFFSET, 0x99},
                 });
  EXPECT_DIF_OK(
      dif_rram_ctrl_set_data_region_properties(&dif_rram_ctrl_, 2, data_mp));

  EXPECT_READ32(RRAM_CTRL_MP_REGION_CFG_7_REG_OFFSET, 0x96966);
  EXPECT_READ32(RRAM_CTRL_MP_REGION_7_REG_OFFSET,
                {
                    {RRAM_CTRL_MP_REGION_7_BASE_7_OFFSET, 0x123},
                    {RRAM_CTRL_MP_REGION_7_SIZE_7_OFFSET, 0},
                });
  EXPECT_DIF_OK(
      dif_rram_ctrl_get_data_region_properties(&dif_rram_ctrl_, 7, &data_mp));
  EXPECT_EQ(data_mp.base, 0x123);
  EXPECT_EQ(data_mp.size, 1);
  EXPECT_EQ(data_mp.properties.rd_en, kMultiBitBool4True);
  EXPECT_EQ(data_mp.properties.wr_en, kMultiBitBool4False);
  EXPECT_EQ(data_mp.properties.scramble_en, kMultiBitBool4True);
  EXPECT_EQ(data_mp.properties.ecc_en, kMultiBitBool4False);

  // Enable and disable the region
  EXPECT_READ32(RRAM_CTRL_REGION_CFG_REGWEN_3_REG_OFFSET, 1);
  EXPECT_READ32(RRAM_CTRL_MP_REGION_CFG_3_REG_OFFSET, 0x69699);
  EXPECT_WRITE32(RRAM_CTRL_MP_REGION_CFG_3_REG_OFFSET, 0x69696);
  EXPECT_DIF_OK(dif_rram_ctrl_set_data_region_enablement(&dif_rram_ctrl_, 3,
                                                         kDifToggleEnabled));
  EXPECT_READ32(RRAM_CTRL_REGION_CFG_REGWEN_3_REG_OFFSET, 1);
  EXPECT_READ32(RRAM_CTRL_MP_REGION_CFG_3_REG_OFFSET, 0x69696);
  EXPECT_WRITE32(RRAM_CTRL_MP_REGION_CFG_3_REG_OFFSET, 0x69699);
  EXPECT_DIF_OK(dif_rram_ctrl_set_data_region_enablement(&dif_rram_ctrl_, 3,
                                                         kDifToggleDisabled));

  dif_toggle_t toggle;
  EXPECT_READ32(RRAM_CTRL_MP_REGION_CFG_4_REG_OFFSET, 0x99996);
  EXPECT_DIF_OK(
      dif_rram_ctrl_get_data_region_enablement(&dif_rram_ctrl_, 4, &toggle));
  EXPECT_EQ(toggle, kDifToggleEnabled);
  EXPECT_READ32(RRAM_CTRL_MP_REGION_CFG_4_REG_OFFSET, 0x66669);
  EXPECT_DIF_OK(
      dif_rram_ctrl_get_data_region_enablement(&dif_rram_ctrl_, 4, &toggle));
  EXPECT_EQ(toggle, kDifToggleDisabled);
}

TEST_F(RramCtrlTest, DataRegionBounds) {
  // The OTP pages at the end of the data partition cannot be part of a region.
  constexpr uint32_t kUsablePages =
      RRAM_CTRL_PARAM_NUM_DATA_PAGES - RRAM_CTRL_PARAM_NUM_OTP_PAGES;
  dif_rram_ctrl_data_region_properties_t data_mp = {
      .base = 0,
      .size = 0,
      .properties =
          {
              .rd_en = kMultiBitBool4True,
              .wr_en = kMultiBitBool4True,
              .scramble_en = kMultiBitBool4True,
              .ecc_en = kMultiBitBool4True,
          },
  };
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_set_data_region_properties(&dif_rram_ctrl_, 0, data_mp));
  data_mp.size = kUsablePages + 1;
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_set_data_region_properties(&dif_rram_ctrl_, 0, data_mp));
  data_mp.base = kUsablePages;
  data_mp.size = 1;
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_set_data_region_properties(&dif_rram_ctrl_, 0, data_mp));

  data_mp.base = 0;
  data_mp.size = kUsablePages;
  EXPECT_READ32(RRAM_CTRL_REGION_CFG_REGWEN_0_REG_OFFSET, 1);
  EXPECT_READ32(RRAM_CTRL_MP_REGION_CFG_0_REG_OFFSET, 0x99999);
  EXPECT_WRITE32(RRAM_CTRL_MP_REGION_CFG_0_REG_OFFSET, 0x66669);
  EXPECT_WRITE32(RRAM_CTRL_MP_REGION_0_REG_OFFSET,
                 {{RRAM_CTRL_MP_REGION_0_SIZE_0_OFFSET, kUsablePages - 1}});
  EXPECT_DIF_OK(
      dif_rram_ctrl_set_data_region_properties(&dif_rram_ctrl_, 0, data_mp));
}

TEST_F(RramCtrlTest, LockDataRegion) {
  EXPECT_READ32(RRAM_CTRL_REGION_CFG_REGWEN_3_REG_OFFSET, 1);
  EXPECT_WRITE32(RRAM_CTRL_REGION_CFG_REGWEN_3_REG_OFFSET, 0);
  EXPECT_DIF_OK(dif_rram_ctrl_lock_data_region_properties(&dif_rram_ctrl_, 3));

  bool locked;
  EXPECT_READ32(RRAM_CTRL_REGION_CFG_REGWEN_7_REG_OFFSET, 1);
  EXPECT_DIF_OK(
      dif_rram_ctrl_data_region_is_locked(&dif_rram_ctrl_, 7, &locked));
  EXPECT_FALSE(locked);
  EXPECT_READ32(RRAM_CTRL_REGION_CFG_REGWEN_7_REG_OFFSET, 0);
  EXPECT_DIF_OK(
      dif_rram_ctrl_data_region_is_locked(&dif_rram_ctrl_, 7, &locked));
  EXPECT_TRUE(locked);

  // A locked region cannot be changed
  EXPECT_READ32(RRAM_CTRL_REGION_CFG_REGWEN_3_REG_OFFSET, 0);
  EXPECT_EQ(dif_rram_ctrl_set_data_region_properties(&dif_rram_ctrl_, 3,
                                                     {.base = 0, .size = 1}),
            kDifLocked);
  EXPECT_READ32(RRAM_CTRL_REGION_CFG_REGWEN_3_REG_OFFSET, 0);
  EXPECT_EQ(dif_rram_ctrl_set_data_region_enablement(&dif_rram_ctrl_, 3,
                                                     kDifToggleEnabled),
            kDifLocked);
  EXPECT_READ32(RRAM_CTRL_REGION_CFG_REGWEN_3_REG_OFFSET, 0);
  EXPECT_EQ(dif_rram_ctrl_lock_data_region_properties(&dif_rram_ctrl_, 3),
            kDifLocked);
}

TEST_F(RramCtrlTest, ConfigureInfoRegion) {
  // Uses a few different pages throughout to test the addressing
  dif_rram_ctrl_region_properties_t mp = {
      .rd_en = kMultiBitBool4True,
      .wr_en = kMultiBitBool4False,
      .scramble_en = kMultiBitBool4True,
      .ecc_en = kMultiBitBool4False,
  };
  EXPECT_READ32(RRAM_CTRL_INFO_REGWEN_2_REG_OFFSET, 1);
  EXPECT_READ32(RRAM_CTRL_INFO_PAGE_CFG_2_REG_OFFSET, 0x99996);
  EXPECT_WRITE32(RRAM_CTRL_INFO_PAGE_CFG_2_REG_OFFSET, 0x96966);
  EXPECT_DIF_OK(dif_rram_ctrl_set_info_region_properties(&dif_rram_ctrl_,
                                                         {.page = 2}, mp));

  EXPECT_READ32(RRAM_CTRL_INFO_PAGE_CFG_7_REG_OFFSET, 0x69699);
  EXPECT_DIF_OK(dif_rram_ctrl_get_info_region_properties(&dif_rram_ctrl_,
                                                         {.page = 7}, &mp));
  EXPECT_EQ(mp.rd_en, kMultiBitBool4False);
  EXPECT_EQ(mp.wr_en, kMultiBitBool4True);
  EXPECT_EQ(mp.scramble_en, kMultiBitBool4False);
  EXPECT_EQ(mp.ecc_en, kMultiBitBool4True);

  EXPECT_READ32(RRAM_CTRL_INFO_REGWEN_3_REG_OFFSET, 1);
  EXPECT_READ32(RRAM_CTRL_INFO_PAGE_CFG_3_REG_OFFSET, 0x96969);
  EXPECT_WRITE32(RRAM_CTRL_INFO_PAGE_CFG_3_REG_OFFSET, 0x96966);
  EXPECT_DIF_OK(dif_rram_ctrl_set_info_region_enablement(
      &dif_rram_ctrl_, {.page = 3}, kDifToggleEnabled));
  EXPECT_READ32(RRAM_CTRL_INFO_REGWEN_3_REG_OFFSET, 1);
  EXPECT_READ32(RRAM_CTRL_INFO_PAGE_CFG_3_REG_OFFSET, 0x96966);
  EXPECT_WRITE32(RRAM_CTRL_INFO_PAGE_CFG_3_REG_OFFSET, 0x96969);
  EXPECT_DIF_OK(dif_rram_ctrl_set_info_region_enablement(
      &dif_rram_ctrl_, {.page = 3}, kDifToggleDisabled));

  dif_toggle_t toggle;
  EXPECT_READ32(RRAM_CTRL_INFO_PAGE_CFG_4_REG_OFFSET, 0x99996);
  EXPECT_DIF_OK(dif_rram_ctrl_get_info_region_enablement(&dif_rram_ctrl_,
                                                         {.page = 4}, &toggle));
  EXPECT_EQ(toggle, kDifToggleEnabled);
  EXPECT_READ32(RRAM_CTRL_INFO_PAGE_CFG_4_REG_OFFSET, 0x66669);
  EXPECT_DIF_OK(dif_rram_ctrl_get_info_region_enablement(&dif_rram_ctrl_,
                                                         {.page = 4}, &toggle));
  EXPECT_EQ(toggle, kDifToggleDisabled);
}

TEST_F(RramCtrlTest, LockInfoRegion) {
  EXPECT_READ32(RRAM_CTRL_INFO_REGWEN_5_REG_OFFSET, 1);
  EXPECT_WRITE32(RRAM_CTRL_INFO_REGWEN_5_REG_OFFSET, 0);
  EXPECT_DIF_OK(
      dif_rram_ctrl_lock_info_region_properties(&dif_rram_ctrl_, {.page = 5}));

  bool locked;
  EXPECT_READ32(RRAM_CTRL_INFO_REGWEN_7_REG_OFFSET, 1);
  EXPECT_DIF_OK(dif_rram_ctrl_info_region_is_locked(&dif_rram_ctrl_,
                                                    {.page = 7}, &locked));
  EXPECT_FALSE(locked);
  EXPECT_READ32(RRAM_CTRL_INFO_REGWEN_7_REG_OFFSET, 0);
  EXPECT_DIF_OK(dif_rram_ctrl_info_region_is_locked(&dif_rram_ctrl_,
                                                    {.page = 7}, &locked));
  EXPECT_TRUE(locked);

  // A locked page cannot be changed
  EXPECT_READ32(RRAM_CTRL_INFO_REGWEN_5_REG_OFFSET, 0);
  EXPECT_EQ(dif_rram_ctrl_set_info_region_properties(&dif_rram_ctrl_,
                                                     {.page = 5}, {}),
            kDifLocked);
  EXPECT_READ32(RRAM_CTRL_INFO_REGWEN_5_REG_OFFSET, 0);
  EXPECT_EQ(dif_rram_ctrl_set_info_region_enablement(
                &dif_rram_ctrl_, {.page = 5}, kDifToggleEnabled),
            kDifLocked);
  EXPECT_READ32(RRAM_CTRL_INFO_REGWEN_5_REG_OFFSET, 0);
  EXPECT_EQ(
      dif_rram_ctrl_lock_info_region_properties(&dif_rram_ctrl_, {.page = 5}),
      kDifLocked);
}

TEST_F(RramCtrlTest, Fifos) {
  EXPECT_READ32(RRAM_CTRL_FIFO_LVL_REG_OFFSET, 0x0f0f);
  EXPECT_WRITE32(RRAM_CTRL_FIFO_LVL_REG_OFFSET, 0x0f1f);
  EXPECT_DIF_OK(dif_rram_ctrl_set_wr_fifo_watermark(&dif_rram_ctrl_, 0x1f));
  EXPECT_READ32(RRAM_CTRL_FIFO_LVL_REG_OFFSET, 0x0f0f);
  EXPECT_WRITE32(RRAM_CTRL_FIFO_LVL_REG_OFFSET, 0x1f0f);
  EXPECT_DIF_OK(dif_rram_ctrl_set_read_fifo_watermark(&dif_rram_ctrl_, 0x1f));
  EXPECT_DIF_BADARG(dif_rram_ctrl_set_wr_fifo_watermark(&dif_rram_ctrl_, 0x20));
  EXPECT_DIF_BADARG(
      dif_rram_ctrl_set_read_fifo_watermark(&dif_rram_ctrl_, 0x20));

  uint32_t write_level, read_level;
  EXPECT_READ32(RRAM_CTRL_FIFO_LVL_REG_OFFSET,
                {
                    {RRAM_CTRL_FIFO_LVL_WR_OFFSET, 9},
                    {RRAM_CTRL_FIFO_LVL_RD_OFFSET, 13},
                });
  EXPECT_DIF_OK(dif_rram_ctrl_get_fifo_watermarks(&dif_rram_ctrl_, &write_level,
                                                  &read_level));
  EXPECT_EQ(write_level, 9);
  EXPECT_EQ(read_level, 13);
  // Both outputs are optional
  EXPECT_READ32(RRAM_CTRL_FIFO_LVL_REG_OFFSET, 0);
  EXPECT_DIF_OK(
      dif_rram_ctrl_get_fifo_watermarks(&dif_rram_ctrl_, nullptr, nullptr));

  EXPECT_WRITE32(RRAM_CTRL_FIFO_CLR_REG_OFFSET,
                 {{RRAM_CTRL_FIFO_CLR_WR_BIT, 1}});
  EXPECT_DIF_OK(dif_rram_ctrl_clear_wr_fifo(&dif_rram_ctrl_));
  EXPECT_WRITE32(RRAM_CTRL_FIFO_CLR_REG_OFFSET,
                 {{RRAM_CTRL_FIFO_CLR_RD_BIT, 1}});
  EXPECT_DIF_OK(dif_rram_ctrl_clear_rd_fifo(&dif_rram_ctrl_));
}

TEST_F(RramCtrlTest, StatusBits) {
  // Set one bit at a time to check that each bit maps to the right field.
  for (uint32_t bit = 0; bit < 32; ++bit) {
    SCOPED_TRACE(bit);
    const uint32_t reg = 1u << bit;

    dif_rram_ctrl_status_t status;
    EXPECT_READ32(RRAM_CTRL_STATUS_REG_OFFSET, reg);
    EXPECT_DIF_OK(dif_rram_ctrl_get_status(&dif_rram_ctrl_, &status));
    EXPECT_EQ(status.read_fifo_full, bit == RRAM_CTRL_STATUS_RD_FULL_BIT);
    EXPECT_EQ(status.read_fifo_empty, bit == RRAM_CTRL_STATUS_RD_EMPTY_BIT);
    EXPECT_EQ(status.write_fifo_full, bit == RRAM_CTRL_STATUS_WR_FULL_BIT);
    EXPECT_EQ(status.write_fifo_empty, bit == RRAM_CTRL_STATUS_WR_EMPTY_BIT);
    EXPECT_EQ(status.controller_init_done,
              bit == RRAM_CTRL_STATUS_INIT_DONE_BIT);
    EXPECT_EQ(status.controller_keys_valid,
              bit == RRAM_CTRL_STATUS_KEYS_VALID_BIT);

    dif_rram_ctrl_error_t error;
    EXPECT_READ32(RRAM_CTRL_ERR_CODE_REG_OFFSET, reg);
    EXPECT_READ32(RRAM_CTRL_ERR_ADDR_REG_OFFSET, 0x1effe0);
    EXPECT_DIF_OK(dif_rram_ctrl_get_error_codes(&dif_rram_ctrl_, &error));
    EXPECT_EQ(error.address, 0x1effe0);
    EXPECT_EQ(error.codes.operation_error,
              bit == RRAM_CTRL_ERR_CODE_OP_ERR_BIT);
    EXPECT_EQ(error.codes.memory_protection_error,
              bit == RRAM_CTRL_ERR_CODE_MP_ERR_BIT);
    EXPECT_EQ(error.codes.read_error, bit == RRAM_CTRL_ERR_CODE_RD_ERR_BIT);
    EXPECT_EQ(error.codes.write_error, bit == RRAM_CTRL_ERR_CODE_WR_ERR_BIT);

    dif_rram_ctrl_faults_t faults;
    EXPECT_READ32(RRAM_CTRL_FAULT_STATUS_REG_OFFSET, reg);
    EXPECT_DIF_OK(dif_rram_ctrl_get_faults(&dif_rram_ctrl_, &faults));
    EXPECT_EQ(faults.lcmgr_operation_error,
              bit == RRAM_CTRL_FAULT_STATUS_LCMGR_OP_ERR_BIT);
    EXPECT_EQ(faults.lcmgr_memory_protection_error,
              bit == RRAM_CTRL_FAULT_STATUS_LCMGR_MP_ERR_BIT);
    EXPECT_EQ(faults.lcmgr_read_error,
              bit == RRAM_CTRL_FAULT_STATUS_LCMGR_RD_ERR_BIT);
    EXPECT_EQ(faults.lcmgr_write_error,
              bit == RRAM_CTRL_FAULT_STATUS_LCMGR_WR_ERR_BIT);
    EXPECT_EQ(faults.otp_operation_error,
              bit == RRAM_CTRL_FAULT_STATUS_OTP_OP_ERR_BIT);
    EXPECT_EQ(faults.otp_memory_protection_error,
              bit == RRAM_CTRL_FAULT_STATUS_OTP_MP_ERR_BIT);
    EXPECT_EQ(faults.otp_read_error,
              bit == RRAM_CTRL_FAULT_STATUS_OTP_RD_ERR_BIT);
    EXPECT_EQ(faults.otp_write_error,
              bit == RRAM_CTRL_FAULT_STATUS_OTP_WR_ERR_BIT);

    dif_rram_ctrl_phy_status_t phy_status;
    EXPECT_READ32(RRAM_CTRL_PHY_STATUS_REG_OFFSET, reg);
    EXPECT_DIF_OK(dif_rram_ctrl_get_phy_status(&dif_rram_ctrl_, &phy_status));
    EXPECT_EQ(phy_status.phy_init_done,
              bit == RRAM_CTRL_PHY_STATUS_INIT_DONE_BIT);
    EXPECT_EQ(phy_status.phy_wr_busy, bit == RRAM_CTRL_PHY_STATUS_WR_BUSY_BIT);
  }
}

TEST_F(RramCtrlTest, EccErrors) {
  dif_rram_ctrl_ecc_errors_t errors;
  EXPECT_READ32(RRAM_CTRL_CORR1_ERR_CNT_REG_OFFSET, 7);
  EXPECT_READ32(RRAM_CTRL_CORR1_ERR_LOC_REG_OFFSET,
                {
                    {RRAM_CTRL_CORR1_ERR_LOC_ADDR_OFFSET, 0x123450},
                    {RRAM_CTRL_CORR1_ERR_LOC_PART_BIT, 1},
                });
  EXPECT_READ32(RRAM_CTRL_CORR2_ERR_CNT_REG_OFFSET, 11);
  EXPECT_READ32(RRAM_CTRL_CORR2_ERR_LOC_REG_OFFSET,
                {
                    {RRAM_CTRL_CORR2_ERR_LOC_ADDR_OFFSET, 0x1fedc0},
                    {RRAM_CTRL_CORR2_ERR_LOC_PART_BIT, 0},
                });
  EXPECT_DIF_OK(dif_rram_ctrl_get_ecc_errors(&dif_rram_ctrl_, &errors));
  EXPECT_EQ(errors.corr1_error_count, 7);
  EXPECT_EQ(errors.last_corr1_error_address, 0x123450);
  EXPECT_EQ(errors.last_corr1_error_partition, kDifRramCtrlPartitionTypeInfo);
  EXPECT_EQ(errors.corr2_error_count, 11);
  EXPECT_EQ(errors.last_corr2_error_address, 0x1fedc0);
  EXPECT_EQ(errors.last_corr2_error_partition, kDifRramCtrlPartitionTypeData);
}

TEST_F(RramCtrlTest, Scratch) {
  uint32_t scratch;
  EXPECT_WRITE32(RRAM_CTRL_SCRATCH_REG_OFFSET, 0x89abcdefu);
  EXPECT_DIF_OK(dif_rram_ctrl_set_scratch(&dif_rram_ctrl_, 0x89abcdefu));
  EXPECT_READ32(RRAM_CTRL_SCRATCH_REG_OFFSET, 0x89abcdefu);
  EXPECT_DIF_OK(dif_rram_ctrl_get_scratch(&dif_rram_ctrl_, &scratch));
  EXPECT_EQ(scratch, 0x89abcdefu);
}

}  // namespace
}  // namespace dif_rram_ctrl_unittest
