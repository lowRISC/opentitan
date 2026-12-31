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

TEST_F(RramCtrlTest, Scratch) {
  uint32_t scratch;
  EXPECT_WRITE32(RRAM_CTRL_SCRATCH_REG_OFFSET, 0x89abcdefu);
  EXPECT_DIF_OK(dif_rram_ctrl_set_scratch(&dif_rram_ctrl_, 0x89abcdefu));
  EXPECT_READ32(RRAM_CTRL_SCRATCH_REG_OFFSET, 0x89abcdefu);
  EXPECT_DIF_OK(dif_rram_ctrl_get_scratch(&dif_rram_ctrl_, &scratch));
  EXPECT_EQ(scratch, 0x89abcdefu);
}

// TODO(#30908): add more tests

}  // namespace
}  // namespace dif_rram_ctrl_unittest
