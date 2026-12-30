// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/dif/dif_keymgr_dpe.h"

#include <array>

#include "gtest/gtest.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/base/mock_mmio.h"
#include "sw/device/lib/dif/dif_base.h"
#include "sw/device/lib/dif/dif_test_base.h"

#include "hw/top/keymgr_dpe_regs.h"  // Generated

namespace dif_keymgr_dpe_unittest {
namespace {

class SlotRangeTest : public testing::Test, public mock_mmio::MmioTest {
 protected:
  // The slot fields of `CONTROL_SHADOWED` would truncate this index to slot 0.
  static constexpr uint32_t kBadSlot = KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT;

  dif_keymgr_dpe_t keymgr_dpe_ = {.base_addr = dev().region()};
};

TEST_F(SlotRangeTest, Initialize) {
  EXPECT_DIF_BADARG(dif_keymgr_dpe_initialize(&keymgr_dpe_, kBadSlot));
}

TEST_F(SlotRangeTest, AdvanceSrc) {
  dif_keymgr_dpe_advance_params_t params = {.slot_src_sel = kBadSlot};
  EXPECT_DIF_BADARG(dif_keymgr_dpe_advance_state(&keymgr_dpe_, &params));
}

TEST_F(SlotRangeTest, AdvanceDst) {
  dif_keymgr_dpe_advance_params_t params = {.slot_dst_sel = kBadSlot};
  EXPECT_DIF_BADARG(dif_keymgr_dpe_advance_state(&keymgr_dpe_, &params));
}

TEST_F(SlotRangeTest, Generate) {
  dif_keymgr_dpe_generate_params_t params = {.slot_src_sel = kBadSlot};
  EXPECT_DIF_BADARG(dif_keymgr_dpe_generate(&keymgr_dpe_, &params));
}

TEST_F(SlotRangeTest, Erase) {
  dif_keymgr_dpe_erase_params_t params = {.slot_dst_sel = kBadSlot};
  EXPECT_DIF_BADARG(dif_keymgr_dpe_erase_slot(&keymgr_dpe_, &params));
}

TEST_F(SlotRangeTest, EraseNullParams) {
  EXPECT_DIF_BADARG(dif_keymgr_dpe_erase_slot(&keymgr_dpe_, nullptr));
}

TEST_F(SlotRangeTest, EraseLastInRange) {
  constexpr uint32_t kLastSlot = KEYMGR_DPE_PARAM_NUM_MAX_HW_SLOT - 1;
  EXPECT_READ32(KEYMGR_DPE_OP_STATUS_REG_OFFSET,
                KEYMGR_DPE_OP_STATUS_STATUS_VALUE_IDLE);
  EXPECT_READ32(KEYMGR_DPE_CFG_REGWEN_REG_OFFSET,
                {{KEYMGR_DPE_CFG_REGWEN_EN_BIT, true}});
  EXPECT_WRITE32_SHADOWED(
      KEYMGR_DPE_CONTROL_SHADOWED_REG_OFFSET,
      {{KEYMGR_DPE_CONTROL_SHADOWED_SLOT_DST_SEL_OFFSET, kLastSlot},
       {KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_OFFSET,
        KEYMGR_DPE_CONTROL_SHADOWED_OPERATION_VALUE_ERASE_SLOT}});
  EXPECT_WRITE32(KEYMGR_DPE_START_REG_OFFSET,
                 {{KEYMGR_DPE_START_EN_BIT, true}});

  dif_keymgr_dpe_erase_params_t params = {.slot_dst_sel = kLastSlot};
  EXPECT_DIF_OK(dif_keymgr_dpe_erase_slot(&keymgr_dpe_, &params));
}

// TODO(#30609): Write these unittests

}  // namespace
}  // namespace dif_keymgr_dpe_unittest
