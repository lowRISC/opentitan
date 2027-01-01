// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <vector>

#include "gtest/gtest.h"
#include "sw/device/lib/base/mock_abs_mmio.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/silicon_creator/lib/base/mock_sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/mock_otp.h"
#include "sw/device/silicon_creator/lib/drivers/rram_ctrl.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/rram_ctrl_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

namespace rram_ctrl_emul_info_unittest {
namespace {

struct Placement {
  const rram_ctrl_info_page_t *page;
  uint32_t subregion;
  uint32_t top;
};

// The expected layout, written down independently of the table in rram_ctrl.h.
const std::vector<Placement> &Placements() {
  static const auto *const kPlacements = new std::vector<Placement>{
      {&kRramCtrlInfoPageBootData0, 0, 3},
      {&kRramCtrlInfoPageBootData1, 1, 7},
      {&kRramCtrlInfoPageCreatorReserved0, 2, 11},
      {&kRramCtrlInfoPageOwnerSlot0, 3, 15},
      {&kRramCtrlInfoPageOwnerSlot1, 4, 19},
      {&kRramCtrlInfoPageFactoryCerts, 5, 23},
      {&kRramCtrlInfoPageDiceCerts, 6, 27},
      {&kRramCtrlInfoPageReservedA, 7, 63},
      {&kRramCtrlInfoPageOwnerReserved0, 12, 3},
      {&kRramCtrlInfoPageOwnerReserved1, 13, 7},
      {&kRramCtrlInfoPageOwnerReserved2, 14, 11},
      {&kRramCtrlInfoPageOwnerReserved3, 15, 15},
      {&kRramCtrlInfoPageOwnerReserved4, 16, 19},
      {&kRramCtrlInfoPageOwnerReserved5, 17, 23},
      {&kRramCtrlInfoPageOwnerReserved6, 18, 27},
      {&kRramCtrlInfoPageOwnerReserved7, 19, 31},
      {&kRramCtrlInfoPageReservedB, 20, 57},
  };
  return *kPlacements;
}

class EmulInfoTest : public rom_test::RomTest {
 protected:
  void ExpectPlace(const Placement &p) {
    EXPECT_SEC_WRITE32(
        base_ + RRAM_CTRL_EMUL_INFO_SUBREGION_0_REG_OFFSET + 4 * p.subregion,
        p.top);
    EXPECT_SEC_WRITE32(base_ +
                           RRAM_CTRL_EMUL_INFO_SUBREGION_REGWEN_0_REG_OFFSET +
                           4 * p.subregion,
                       0);
  }

  uint32_t CfgAddr(uint32_t subregion) {
    return base_ + RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_0_REG_OFFSET +
           4 * subregion;
  }

  uint32_t CfgRegwenAddr(uint32_t subregion) {
    return base_ + RRAM_CTRL_EMUL_INFO_SUBREGION_CFG_REGWEN_0_REG_OFFSET +
           4 * subregion;
  }

  uint32_t base_ = TOP_EARLGREY_RRAM_CTRL_CORE_BASE_ADDR;
  rom_test::MockAbsMmio mmio_;
  rom_test::MockSecMmio sec_mmio_;
  rom_test::MockOtp otp_;
};

TEST_F(EmulInfoTest, WindowsInit) {
  // Pages 1984 to 2047, enabled.
  EXPECT_SEC_WRITE32(base_ + RRAM_CTRL_EMUL_INFO_REGION_0_REG_OFFSET,
                     1984 | (63 << 12) | (kMultiBitBool4True << 24));
  EXPECT_SEC_WRITE32(base_ + RRAM_CTRL_EMUL_INFO_REGWEN_0_REG_OFFSET, 0);
  // Pages 4032 to 4089, enabled.
  EXPECT_SEC_WRITE32(base_ + RRAM_CTRL_EMUL_INFO_REGION_1_REG_OFFSET,
                     4032 | (57 << 12) | (kMultiBitBool4True << 24));
  EXPECT_SEC_WRITE32(base_ + RRAM_CTRL_EMUL_INFO_REGWEN_1_REG_OFFSET, 0);
  rram_ctrl_emul_info_windows_init();
}

TEST_F(EmulInfoTest, PagePlace) {
  for (const Placement &p : Placements()) {
    ExpectPlace(p);
    rram_ctrl_emul_info_page_place(p.page);
  }
}

// The reserved pages must stay unplaced, so that the mutable ROM_EXT can still
// split them.
TEST_F(EmulInfoTest, LayoutInit) {
  for (const Placement &p : Placements()) {
    if (p.subregion == 7 || p.subregion == 20) {
      continue;
    }
    ExpectPlace(p);
  }
  rram_ctrl_emul_info_layout_init();
  EXPECT_EQ(kRramCtrlSecMmioEmulInfoLayoutInit, 2 * (Placements().size() - 2));
}

TEST_F(EmulInfoTest, ReservedLock) {
  ExpectPlace({&kRramCtrlInfoPageReservedA, 7, 63});
  ExpectPlace({&kRramCtrlInfoPageReservedB, 20, 57});
  EXPECT_SEC_WRITE32(CfgRegwenAddr(7), 0);
  EXPECT_SEC_WRITE32(CfgRegwenAddr(20), 0);
  rram_ctrl_emul_info_reserved_lock();
  EXPECT_EQ(kRramCtrlSecMmioEmulInfoReservedLock, 6);
}

// The lowest four bits of the configuration of an emulated page are reserved
// and must never be written.
TEST_F(EmulInfoTest, PermsSet) {
  for (const Placement &p : Placements()) {
    EXPECT_SEC_READ32(CfgAddr(p.subregion), 0x66990);
    EXPECT_SEC_WRITE32(CfgAddr(p.subregion), 0x66960);
    rram_ctrl_info_perms_set(
        p.page, {.read = kMultiBitBool4True, .write = kMultiBitBool4False});
  }
}

TEST_F(EmulInfoTest, CfgSet) {
  for (const Placement &p : Placements()) {
    EXPECT_SEC_READ32(CfgAddr(p.subregion), 0x99660);
    EXPECT_SEC_WRITE32(CfgAddr(p.subregion), 0x69660);
    rram_ctrl_info_cfg_set(
        p.page, {.scrambling = kMultiBitBool4False, .ecc = kMultiBitBool4True});
  }
}

TEST_F(EmulInfoTest, CfgLockAndLockdown) {
  for (const Placement &p : Placements()) {
    EXPECT_SEC_WRITE32(CfgRegwenAddr(p.subregion), 0);
    rram_ctrl_info_cfg_lock(p.page);

    EXPECT_SEC_WRITE32(CfgAddr(p.subregion), 0);
    EXPECT_SEC_WRITE32(CfgRegwenAddr(p.subregion), 0);
    rram_ctrl_info_page_lockdown(p.page);
  }
}

TEST_F(EmulInfoTest, RealPageIsEnabled) {
  const uint32_t addr = base_ + RRAM_CTRL_INFO_PAGE_CFG_0_REG_OFFSET;
  EXPECT_SEC_READ32(addr, 0x99999);
  EXPECT_SEC_WRITE32(addr, 0x99966);
  rram_ctrl_info_perms_set(
      &kRramCtrlInfoPageFactoryId,
      {.read = kMultiBitBool4True, .write = kMultiBitBool4False});
}

// RRAM has no erase permission, so an erase needs the write permission.
TEST_F(EmulInfoTest, EraseNeedsWrite) {
  const uint32_t addr = base_ + RRAM_CTRL_INFO_PAGE_CFG_0_REG_OFFSET;
  EXPECT_SEC_READ32(addr, 0x66996);
  EXPECT_SEC_WRITE32(addr, 0x66696);
  nvm_ctrl_info_perms_set(kNvmInfoPageFactoryId, kNvmPagePermsErase);

  EXPECT_SEC_READ32(addr, 0x66696);
  EXPECT_SEC_WRITE32(addr, 0x66996);
  nvm_ctrl_info_perms_set(kNvmInfoPageFactoryId, kNvmPagePermsNone);
}

// Pages without owner access must all be locked, including the emulated ones.
TEST_F(EmulInfoTest, CreatorInfoPagesLockdown) {
  auto real = [this](uint32_t page) {
    EXPECT_SEC_WRITE32(base_ + RRAM_CTRL_INFO_PAGE_CFG_0_REG_OFFSET + 4 * page,
                       0);
    EXPECT_SEC_WRITE32(base_ + RRAM_CTRL_INFO_REGWEN_0_REG_OFFSET + 4 * page,
                       0);
  };
  auto emulated = [this](uint32_t subregion) {
    EXPECT_SEC_WRITE32(CfgAddr(subregion), 0);
    EXPECT_SEC_WRITE32(CfgRegwenAddr(subregion), 0);
  };
  real(0);
  real(5);
  real(6);
  real(7);
  emulated(0);
  emulated(1);
  emulated(2);
  nvm_ctrl_creator_info_pages_lockdown();
  EXPECT_EQ(kNvmCtrlSecMmioCreatorInfoPagesLockdown, 14);
}

}  // namespace
}  // namespace rram_ctrl_emul_info_unittest
