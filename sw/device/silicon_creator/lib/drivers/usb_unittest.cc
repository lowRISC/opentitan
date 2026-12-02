// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/drivers/usb.h"

#include "gtest/gtest.h"
#include "sw/device/lib/base/mock_abs_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/stdusb.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/usbdev_regs.h"  // Generated.
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

namespace usb_unittest {
namespace {

class UsbTest : public rom_test::RomTest {
 protected:
  // The stall register may be read before the endpoint number is checked.
  void AllowRead(uint32_t addr) {
    EXPECT_CALL(::rom_test::MockAbsMmio::Instance(), Read32(addr))
        .Times(testing::AtMost(1))
        .WillRepeatedly(testing::Return(UINT32_MAX));
  }

  uint32_t base_ = TOP_EARLGREY_USBDEV_BASE_ADDR;
  rom_test::MockAbsMmio mmio_;
};

TEST_F(UsbTest, EpStalledIn) {
  for (uint8_t ep = 0; ep < USBDEV_PARAM_N_ENDPOINTS; ++ep) {
    for (const bool expected : {false, true}) {
      // Set every other bit to the opposite value.
      uint32_t reg = expected ? 1u << ep : ~(1u << ep);
      EXPECT_ABS_READ32(base_ + USBDEV_IN_STALL_REG_OFFSET, reg);
      bool stalled = !expected;
      EXPECT_EQ(usb_ep_stalled(kUsbDirIn | ep, &stalled), kErrorOk);
      EXPECT_EQ(stalled, expected);
    }
  }
}

TEST_F(UsbTest, EpStalledOut) {
  for (uint8_t ep = 0; ep < USBDEV_PARAM_N_ENDPOINTS; ++ep) {
    for (const bool expected : {false, true}) {
      // Set every other bit to the opposite value.
      uint32_t reg = expected ? 1u << ep : ~(1u << ep);
      EXPECT_ABS_READ32(base_ + USBDEV_OUT_STALL_REG_OFFSET, reg);
      bool stalled = !expected;
      EXPECT_EQ(usb_ep_stalled(ep, &stalled), kErrorOk);
      EXPECT_EQ(stalled, expected);
    }
  }
}

TEST_F(UsbTest, EpStalledBadEndpoint) {
  const uint8_t kBadEps[] = {USBDEV_PARAM_N_ENDPOINTS, kEpNumMask};
  for (const uint8_t ep : kBadEps) {
    for (const bool initial : {false, true}) {
      bool stalled = initial;
      AllowRead(base_ + USBDEV_IN_STALL_REG_OFFSET);
      EXPECT_EQ(usb_ep_stalled(kUsbDirIn | ep, &stalled),
                kErrorUsbBadEndpointNumber);
      EXPECT_EQ(stalled, initial);
      AllowRead(base_ + USBDEV_OUT_STALL_REG_OFFSET);
      EXPECT_EQ(usb_ep_stalled(ep, &stalled), kErrorUsbBadEndpointNumber);
      EXPECT_EQ(stalled, initial);
    }
  }
}

// An error makes the caller stall endpoint 0, so nothing may be sent.
TEST_F(UsbTest, GetStatusBadEndpoint) {
  usb_control_ctx_t ctx{};
  usb_setup_data_t setup = {
      .request_type = kUsbReqTypeDirDevToHost | kUsbReqTypeEndpoint,
      .request = kUsbSetupReqGetStatus,
      .index = kUsbDirIn | USBDEV_PARAM_N_ENDPOINTS,
      .length = 2,
  };
  AllowRead(base_ + USBDEV_IN_STALL_REG_OFFSET);
  EXPECT_EQ(usb_control_setupdata(&ctx, &setup), kErrorUsbBadEndpointNumber);
}

TEST_F(UsbTest, GetStatusOtherRecipient) {
  usb_control_ctx_t ctx{};
  usb_setup_data_t setup = {
      .request_type = kUsbReqTypeDirDevToHost | kUsbReqTypeOther,
      .request = kUsbSetupReqGetStatus,
      .length = 2,
  };
  EXPECT_EQ(usb_control_setupdata(&ctx, &setup), kErrorUsbBadSetup);
}

}  // namespace
}  // namespace usb_unittest
