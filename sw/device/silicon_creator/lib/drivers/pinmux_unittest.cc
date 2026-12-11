// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/drivers/pinmux.h"

#include "gtest/gtest.h"
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/base/mock_abs_mmio.h"
#include "sw/device/silicon_creator/lib/base/chip.h"
#include "sw/device/silicon_creator/lib/base/mock_csr.h"
#include "sw/device/silicon_creator/lib/drivers/mock_otp.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

#include "hw/top/gpio_regs.h"
#include "hw/top/otp_ctrl_regs.h"
#include "hw/top/pinmux_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

namespace pinmux_unittest {
namespace {
using ::testing::Return;

class PinmuxTest : public rom_test::RomTest {
 protected:
  uint32_t base_ = TOP_EARLGREY_PINMUX_BASE_ADDR;
  rom_test::MockAbsMmio mmio_;
  rom_test::MockOtp otp_;
  mock_csr::MockCsr csr_;
};

class InitTest : public PinmuxTest {
 protected:
  /**
   * Set to track which peripheral inputs have already been configured.
   */
  std::set<top_earlgrey_pinmux_peripheral_in_t> configured_in_;

  /**
   * Register the configuration of the input peripheral in the tracking
   * set and return its computed address.
   *
   * Triggers a test failure if the input has already been registered.
   */
  uint32_t RegInSel(top_earlgrey_pinmux_peripheral_in_t index) {
    EXPECT_TRUE(index >= 0 && index < kTopEarlgreyPinmuxPeripheralInLast);
    EXPECT_TRUE(configured_in_.insert(index).second);
    return base_ + PINMUX_MIO_PERIPH_INSEL_0_REG_OFFSET +
           static_cast<uint32_t>(index) * sizeof(uint32_t);
  }

  uint32_t RegPadAttr(top_earlgrey_muxed_pads_t pad) {
    return base_ + PINMUX_MIO_PAD_ATTR_0_REG_OFFSET +
           static_cast<uint32_t>(pad) * sizeof(uint32_t);
  }

  /**
   * Set to track which MIO outputs have already been configured.
   */
  std::set<top_earlgrey_pinmux_mio_out_t> configured_out_;

  /**
   * Register the configuration of the MIO output in the tracking
   * set and return its computed address.
   *
   * Triggers a test failure if the input has already been registered.
   */
  uint32_t RegOutSel(top_earlgrey_pinmux_mio_out_t index) {
    EXPECT_TRUE(index >= 0 && index < kTopEarlgreyPinmuxMioOutLast);
    EXPECT_TRUE(configured_out_.insert(index).second);
    return base_ + PINMUX_MIO_OUTSEL_0_REG_OFFSET +
           static_cast<uint32_t>(index) * sizeof(uint32_t);
  };
};

TEST_F(InitTest, PadAttrPropagationDelay) {
  const uint64_t kCpuClockPeriodNs = 1'000'000'000 / kClockFreqCpuHz;
  const uint64_t kCpuCyclesIn5Micros = 5000 / kCpuClockPeriodNs;
  EXPECT_EQ(PINMUX_PAD_ATTR_PROP_CYCLES, kCpuCyclesIn5Micros);
}

TEST_F(InitTest, InitBootstrapEnabled) {
  // The inputs that will be configured.
  EXPECT_CALL(otp_,
              read32(OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_BOOTSTRAP_DIS_OFFSET))
      .WillOnce(Return(kHardenedBoolFalse));
  EXPECT_ABS_WRITE32(RegPadAttr(kTopEarlgreyMuxedPadsIoc0),
                     {{PINMUX_MIO_PAD_ATTR_0_PULL_EN_0_BIT, 1}});
  EXPECT_ABS_WRITE32(RegPadAttr(kTopEarlgreyMuxedPadsIoc1),
                     {{PINMUX_MIO_PAD_ATTR_0_PULL_EN_0_BIT, 1}});
  EXPECT_ABS_WRITE32(RegPadAttr(kTopEarlgreyMuxedPadsIoc2),
                     {{PINMUX_MIO_PAD_ATTR_0_PULL_EN_0_BIT, 1}});
  EXPECT_CSR_WRITE(CSR_REG_MCYCLE, 0);
  for (size_t i = 0; i < 6; ++i) {
    EXPECT_CSR_READ(CSR_REG_MCYCLE, i * 100);
  }
  EXPECT_ABS_WRITE32(RegInSel(kTopEarlgreyPinmuxPeripheralInGpio1Gpio2),
                     kTopEarlgreyPinmuxInselIoc0)
  EXPECT_ABS_WRITE32(RegInSel(kTopEarlgreyPinmuxPeripheralInGpio1Gpio3),
                     kTopEarlgreyPinmuxInselIoc1)
  EXPECT_ABS_WRITE32(RegInSel(kTopEarlgreyPinmuxPeripheralInGpio1Gpio4),
                     kTopEarlgreyPinmuxInselIoc2)

  pinmux_init_bootstrap();
}

TEST_F(InitTest, InitBootstrapDisabled) {
  EXPECT_CALL(otp_,
              read32(OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_BOOTSTRAP_DIS_OFFSET))
      .WillOnce(Return(kHardenedBoolTrue));

  pinmux_init_bootstrap();
}

TEST_F(InitTest, InitUart0) {
  // UART configuration: RX line pulled up, RX is IOC3, TX is IOC4.
  EXPECT_ABS_WRITE32(RegPadAttr(kTopEarlgreyMuxedPadsIoc3),
                     {{PINMUX_MIO_PAD_ATTR_0_PULL_EN_0_BIT, 1},
                      {PINMUX_MIO_PAD_ATTR_0_PULL_SELECT_0_BIT, 1}});
  EXPECT_ABS_WRITE32(RegInSel(kTopEarlgreyPinmuxPeripheralInUart0Rx),
                     kTopEarlgreyPinmuxInselIoc3);
  EXPECT_ABS_WRITE32(RegOutSel(kTopEarlgreyPinmuxMioOutIoc4),
                     kTopEarlgreyPinmuxOutselUart0Tx);

  pinmux_init_uart0();
}

TEST_F(InitTest, Uart0TxOnly) {
  // The outputs that will be configured.
  EXPECT_ABS_WRITE32(RegOutSel(kTopEarlgreyPinmuxMioOutIoc4),
                     kTopEarlgreyPinmuxOutselUart0Tx);

  pinmux_init_uart0_tx();
}

TEST_F(InitTest, DisableStrapPullsWithBootstrap) {
  EXPECT_CALL(otp_,
              read32(OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_BOOTSTRAP_DIS_OFFSET))
      .WillOnce(Return(kHardenedBoolFalse));
  EXPECT_ABS_WRITE32(RegPadAttr(kTopEarlgreyMuxedPadsIoc0), 0);
  EXPECT_ABS_WRITE32(RegPadAttr(kTopEarlgreyMuxedPadsIoc1), 0);
  EXPECT_ABS_WRITE32(RegPadAttr(kTopEarlgreyMuxedPadsIoc2), 0);

  pinmux_disable_strap_pulls();
}

TEST_F(InitTest, DisableStrapPullsWithoutBootstrap) {
  EXPECT_CALL(otp_,
              read32(OTP_CTRL_PARAM_OWNER_SW_CFG_ROM_BOOTSTRAP_DIS_OFFSET))
      .WillOnce(Return(kHardenedBoolTrue));

  pinmux_disable_strap_pulls();
}

TEST_F(InitTest, ReadStrapsRestoresHighZ) {
  auto expect_read_strap_pin = [&](top_earlgrey_pinmux_peripheral_in_t periph,
                                   top_earlgrey_pinmux_insel_t insel,
                                   top_earlgrey_muxed_pads_t pad,
                                   uint32_t gpio_bit, bool initial_high,
                                   bool pulled_high) {
    // First read with pull disabled and pad routed to GPIO.
    EXPECT_ABS_WRITE32(RegPadAttr(pad), 0);
    EXPECT_ABS_WRITE32(RegInSel(periph), insel);
    EXPECT_CSR_WRITE(CSR_REG_MCYCLE, 0);
    EXPECT_CSR_READ(CSR_REG_MCYCLE, PINMUX_PAD_ATTR_PROP_CYCLES);
    EXPECT_ABS_READ32(TOP_EARLGREY_GPIO1_BASE_ADDR + GPIO_DATA_IN_REG_OFFSET,
                      initial_high ? (1u << gpio_bit) : 0u);

    // Second read with opposite pull enabled.
    EXPECT_ABS_WRITE32(
        RegPadAttr(pad),
        {{PINMUX_MIO_PAD_ATTR_0_PULL_EN_0_BIT, 1},
         {PINMUX_MIO_PAD_ATTR_0_PULL_SELECT_0_BIT, initial_high ? 0u : 1u}});
    EXPECT_CSR_WRITE(CSR_REG_MCYCLE, 0);
    EXPECT_CSR_READ(CSR_REG_MCYCLE, PINMUX_PAD_ATTR_PROP_CYCLES);
    EXPECT_ABS_READ32(TOP_EARLGREY_GPIO1_BASE_ADDR + GPIO_DATA_IN_REG_OFFSET,
                      pulled_high ? (1u << gpio_bit) : 0u);

    // Restore pad to high-Z.
    EXPECT_ABS_WRITE32(RegPadAttr(pad), 0);
  };

  // SW_STRAP_0: strong pull-down (0b00)
  expect_read_strap_pin(kTopEarlgreyPinmuxPeripheralInGpio1Gpio2,
                        kTopEarlgreyPinmuxInselIoc0, kTopEarlgreyMuxedPadsIoc0,
                        SW_STRAP_0_GPIO, false, false);
  // SW_STRAP_1: weak pull-up (0b10)
  expect_read_strap_pin(kTopEarlgreyPinmuxPeripheralInGpio1Gpio3,
                        kTopEarlgreyPinmuxInselIoc1, kTopEarlgreyMuxedPadsIoc1,
                        SW_STRAP_1_GPIO, true, false);
  // SW_STRAP_2: strong pull-up (0b11)
  expect_read_strap_pin(kTopEarlgreyPinmuxPeripheralInGpio1Gpio4,
                        kTopEarlgreyPinmuxInselIoc2, kTopEarlgreyMuxedPadsIoc2,
                        SW_STRAP_2_GPIO, true, true);
  EXPECT_EQ(pinmux_read_straps(), 0b111000u);

  // Also cover weak pull-down (0b01: initial_high=false, pulled_high=true).
  configured_in_.clear();
  expect_read_strap_pin(kTopEarlgreyPinmuxPeripheralInGpio1Gpio2,
                        kTopEarlgreyPinmuxInselIoc0, kTopEarlgreyMuxedPadsIoc0,
                        SW_STRAP_0_GPIO, false, true);
  expect_read_strap_pin(kTopEarlgreyPinmuxPeripheralInGpio1Gpio3,
                        kTopEarlgreyPinmuxInselIoc1, kTopEarlgreyMuxedPadsIoc1,
                        SW_STRAP_1_GPIO, false, true);
  expect_read_strap_pin(kTopEarlgreyPinmuxPeripheralInGpio1Gpio4,
                        kTopEarlgreyPinmuxInselIoc2, kTopEarlgreyMuxedPadsIoc2,
                        SW_STRAP_2_GPIO, false, true);
  EXPECT_EQ(pinmux_read_straps(), 0b010101u);
}

}  // namespace
}  // namespace pinmux_unittest
