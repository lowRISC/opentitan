// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdint.h>
#include <string.h>

#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/crc32.h"
#include "sw/device/lib/crypto/drivers/entropy.h"
#include "sw/device/lib/dif/dif_lc_ctrl.h"
#include "sw/device/lib/dif/dif_otp_ctrl.h"
#include "sw/device/lib/dif/dif_pinmux.h"
#include "sw/device/lib/runtime/print.h"
#include "sw/device/lib/testing/json/provisioning_data.h"
#include "sw/device/lib/testing/lc_ctrl_testutils.h"
#include "sw/device/lib/testing/nvm_testutils.h"
#include "sw/device/lib/testing/otp_ctrl_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_console.h"
#include "sw/device/lib/testing/test_framework/ottf_test_config.h"
#include "sw/device/lib/testing/test_framework/ujson_ottf.h"
#include "sw/device/silicon_creator/manuf/base/cp_device_id.h"
#include "sw/device/silicon_creator/manuf/lib/individualize.h"
#include "sw/device/silicon_creator/manuf/lib/nvm_info_field.h"
#include "sw/device/silicon_creator/manuf/lib/otp_fields.h"

#include "hw/top/otp_ctrl_regs.h"  // Generated.
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

// ATE Indicator GPIOs. Pin number of GPIO1.
static const dif_gpio_pin_t kGpioPinTestStart = 22;          // gpio1, IOR7
static const dif_gpio_pin_t kGpioPinTestDone = 28;           // gpio1, IOR13
static const dif_gpio_pin_t kGpioPinTestError = 27;          // gpio1, IOR12
static const dif_gpio_pin_t kGpioPinSpiConsoleTxReady = 25;  // gpio1, IOR10
static const dif_gpio_pin_t kGpioPinSpiConsoleRxReady = 26;  // gpio1, IOR11

OTTF_DEFINE_TEST_CONFIG(
        .console.type = kOttfConsoleSpiDevice,
        .console.base_addr = TOP_EARLGREY_SPI_DEVICE_BASE_ADDR,
        .console.test_may_clobber = false, .silence_console_prints = true,
        .console_tx_indicator.enable = true,
        .console_tx_indicator.spi_console_tx_ready_mio = kDtPadIor10,
        // The GPIO id is global, so skip the 32 gpio0 pins to reach gpio1.
        .console_tx_indicator.spi_console_tx_ready_gpio =
            kDifGpioNumPins + kGpioPinSpiConsoleTxReady);

static dif_gpio_t gpio;
static dif_lc_ctrl_t lc_ctrl;
static dif_otp_ctrl_t otp_ctrl;
static dif_pinmux_t pinmux;

static uint32_t ast_cfg_data[kNvmInfoAstCalibrationDataSizeIn32BitWords];

/**
 * Initializes all DIF handles used in this SRAM program.
 */
static status_t peripheral_handles_init(void) {
  TRY(dif_gpio_init(mmio_region_from_addr(TOP_EARLGREY_GPIO1_BASE_ADDR),
                    &gpio));
  TRY(dif_lc_ctrl_init(
      mmio_region_from_addr(TOP_EARLGREY_LC_CTRL_REGS_BASE_ADDR), &lc_ctrl));
  TRY(dif_otp_ctrl_init(
      mmio_region_from_addr(TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR), &otp_ctrl));
  TRY(dif_pinmux_init(mmio_region_from_addr(TOP_EARLGREY_PINMUX_BASE_ADDR),
                      &pinmux));
  return OK_STATUS();
}

/**
 * Configure the ATE GPIO indicator pins.
 */
static status_t configure_ate_gpio_indicators(void) {
  // IOR11 / gpio1 pin 26 is for SPI console RX ready signal.
  TRY(dif_pinmux_output_select(
      &pinmux, kTopEarlgreyPinmuxMioOutIor11,
      kTopEarlgreyPinmuxOutselGpio1Gpio0 + kGpioPinSpiConsoleRxReady));
  // IOR10 / gpio1 pin 25 is for SPI console TX ready signal.
  TRY(dif_pinmux_output_select(
      &pinmux, kTopEarlgreyPinmuxMioOutIor10,
      kTopEarlgreyPinmuxOutselGpio1Gpio0 + kGpioPinSpiConsoleTxReady));
  // IOR12 / gpio1 pin 27 is for error reporting.
  TRY(dif_pinmux_output_select(
      &pinmux, kTopEarlgreyPinmuxMioOutIor12,
      kTopEarlgreyPinmuxOutselGpio1Gpio0 + kGpioPinTestError));
  // IOR13 / gpio1 pin 28 is for test done reporting.
  TRY(dif_pinmux_output_select(
      &pinmux, kTopEarlgreyPinmuxMioOutIor13,
      kTopEarlgreyPinmuxOutselGpio1Gpio0 + kGpioPinTestDone));
  // IOR7 / gpio1 pin 22 is for test start reporting.
  TRY(dif_pinmux_output_select(
      &pinmux, kTopEarlgreyPinmuxMioOutIor7,
      kTopEarlgreyPinmuxOutselGpio1Gpio0 + kGpioPinTestStart));
  TRY(dif_gpio_output_set_enabled_all(
      &gpio, (1u << kGpioPinTestStart) | (1u << kGpioPinTestDone) |
                 (1u << kGpioPinTestError) | (1u << kGpioPinSpiConsoleTxReady) |
                 (1u << kGpioPinSpiConsoleRxReady)));
  TRY(dif_gpio_write_all(&gpio, /*write_val=*/0));  // Initialize all to 0.
  return OK_STATUS();
}

static void manually_init_ast(uint32_t *data) {
  for (size_t i = 0; i < kNvmInfoAstCalibrationDataSizeIn32BitWords; ++i) {
    abs_mmio_write32(TOP_EARLGREY_AST_BASE_ADDR + i * sizeof(uint32_t),
                     data[i]);
  }
}

static status_t flash_info_page_0_read_and_validate(
    manuf_cp_provisioning_data_out_t *console_out) {
  TRY(nvm_testutils_info_page_setup(kNvmInfoFieldLotName.page, kPageReadOnly,
                                    kPageRawCfg));
  // Read (wafer) lot name.
  uint32_t lot_name = 0;
  static_assert(kNvmInfoFieldLotNameSizeIn32BitWords == 1,
                "Lot name should fit in <32bits.");
  TRY(manuf_nvm_info_field_read(kNvmInfoFieldLotName, &lot_name,
                                kNvmInfoFieldLotNameSizeIn32BitWords));

  // Read wafer number.
  uint32_t wafer_number = 0;
  static_assert(kNvmInfoFieldWaferNumberSizeIn32BitWords == 1,
                "Wafer number should fit in <32bits.");
  TRY(manuf_nvm_info_field_read(kNvmInfoFieldWaferNumber, &wafer_number,
                                kNvmInfoFieldWaferNumberSizeIn32BitWords));

  // Read wafer X coord.
  uint32_t wafer_x_coord = 0;
  static_assert(kNvmInfoFieldWaferXCoordSizeIn32BitWords == 1,
                "Wafer X coordinate value should fit in <32bits.");
  TRY(manuf_nvm_info_field_read(kNvmInfoFieldWaferXCoord, &wafer_x_coord,
                                kNvmInfoFieldWaferXCoordSizeIn32BitWords));

  // Read wafer Y coord.
  uint32_t wafer_y_coord = 0;
  static_assert(kNvmInfoFieldWaferYCoordSizeIn32BitWords == 1,
                "Wafer Y coordinate value should fit in <32bits.");
  TRY(manuf_nvm_info_field_read(kNvmInfoFieldWaferYCoord, &wafer_y_coord,
                                kNvmInfoFieldWaferYCoordSizeIn32BitWords));

  // Read AST calibration values into RAM.
  TRY(manuf_nvm_info_field_read(kNvmInfoFieldAstCalibrationData, ast_cfg_data,
                                kNvmInfoAstCalibrationDataSizeIn32BitWords));

  // Read the CRC32 that wafer-test equipment should have written alongside
  // the wafer info fields above. If it doesn't match, those fields (and the
  // AST calibration data) are unprovisioned and set to 0.
  uint32_t wafer_info_crc = 0;
  static_assert(kNvmInfoFieldWaferInfoCrcSizeIn32BitWords == 1,
                "Wafer info CRC should fit in <32bits.");
  TRY(manuf_nvm_info_field_read(kNvmInfoFieldWaferInfoCrc, &wafer_info_crc,
                                kNvmInfoFieldWaferInfoCrcSizeIn32BitWords));
  const uint32_t wafer_info_words[] = {lot_name, wafer_number, wafer_x_coord,
                                       wafer_y_coord};
  if (crc32(wafer_info_words, sizeof(wafer_info_words)) != wafer_info_crc) {
    lot_name = 0;
    wafer_number = 0;
    wafer_x_coord = 0;
    wafer_y_coord = 0;
    memset(ast_cfg_data, 0, sizeof(ast_cfg_data));
  }

  // Encode CP device ID.
  // HW origin portion of CP device.
  // "0x00034001" encodes:
  //   - a SiliconCreator ID of "0x4001" for "Nuvoton", and
  //   - a Product ID of "0x0003" for Earlgrey A2 silicon.
  console_out->cp_device_id[0] = kCpDeviceId[0];
  TRY_CHECK(kCpDeviceId[0] == 0x00034001u,
            "Expected to find Earlgrey A2 hardware origin in CP device ID.");
  // Device Identification Number portion of CP device ID.
  uint32_t year = (lot_name >> 24) & 0xf;
  uint32_t week = (lot_name >> 16) & 0xff;
  uint32_t lot_number = lot_name & 0xfff;
  console_out->cp_device_id[1] =
      (wafer_number << 24) | (lot_number << 12) | (week << 4) | year;
  console_out->cp_device_id[2] = (wafer_y_coord << 12) | wafer_x_coord;
  // Reserved word; set to 0.
  console_out->cp_device_id[3] = 0;

  // Write CP device ID.
  TRY(nvm_testutils_info_page_setup(kNvmInfoFieldCpDeviceId.page,
                                    kPageReadWrite, kPageRawCfg));
  TRY(manuf_nvm_info_field_write(kNvmInfoFieldCpDeviceId,
                                 console_out->cp_device_id,
                                 kNvmInfoFieldCpDeviceIdSizeIn32BitWords,
                                 /*erase_page_before_write=*/false,
                                 /*readback=*/false));
  return OK_STATUS();
}

static status_t wafer_auth_secret_flash_info_page_write(
    manuf_cp_provisioning_data_t *console_in) {
  TRY(nvm_testutils_info_page_setup(kNvmInfoFieldWaferAuthSecret.page,
                                    kPageReadWrite, kPageRawCfg));
  TRY(manuf_nvm_info_field_write(kNvmInfoFieldWaferAuthSecret,
                                 console_in->wafer_auth_secret,
                                 kNvmInfoFieldWaferAuthSecretSizeIn32BitWords,
                                 /*erase_page_before_write=*/true,
                                 /*readback=*/false));
  return OK_STATUS();
}

/**
 * Provision flash info pages 0 and 3, and OTP Secret0 partition.
 */
static status_t provision(ujson_t *uj,
                          manuf_cp_provisioning_data_out_t *console_out) {
  // Wait for input console data.
  base_printf("Waiting for CP provisioning data ...\n");
  manuf_cp_provisioning_data_t console_in;
  TRY(dif_gpio_write(&gpio, kGpioPinSpiConsoleRxReady, true));
  TRY(ujson_deserialize_manuf_cp_provisioning_data_t(uj, &console_in));
  TRY(dif_gpio_write(&gpio, kGpioPinSpiConsoleRxReady, false));

  // Provision flash info page 3 (wafer authentication secret).
  TRY(wafer_auth_secret_flash_info_page_write(&console_in));

  // Burn test tokens into OTP.
  TRY(manuf_individualize_device_secret0(&lc_ctrl, &otp_ctrl, &console_in));

  // Send data back to host.
  base_printf("Exporting CP device ID ...\n");
  RESP_OK(ujson_serialize_manuf_cp_provisioning_data_out_t, uj, console_out);

  return OK_STATUS();
}

bool test_main(void) {
  // Initialize DIF handles, pinmux, GPIO indicator pins, and console.
  CHECK_STATUS_OK(peripheral_handles_init());
  CHECK_STATUS_OK(entropy_complex_init(kHardenedBoolFalse));
  CHECK_STATUS_OK(configure_ate_gpio_indicators());
  CHECK_DIF_OK(dif_gpio_write(&gpio, kGpioPinTestStart, true));
  ottf_console_init();
  CHECK_STATUS_OK(entropy_complex_init(kHardenedBoolFalse));
  ujson_t uj = ujson_ottf_console();

  // Wait for flash controller to finish initialization before any flash access.
  CHECK_STATUS_OK(nvm_testutils_wait_for_init());

  // Extract factory data from flash info page 0.
  manuf_cp_provisioning_data_out_t console_out;
  CHECK_STATUS_OK(flash_info_page_0_read_and_validate(&console_out));

  // Initialize AST.
  manually_init_ast(ast_cfg_data);

  // Perform CP provisioning operations.
  status_t result = provision(&uj, &console_out);
  if (!status_ok(result)) {
    CHECK_DIF_OK(dif_gpio_write(&gpio, kGpioPinTestError, true));
  } else {
    CHECK_DIF_OK(dif_gpio_write(&gpio, kGpioPinTestDone, true));
    base_printf("CP provisioning done.\n");
  }
  return status_ok(result);
}
