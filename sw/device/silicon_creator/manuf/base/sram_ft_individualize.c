// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdint.h>

#include "sw/device/lib/crypto/drivers/entropy.h"
#include "sw/device/lib/dif/dif_flash_ctrl.h"
#include "sw/device/lib/dif/dif_gpio.h"
#include "sw/device/lib/dif/dif_otp_ctrl.h"
#include "sw/device/lib/dif/dif_pinmux.h"
#include "sw/device/lib/runtime/print.h"
#include "sw/device/lib/testing/flash_ctrl_testutils.h"
#include "sw/device/lib/testing/json/provisioning_data.h"
#include "sw/device/lib/testing/pinmux_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_console.h"
#include "sw/device/lib/testing/test_framework/ottf_test_config.h"
#include "sw/device/lib/testing/test_framework/status.h"
#include "sw/device/lib/testing/test_framework/ujson_ottf.h"
#include "sw/device/silicon_creator/lib/boot_data.h"
#include "sw/device/silicon_creator/manuf/base/flash_info_permissions.h"
#include "sw/device/silicon_creator/manuf/base/ft_device_id.h"
#include "sw/device/silicon_creator/manuf/lib/ast_program.h"
#include "sw/device/silicon_creator/manuf/lib/flash_info_fields.h"
#include "sw/device/silicon_creator/manuf/lib/individualize.h"
#include "sw/device/silicon_creator/manuf/lib/individualize_sw_cfg.h"
#include "sw/device/silicon_creator/manuf/lib/otp_fields.h"

#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

static dif_flash_ctrl_state_t flash_ctrl_state;
static dif_gpio_t gpio;
static dif_otp_ctrl_t otp_ctrl;
static dif_pinmux_t pinmux;

static manuf_ft_individualize_data_t in_data;

// ATE Indicator GPIOs.
static const dif_gpio_pin_t kGpioPinTestStart = 0;
static const dif_gpio_pin_t kGpioPinTestDone = 1;
static const dif_gpio_pin_t kGpioPinTestError = 2;
static const dif_gpio_pin_t kGpioPinSpiConsoleTxReady = 3;
static const dif_gpio_pin_t kGpioPinSpiConsoleRxReady = 4;

#ifndef ATE
OTTF_DEFINE_TEST_CONFIG(.console.type = kOttfConsoleSpiDevice,
                        .console.base_addr = TOP_EARLGREY_SPI_DEVICE_BASE_ADDR,
                        .console.test_may_clobber = false,
                        .silence_console_prints = true,
                        .console_tx_indicator.enable = true,
                        .console_tx_indicator.spi_console_tx_ready_mio =
                            kTopEarlgreyPinmuxMioOutIoa5,
                        .console_tx_indicator.spi_console_tx_ready_gpio =
                            kGpioPinSpiConsoleTxReady);
#else
OTTF_DEFINE_TEST_CONFIG();
#endif

/**
 * Initializes all DIF handles used in this SRAM program.
 */
static status_t peripheral_handles_init(void) {
  TRY(dif_flash_ctrl_init_state(
      &flash_ctrl_state,
      mmio_region_from_addr(TOP_EARLGREY_FLASH_CTRL_CORE_BASE_ADDR)));
  TRY(dif_gpio_init(mmio_region_from_addr(TOP_EARLGREY_GPIO_BASE_ADDR), &gpio));
  TRY(dif_otp_ctrl_init(
      mmio_region_from_addr(TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR), &otp_ctrl));
  TRY(dif_pinmux_init(mmio_region_from_addr(TOP_EARLGREY_PINMUX_AON_BASE_ADDR),
                      &pinmux));
  return OK_STATUS();
}

/**
 * Configure the ATE GPIO indicator pins.
 */
static status_t configure_ate_gpio_indicators(void) {
  // IOA6 / GPIO4 is for SPI console RX ready signal.
  TRY(dif_pinmux_output_select(
      &pinmux, kTopEarlgreyPinmuxMioOutIoa6,
      kTopEarlgreyPinmuxOutselGpioGpio0 + kGpioPinSpiConsoleRxReady));
  // IOA5 / GPIO3 is for SPI console TX ready signal.
  TRY(dif_pinmux_output_select(
      &pinmux, kTopEarlgreyPinmuxMioOutIoa5,
      kTopEarlgreyPinmuxOutselGpioGpio0 + kGpioPinSpiConsoleTxReady));
  // IOA0 / GPIO2 is for error reporting.
  TRY(dif_pinmux_output_select(
      &pinmux, kTopEarlgreyPinmuxMioOutIoa0,
      kTopEarlgreyPinmuxOutselGpioGpio0 + kGpioPinTestError));
  // IOA1 / GPIO1 is for test done reporting.
  TRY(dif_pinmux_output_select(
      &pinmux, kTopEarlgreyPinmuxMioOutIoa1,
      kTopEarlgreyPinmuxOutselGpioGpio0 + kGpioPinTestDone));
  // IOA4 / GPIO0 is for test start reporting.
  TRY(dif_pinmux_output_select(
      &pinmux, kTopEarlgreyPinmuxMioOutIoa4,
      kTopEarlgreyPinmuxOutselGpioGpio0 + kGpioPinTestStart));
  TRY(dif_gpio_output_set_enabled_all(&gpio,
                                      0x1f));       // Enable first 5 GPIOs.
  TRY(dif_gpio_write_all(&gpio, /*write_val=*/0));  // Intialize all to 0.
  return OK_STATUS();
}

/**
 * Patches the AST configuration if a patch exists in flash info page 0.
 *
 * The patch is a word of the AST calibration data, which has the layout of
 * CREATOR_SW_CFG_AST_CFG: the patch address is the index of the word and the
 * patch value replaces it. The patched data is written to the AST registers
 * through the AST configuration map, like at the start of this program. The
 * patch only applies to this program: the calibration data in flash, which
 * is copied to OTP later, is not changed.
 */
static status_t patch_ast_config_value(void) {
  uint32_t byte_address = 0;
  TRY(flash_ctrl_testutils_info_region_setup_properties(
      &flash_ctrl_state, kFlashInfoFieldAstIndividPatchAddr.page,
      kFlashInfoFieldAstIndividPatchAddr.bank,
      kFlashInfoFieldAstIndividPatchAddr.partition, kFlashInfoPage0Permissions,
      &byte_address));

  // Read patch address and value from flash info 0.
  uint32_t ast_patch_word;
  uint32_t ast_patch_value;
  TRY(manuf_flash_info_field_read(
      &flash_ctrl_state, kFlashInfoFieldAstIndividPatchAddr, &ast_patch_word,
      kFlashInfoFieldAstIndividPatchAddrSizeIn32BitWords));
  TRY(manuf_flash_info_field_read(
      &flash_ctrl_state, kFlashInfoFieldAstIndividPatchVal, &ast_patch_value,
      kFlashInfoFieldAstIndividPatchValSizeIn32BitWords));

  // Only patch AST if the patch value is present.
  if (ast_patch_value != 0 && ast_patch_value != UINT32_MAX) {
    // Check the word is within the calibration data before patching it.
    TRY_CHECK(ast_patch_word < kFlashInfoAstCalibrationDataSizeIn32BitWords);
    uint32_t ast_cfg[kFlashInfoAstCalibrationDataSizeIn32BitWords];
    TRY(manuf_flash_info_field_read(
        &flash_ctrl_state, kFlashInfoFieldAstCalibrationData, ast_cfg,
        kFlashInfoAstCalibrationDataSizeIn32BitWords));
    ast_cfg[ast_patch_word] = ast_patch_value;
    ast_program_write_fields(ast_cfg);
  }

  return OK_STATUS();
}

/**
 * Provisions the (default) boot data explicitly.
 *
 * This function is used to ensure the perso is bootable when the
 * `DEFAULT_BOOT_DATA_IN_PROD_EN` OTP is disabled. This is done by
 * explicitly provisioning the default boot data. This function is a
 * no-op if any boot data has already been provisioned.
 */
static status_t provision_boot_data(void) {
  boot_data_t boot_data;
  TRY(boot_data_read(kLcStateTest, &boot_data));
  TRY(boot_data_write(&boot_data));
  return OK_STATUS();
}

/**
 * Provision OTP {CreatorSw,OwnerSw,Hw}Cfg and RotCreatorAuth{Codesign,State}
 * partitions.
 *
 * Note: CreatorSwCfg and OwnerSwCfg partitions are not locked yet, as not
 * all fields can be programmed until the personalization stage.
 */
static status_t provision(ujson_t *uj) {
  // Patch AST config if requested.
  TRY(patch_ast_config_value());

  // Perform OTP writes.
#ifndef ATE
  // Get host data.
  base_printf("Waiting for FT SRAM provisioning data ...");
  TRY(dif_gpio_write(&gpio, kGpioPinSpiConsoleRxReady, true));
  TRY(ujson_deserialize_manuf_ft_individualize_data_t(uj, &in_data));
  TRY(dif_gpio_write(&gpio, kGpioPinSpiConsoleRxReady, false));
  TRY(manuf_individualize_device_hw_cfg(&flash_ctrl_state, &otp_ctrl,
                                        kFlashInfoPage0Permissions,
                                        in_data.ft_device_id));
#else
  TRY(manuf_individualize_device_hw_cfg(
      &flash_ctrl_state, &otp_ctrl, kFlashInfoPage0Permissions, kFtDeviceId));
#endif
  TRY(manuf_individualize_device_rot_creator_auth_codesign(&otp_ctrl));
  TRY(manuf_individualize_device_rot_creator_auth_state(&otp_ctrl));
  TRY(manuf_individualize_device_owner_sw_cfg(&otp_ctrl));
  TRY(manuf_individualize_device_creator_sw_cfg(&otp_ctrl, &flash_ctrl_state));
  TRY(provision_boot_data());

  return OK_STATUS();
}

bool test_main(void) {
  CHECK_STATUS_OK(peripheral_handles_init());
  CHECK_STATUS_OK(entropy_complex_init());
  CHECK_STATUS_OK(configure_ate_gpio_indicators());
  ujson_t uj;
#ifndef ATE
  ottf_console_init();
  uj = ujson_ottf_console();
#endif

  // Perform provisioning operations.
  CHECK_DIF_OK(dif_gpio_write(&gpio, kGpioPinTestStart, true));
  status_t result = provision(&uj);
  if (!status_ok(result)) {
    CHECK_DIF_OK(dif_gpio_write(&gpio, kGpioPinTestError, true));
  } else {
    CHECK_DIF_OK(dif_gpio_write(&gpio, kGpioPinTestDone, true));
  }
  return true;
}
