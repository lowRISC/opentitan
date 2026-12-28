// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
#include "sw/device/lib/crypto/drivers/entropy.h"

#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/base/status.h"
#include "sw/device/lib/crypto/drivers/entropy_kat.h"
#include "sw/device/lib/crypto/impl/status.h"
#include "sw/device/lib/dif/dif_otbn.h"
#include "sw/device/lib/runtime/ibex.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_alerts.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/tests/otbn_randomness_impl.h"

#include "csrng_regs.h"
#include "edn_regs.h"
#include "entropy_src_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

#define MODULE_ID MAKE_MODULE_ID('e', 'n', 't')

OTTF_DEFINE_TEST_CONFIG();

/**
 * Reconfigures ENTROPY_SRC to Firmware Override: Extract & Insert mode.
 */
static status_t fw_override_enable(void) {
  uint32_t base = TOP_EARLGREY_ENTROPY_SRC_BASE_ADDR;

  abs_mmio_write32(base + ENTROPY_SRC_MODULE_ENABLE_REG_OFFSET,
                   kMultiBitBool4False);
  IBEX_TRY_SPIN_FOR(
      bitfield_bit32_read(
          abs_mmio_read32(base + ENTROPY_SRC_DEBUG_STATUS_REG_OFFSET),
          ENTROPY_SRC_DEBUG_STATUS_MAIN_SM_IDLE_BIT),
      /*timeout_usec=*/10000);
  IBEX_TRY_SPIN_FOR(abs_mmio_read32(base + ENTROPY_SRC_REGWEN_REG_OFFSET) == 1,
                    /*timeout_usec=*/10000);

  uint32_t ctrl = bitfield_field32_write(
      0, ENTROPY_SRC_FW_OV_CONTROL_FW_OV_MODE_FIELD, kMultiBitBool4True);
  ctrl = bitfield_field32_write(
      ctrl, ENTROPY_SRC_FW_OV_CONTROL_FW_OV_ENTROPY_INSERT_FIELD,
      kMultiBitBool4True);
  abs_mmio_write32(base + ENTROPY_SRC_FW_OV_CONTROL_REG_OFFSET, ctrl);
  abs_mmio_write32(base + ENTROPY_SRC_MODULE_ENABLE_REG_OFFSET,
                   kMultiBitBool4True);
  return OK_STATUS();
}

static status_t entropy_complex_init_test(void) {
  TRY(entropy_complex_init(kHardenedBoolFalse));

  // Check the configuration.
  TRY(entropy_complex_check(kHardenedBoolFalse));

  // The following test requests entropy from both EDN0 and EDN1.
  dif_otbn_t otbn;
  TRY_CHECK(dif_otbn_init(mmio_region_from_addr(TOP_EARLGREY_OTBN_BASE_ADDR),
                          &otbn) == kDifOk);
  otbn_randomness_test_start(&otbn, /*iters=*/0);
  TRY_CHECK(otbn_randomness_test_end(&otbn, /*skip_otbn_don_check=*/false));
  return OK_STATUS();
}

static status_t run_negative_test(void) {
  LOG_INFO("Running negative tests.");

  // Test too large length outputs
  CHECK(entropy_csrng_generate_start(NULL, 0x2001).value ==
        OTCRYPTO_BAD_ARGS.value);

  // Test invalid seed material lengths.
  entropy_seed_material_t bad_len_seed = {.len = kEntropySeedWords + 1,
                                          .data = {0}};
  CHECK(entropy_csrng_update(&bad_len_seed).value == OTCRYPTO_RECOV_ERR.value);
  bad_len_seed.len = 1;
  CHECK(entropy_csrng_update(&bad_len_seed).value == OTCRYPTO_RECOV_ERR.value);
  bad_len_seed.len = kEntropySeedWords - 1;
  CHECK(entropy_csrng_update(&bad_len_seed).value == OTCRYPTO_RECOV_ERR.value);

  // Test entropy_complex_check with firmware override enabled
  TRY(fw_override_enable());
  CHECK(entropy_complex_check(kHardenedBoolFalse).value ==
        OTCRYPTO_RECOV_ERR.value);
  // Initializing the entropy complex switches firmware override off again.
  TRY(entropy_complex_init(kHardenedBoolFalse));
  TRY(entropy_complex_check(kHardenedBoolFalse));

  // Test entropy_complex_check with a disabled CSRNG
  uint32_t csrng_ctrl_addr =
      TOP_EARLGREY_CSRNG_BASE_ADDR + CSRNG_CTRL_REG_OFFSET;
  uint32_t old_csrng_ctrl = abs_mmio_read32(csrng_ctrl_addr);
  CHECK_STATUS_OK(
      ottf_alerts_expect_alert_start(kTopEarlgreyAlertIdCsrngRecovAlert));
  abs_mmio_write32(csrng_ctrl_addr, 0);
  CHECK(entropy_complex_check(kHardenedBoolFalse).value ==
        OTCRYPTO_RECOV_ERR.value);
  abs_mmio_write32(csrng_ctrl_addr, old_csrng_ctrl);
  CHECK_STATUS_OK(
      ottf_alerts_expect_alert_finish(kTopEarlgreyAlertIdCsrngRecovAlert));

  // Test entropy_complex_check with a disabled EDN0
  uint32_t edn0_ctrl_addr = TOP_EARLGREY_EDN0_BASE_ADDR + EDN_CTRL_REG_OFFSET;
  uint32_t old_edn0_ctrl = abs_mmio_read32(edn0_ctrl_addr);
  CHECK_STATUS_OK(
      ottf_alerts_expect_alert_start(kTopEarlgreyAlertIdEdn0RecovAlert));
  abs_mmio_write32(edn0_ctrl_addr, 0);
  CHECK(entropy_complex_check(kHardenedBoolFalse).value ==
        OTCRYPTO_RECOV_ERR.value);
  abs_mmio_write32(edn0_ctrl_addr, old_edn0_ctrl);
  CHECK_STATUS_OK(
      ottf_alerts_expect_alert_finish(kTopEarlgreyAlertIdEdn0RecovAlert));

  return OTCRYPTO_OK;
}

static status_t health_test_config_check_test(void) {
  LOG_INFO("Running health test config check tests.");

  // Test with FIPS set to False
  TRY(entropy_complex_health_test_config_check(kHardenedBoolFalse));
  CHECK(entropy_complex_health_test_config_check(kHardenedBoolTrue).value ==
        OTCRYPTO_RECOV_ERR.value);

  return OK_STATUS();
}

static status_t upgrade_fips_test(void) {
  LOG_INFO("Running test to check it is possible to upgrade to fips.");

  // Test with FIPS set to True
  TRY(entropy_complex_init(kHardenedBoolTrue));
  TRY(entropy_complex_health_test_config_check(kHardenedBoolTrue));
  CHECK(entropy_complex_health_test_config_check(kHardenedBoolFalse).value ==
        OTCRYPTO_RECOV_ERR.value);

  return OK_STATUS();
}

bool test_main(void) {
  status_t result = OK_STATUS();

  EXECUTE_TEST(result, entropy_complex_init_test);
  EXECUTE_TEST(result, health_test_config_check_test);
  EXECUTE_TEST(result, entropy_csrng_kat);
  EXECUTE_TEST(result, run_negative_test);

  // Needs to be the last test as it upgrades to fips as we can not downgrade.
  EXECUTE_TEST(result, upgrade_fips_test);

  return status_ok(result);
}
