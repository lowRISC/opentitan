// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/dif/dif_keymgr_dpe.h"
#include "sw/device/lib/dif/dif_kmac.h"
#include "sw/device/lib/dif/dif_lc_ctrl.h"
#include "sw/device/lib/dif/dif_otp_ctrl.h"
#include "sw/device/lib/dif/dif_rstmgr.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/keymgr_dpe_testutils.h"
#include "sw/device/lib/testing/kmac_testutils.h"
#include "sw/device/lib/testing/lc_ctrl_testutils.h"
#include "sw/device/lib/testing/otp_ctrl_testutils.h"
#include "sw/device/lib/testing/rstmgr_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_alerts.h"
#include "sw/device/lib/testing/test_framework/ottf_test_config.h"
#include "sw/device/silicon_creator/lib/base/chip.h"
#include "sw/device/silicon_creator/lib/drivers/retention_sram.h"

#include "hw/top/otp_ctrl_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

static dif_lc_ctrl_t lc;
static dif_otp_ctrl_t otp;
static dif_rstmgr_t rstmgr;
static dif_keymgr_dpe_t keymgr_dpe;
static dif_kmac_t kmac;
// LC RMA token value in OTP SECRET2 partition.
static const uint8_t kOtpRmaToken[OTP_CTRL_PARAM_RMA_TOKEN_SIZE] = {
    0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
    0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
};

// Root key share 0 in OTP SECRET2 partition.
static const uint8_t
    kOtpRootKeyShare0[OTP_CTRL_PARAM_CREATOR_ROOT_KEY_SHARE0_SIZE] = {
        0x6e, 0x70, 0x48, 0x68, 0xa3, 0x2f, 0xfa, 0x1b, 0xd8, 0x36, 0x4d, 0x00,
        0x79, 0xbd, 0x04, 0xe6, 0x53, 0x18, 0xfc, 0xc3, 0xc9, 0xdd, 0x39, 0xfa,
        0xe0, 0x18, 0x49, 0x69, 0xc9, 0x81, 0x05, 0x17, 0x20, 0xaa, 0x23, 0x65,
        0xb8, 0x95, 0xa1, 0xe1, 0x8b, 0x8c, 0x97, 0xff, 0x86, 0x7d, 0xd3, 0xf6,
};

// Root key share 1 in OTP SECRET2 partition.
static const uint8_t
    kOtpRootKeyShare1[OTP_CTRL_PARAM_CREATOR_ROOT_KEY_SHARE1_SIZE] = {
        0x2f, 0x78, 0x6f, 0x93, 0x9a, 0xc4, 0xcf, 0x95, 0xb6, 0xec, 0x61, 0x76,
        0xbd, 0x08, 0x05, 0x0c, 0x09, 0x89, 0xe1, 0x73, 0x4b, 0x0a, 0x59, 0x1b,
        0xdd, 0x34, 0x84, 0x82, 0x32, 0x9a, 0x93, 0x31, 0x1a, 0x8b, 0x15, 0x9e,
        0xd0, 0x40, 0xdd, 0x97, 0x53, 0xc7, 0x40, 0xb8, 0x0b, 0x7e, 0x9f, 0xff};

// Enum that encodes the possible test modes.
typedef enum { kWriteMode, kReadMode, kWriteReadMode } test_mode_t;

OTTF_DEFINE_TEST_CONFIG();

/**
 * Initialize the peripherals used in this test.
 */
static void init_peripherals(void) {
  dif_otp_ctrl_config_t config = {
      .check_timeout = 100000,
      .integrity_period_mask = 0x3ffff,
      .consistency_period_mask = 0x3ffffff,
  };
  // Life cycle
  CHECK_DIF_OK(dif_lc_ctrl_init(
      mmio_region_from_addr(TOP_EARLGREY_LC_CTRL_REGS_BASE_ADDR), &lc));
  // OTP
  CHECK_DIF_OK(dif_otp_ctrl_init(
      mmio_region_from_addr(TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR), &otp));
  CHECK_DIF_OK(dif_otp_ctrl_configure(&otp, config));
  // Rstmgr
  CHECK_DIF_OK(dif_rstmgr_init(
      mmio_region_from_addr(TOP_EARLGREY_RSTMGR_BASE_ADDR), &rstmgr));
  // KMAC (init for Keymgr use)
  CHECK_DIF_OK(
      dif_kmac_init(mmio_region_from_addr(TOP_EARLGREY_KMAC_BASE_ADDR), &kmac));
  CHECK_STATUS_OK(kmac_testutils_config(&kmac, true));
  // Keymgr DPE
  CHECK_DIF_OK(dif_keymgr_dpe_init(
      mmio_region_from_addr(TOP_EARLGREY_KEYMGR_DPE_BASE_ADDR), &keymgr_dpe));
}

/**
 * Attempt to write the buffer to the specified address within the SECRET2
 * partition. If exp_result is set to kExpectFailed, the test expects the
 * access to fail with a DAI access error. If exp_result is set to
 * kExpectPassed, the test expects the test to pass without errors.
 */
static void otp_write_test(uint32_t address, const uint8_t *buffer,
                           uint32_t size, exp_test_result_t exp_result) {
  CHECK_STATUS_OK(otp_ctrl_testutils_wait_for_dai(&otp));
  for (uint32_t i = address; i < address + size; i += sizeof(uint64_t)) {
    uint64_t word;
    memcpy(&word, &buffer[i], sizeof(word));
    CHECK_DIF_OK(
        dif_otp_ctrl_dai_program64(&otp, kDifOtpCtrlPartitionSecret2, i, word));
    CHECK_STATUS_OK(otp_ctrl_testutils_wait_for_dai(&otp));
    CHECK(address <= INT32_MAX, "address must fit into int32_t");
    CHECK_STATUS_OK(otp_ctrl_testutils_dai_access_error_check(
        &otp, exp_result, (int32_t)address));
  }
}

/**
 * Attempt to read the OTP contents at the specified address within the SECRET2
 * partition, and compares the read data to the data in the buffer. If
 * exp_result is set to kExpectFailed, the test expects the access to fail
 * with a DAI access error, and it also expects the read data to NOT match with
 * the data in the buffer. If exp_result is set to kExpectPassed, the test
 * expects the test to pass without errors and the read data to match with the
 * data in the buffer.
 */
static void otp_read_test(uint32_t address, const uint8_t *buffer,
                          uint32_t size, exp_test_result_t exp_result) {
  CHECK_STATUS_OK(otp_ctrl_testutils_wait_for_dai(&otp));
  for (uint32_t i = address; i < address + size; i += sizeof(uint64_t)) {
    uint64_t got, exp;
    CHECK_DIF_OK(
        dif_otp_ctrl_dai_read_start(&otp, kDifOtpCtrlPartitionSecret2, i));
    CHECK_STATUS_OK(otp_ctrl_testutils_wait_for_dai(&otp));
    CHECK(address <= INT32_MAX, "address must fit into int32_t");
    CHECK_STATUS_OK(otp_ctrl_testutils_dai_access_error_check(
        &otp, exp_result, (int32_t)address));

    // Check whether the read data matches.
    memcpy(&exp, &buffer[i], sizeof(exp));
    CHECK_DIF_OK(dif_otp_ctrl_dai_read64_end(&otp, &got));
    if (exp_result == kExpectFailed) {
      CHECK(got != exp,
            "0x%x == 0x%x (got == exp) is not expected at address 0x%x",
            (uint32_t)got, (uint32_t)exp, address);
    } else {
      CHECK(got == exp,
            "0x%x != 0x%x (got != exp) is not expected at address 0x%x",
            (uint32_t)got, (uint32_t)exp, address);
    }
  }
}

/**
 * Test wrapper function that first calls the write and then the read test.
 */
static void otp_write_read_test(test_mode_t test_mode, uint32_t address,
                                const uint8_t *buffer, uint32_t size,
                                exp_test_result_t exp_result) {
  if (test_mode == kWriteMode || test_mode == kWriteReadMode) {
    LOG_INFO("Write test at 0x%x...", address);
    otp_write_test(address, buffer, size, exp_result);
  }
  if (test_mode == kReadMode || test_mode == kWriteReadMode) {
    LOG_INFO("Read test at 0x%x...", address);
    otp_read_test(address, buffer, size, exp_result);
  }
}

/**
 * Returns true if a testutils call failed with a locked access error.
 */
static bool is_locked_access(status_t result) {
  const char *code;
  int32_t arg;
  char mod_id[3];
  return status_extract(result, &code, &arg, mod_id) &&
         status_err(result) == kInternal && arg == kDifOtpCtrlErrorLockedAccess;
}

/**
 * Test wrapper function that calls the write and read tests above for all
 * objects within the SECRET2 partition.
 */
static void run_otp_access_tests(test_mode_t test_mode,
                                 exp_test_result_t exp_result) {
  otp_write_read_test(
      test_mode,
      OTP_CTRL_PARAM_RMA_TOKEN_OFFSET - OTP_CTRL_PARAM_SECRET2_OFFSET,
      (uint8_t *)kOtpRmaToken, OTP_CTRL_PARAM_RMA_TOKEN_SIZE, exp_result);
  otp_write_read_test(test_mode,
                      OTP_CTRL_PARAM_CREATOR_ROOT_KEY_SHARE0_OFFSET -
                          OTP_CTRL_PARAM_SECRET2_OFFSET,
                      (uint8_t *)kOtpRootKeyShare0,
                      OTP_CTRL_PARAM_CREATOR_ROOT_KEY_SHARE0_SIZE, exp_result);
  otp_write_read_test(test_mode,
                      OTP_CTRL_PARAM_CREATOR_ROOT_KEY_SHARE1_OFFSET -
                          OTP_CTRL_PARAM_SECRET2_OFFSET,
                      (uint8_t *)kOtpRootKeyShare1,
                      OTP_CTRL_PARAM_CREATOR_ROOT_KEY_SHARE1_SIZE, exp_result);
}

/**
 * Waits until one keymgr_dpe function has finished. Unlike the testutils
 * implementation, this function return an bool value instead of raising
 * an error. Some function need to raise an OP_DONE_ERROR error.
 */
static status_t keymgr_dpe_wait_for_operation_done(
    const dif_keymgr_dpe_t *keymgr_dpe, bool *success) {
  dif_keymgr_dpe_status_codes_t status;
  do {
    TRY(dif_keymgr_dpe_get_status_codes(keymgr_dpe, &status));
  } while (status == 0);
  // Fail if we receive an idle code without any error bit set!
  *success = (status == kDifKeymgrDpeStatusCodeIdle);
  return OK_STATUS();
}

/**
 * Try to initialize and derive the creator root key.
 *
 * This function only supports the TestRom. When using the real ROM then
 * the CreatorRootKey is already generated before this test is invoked.
 *
 * @param expect_init_fail Whether initialization is expected to fail.
 */
static void keymgr_dpe_advance_to_creator_root_key(bool expect_init_fail) {
  // Check the last word of the retention SRAM creator area to determine the
  // type of the ROM.
  bool is_using_test_rom =
      retention_sram_get()
          ->creator
          .reserved[ARRAYSIZE((retention_sram_t){0}.creator.reserved) - 1] ==
      TEST_ROM_IDENTIFIER;

  if (is_using_test_rom) {
    // Verify the reset state
    CHECK_STATUS_OK(
        keymgr_dpe_testutils_check_state(&keymgr_dpe, kDifKeymgrDpeStateReset));
    // The HW does not raise any OP_DONE_ERROR when the root key (from otp) is
    // not valid. The state is silently changed to "kDifKeymgrDpeStateInvalid"
    CHECK_STATUS_OK(
        keymgr_dpe_testutils_initial_load_uds(&keymgr_dpe, &kInitialParams));
    const dif_keymgr_dpe_state_t exp_state = expect_init_fail
                                                 ? kDifKeymgrDpeStateInvalid
                                                 : kDifKeymgrDpeStateAvailable;
    CHECK_STATUS_OK(keymgr_dpe_testutils_check_state(&keymgr_dpe, exp_state));
    // This advance call should trigger a OP_DONE_ERROR if the keymgr dpe is
    // in the invalid state. The corresponding alert needs to be flagged in
    // the alert framework otherwise the simulation crashes immediately.
    if (expect_init_fail) {
      CHECK_STATUS_OK(ottf_alerts_expect_alert_start(
          kTopEarlgreyAlertIdKeymgrDpeRecovOperationErr));
    }
    // Try to advance the DPE context
    CHECK(kDifOk ==
          dif_keymgr_dpe_advance_state(&keymgr_dpe, &kCreatorRootKeyParams));
    // Wait until the operation finishs and check if any error was raised
    bool operation_succ_done;
    CHECK_STATUS_OK(
        keymgr_dpe_wait_for_operation_done(&keymgr_dpe, &operation_succ_done));
    CHECK(expect_init_fail ^ operation_succ_done);
    // Verify if the alert was raised if the function is expected to fail
    if (expect_init_fail) {
      CHECK_STATUS_OK(ottf_alerts_expect_alert_finish(
          kTopEarlgreyAlertIdKeymgrDpeRecovOperationErr));
    }
  } else {
    CHECK(false, "ROM not implemented yet");
  }
}

/**
 * Checks that the first advance command does not complete.
 */
static void keymgr_dpe_check_cannot_advance(void) {
  LOG_INFO("Check that the keymgr dpe cannot advance...");
  CHECK_STATUS_OK(
      keymgr_dpe_testutils_check_state(&keymgr_dpe, kDifKeymgrDpeStateReset));
  // Try to initialize the key manager dpe. We expect this call to fail with
  // a "kDifLocked" code, since the key manager is not enabled.
  // Use dif_*** function instead of testutils wrapper to avoid a cast error
  CHECK(kDifLocked ==
            dif_keymgr_dpe_initialize(&keymgr_dpe, kInitialParams.slot_dst_sel),
        "Keymgr dpe is not expected to be available in this LC state.");
  CHECK_STATUS_OK(keymgr_dpe_testutils_wait_for_operation_done(&keymgr_dpe));
}

/**
 * Check that the key manager dpe flags the KMAC inputs as invalid. This happens
 * when the root keys are not valid and hence tied to all-zero inside the key
 * manager.
 */
static void keymgr_dpe_check_root_key_is_invalid(void) {
  LOG_INFO("Trying to advance to CreatorRootKey and expecting failure...");
  keymgr_dpe_advance_to_creator_root_key(/*expect_init_fail=*/true);
}

/**
 * Generate a SW key and store it within the retention SRAM.
 */
static void keymgr_dpe_check_can_generate_key(void) {
  LOG_INFO("Trying to advance to CreatorRootKey and expecting success...");
  keymgr_dpe_advance_to_creator_root_key(/*expect_init_fail=*/false);
  LOG_INFO("Check that the Keymgr dpe can generate a key...");
  CHECK_STATUS_OK(
      keymgr_dpe_testutils_generate_key(&keymgr_dpe, &kKeyVersionedParams));
}

/**
 * Resets the chip.
 */
static void reset_chip(void) {
  CHECK_DIF_OK(dif_rstmgr_software_device_reset(&rstmgr));
  busy_spin_micros(100);
  CHECK(false, "Should have reset before this line");
}

/**
 * This tests the impact of the lc_creator_seed_sw_rw_en and lc_seed_hw_rd_en
 * life cycle access control signals on the SECRET2 partition. Since it uses
 * the key manager to perform some of the testing, this test also checks the
 * impact of lc_keymgr_en on the key manager.
 *
 * The SECRETT2 partition should only be readable/writable by SW in
 * PROD/RMA/DEV. Once it is locked, the partition is not accessible by SW
 * anymore, but becomes accessible to HW (key manager).
 *
 * The test can be run in different life cycle states and figure out what to
 * check based on the state exposed in the life cycle controller.
 *
 * PROD/DEV/RMA:
 * 1)  Provision non-constant creator/owner secrets to NVM
 * 2)  Program SECRET2 partition and read it back
 * 3)  Check that the key manager advance errors out due to all-zero root key
 * 4)  Reset the chip
 * 5)  Check that the SECRET2 partition can still be read
 * 6)  Check that the key manager advance errors out due to all-zero root key
 * 7)  Lock the SECRET2 partition
 * 8)  Reset the chip
 * 9)  Check that the SECRET2 partition is not accessible anymore
 * 10) Check that the key manager can generate a SW key without errors
 *
 * All other life cycle states:
 * 1) Check that key manager cannot be initialized because it is disabled
 * 2) Check the SECRET2 partition is not accessible
 *
 */
bool test_main(void) {
  bool is_computed;
  dif_lc_ctrl_state_t state;
  dif_rstmgr_reset_info_bitfield_t rst_info;
  init_peripherals();

  rst_info = rstmgr_testutils_reason_get();
  rstmgr_testutils_reason_clear();

  CHECK_DIF_OK(dif_lc_ctrl_get_state(&lc, &state));
  CHECK_STATUS_OK(lc_ctrl_testutils_lc_state_log(&state));

  switch (state) {
    case kDifLcCtrlStateDev:
    case kDifLcCtrlStateProd:
    case kDifLcCtrlStateProdEnd:
    case kDifLcCtrlStateRma:
      if (rst_info & kDifRstmgrResetInfoPor) {
        LOG_INFO("First access test iteration...");
        // Make sure the secrets in NVM are non-zero.
        CHECK_STATUS_OK(
            keymgr_dpe_testutils_nvm_init(&kCreatorSecret, &kOwnerSecret));
        // Program the SECRET2 partition and perform read back test.
        run_otp_access_tests(kWriteReadMode, kExpectPassed);
        // We expect the root key to be invalid at this point.
        keymgr_dpe_check_root_key_is_invalid();
        reset_chip();

      } else if (rst_info == kDifRstmgrResetInfoSw) {
        CHECK_DIF_OK(dif_otp_ctrl_is_digest_computed(
            &otp, kDifOtpCtrlPartitionSecret2, &is_computed));

        if (!is_computed) {
          LOG_INFO("Second access test iteration...");
          // SECRET2 partition should still be readable.
          run_otp_access_tests(kReadMode, kExpectPassed);
          // We expect the root key to still be invalid at this point, since
          // SECRET2 has not been locked yet.
          keymgr_dpe_check_root_key_is_invalid();
          // Lock the SECRET2 partition.
          CHECK_STATUS_OK(otp_ctrl_testutils_lock_partition(
              &otp, kDifOtpCtrlPartitionSecret2, 0));
          reset_chip();
        } else {
          LOG_INFO("Third access test iteration...");
          // All accesses are disallowed.
          run_otp_access_tests(kWriteReadMode, kExpectFailed);
          // At this point we expect that the keymgr dpe can generate keys
          // without errors.
          keymgr_dpe_check_can_generate_key();
          // Test passed.
          return true;
        }
      } else {
        LOG_ERROR("Unexpected reset info 0x%02X", rst_info);
      }

      break;
    default:  // this covers all TEST_UNLOCKED* states.
      // Accesses to the SECRET2 partition should error out.
      run_otp_access_tests(kWriteReadMode, kExpectFailed);
      // The testutils must report the errors as well. A read of HW_CFG0,
      // which has no read lock, clears the DAI error before each denial.
      uint32_t hw_cfg0_word;
      uint64_t word;
      CHECK_STATUS_OK(otp_ctrl_testutils_dai_read32(
          &otp, kDifOtpCtrlPartitionHwCfg0, /*address=*/0, &hw_cfg0_word));
      CHECK(is_locked_access(otp_ctrl_testutils_dai_read64(
          &otp, kDifOtpCtrlPartitionSecret2, /*address=*/0, &word)));
      CHECK_STATUS_OK(otp_ctrl_testutils_dai_read32(
          &otp, kDifOtpCtrlPartitionHwCfg0, /*address=*/0, &hw_cfg0_word));
      CHECK(is_locked_access(otp_ctrl_testutils_lock_partition(
          &otp, kDifOtpCtrlPartitionSecret2, /*digest=*/0)));
      // Keymgr dpe initialization should not work in this state.
      keymgr_dpe_check_cannot_advance();
      // Test passed.
      return true;
  }

  return false;
}
