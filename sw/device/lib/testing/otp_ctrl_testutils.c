// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/testing/otp_ctrl_testutils.h"

#include "sw/device/lib/dif/dif_otp_ctrl.h"
#include "sw/device/lib/runtime/ibex.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/check.h"

#define MODULE_ID MAKE_MODULE_ID('o', 'c', 't')

/*
 * OTP the Direct Access Interface (DAI) operation time-out in micro seconds.
 *
 * It is not possible to predict the specific cycle count that a DAI operation
 * takes, thus arbitrary value of 10ms is used.
 */
const uint16_t kOtpDaiTimeoutUs = 10000;

/**
 * Checks whether the DAI operation has finished.
 */
static bool dai_finished(const dif_otp_ctrl_t *otp_ctrl) {
  dif_otp_ctrl_status_t status;
  dif_result_t res = dif_otp_ctrl_get_status(otp_ctrl, &status);
  return res == kDifOk &&
         bitfield_bit32_read(status.codes, kDifOtpCtrlStatusCodeDaiIdle);
}

status_t otp_ctrl_testutils_dai_access_error_check(
    const dif_otp_ctrl_t *otp_ctrl, exp_test_result_t exp_result,
    int32_t address) {
  dif_otp_ctrl_status_t status;
  TRY(dif_otp_ctrl_get_status(otp_ctrl, &status));
  if (exp_result == kExpectFailed) {
    if (!bitfield_bit32_read(status.codes, kDifOtpCtrlStatusCodeDaiError)) {
      LOG_ERROR("Expected a DAI error for access to 0x%x", address);
    }
    if (status.causes[kDifOtpCtrlPartitionDaiError] !=
        kDifOtpCtrlErrorLockedAccess) {
      LOG_ERROR("Expected access locked error for access to 0x%x", address);
    }
  } else {
    if (bitfield_bit32_read(status.codes, kDifOtpCtrlStatusCodeDaiError)) {
      LOG_ERROR("No DAI error expected for access to 0x%x", address);
    }
    if (status.causes[kDifOtpCtrlPartitionDaiError] != kDifOtpCtrlErrorOk) {
      LOG_ERROR("No DAI error code expected for access to 0x%x", address);
    }
  }
  return OK_STATUS();
}

status_t otp_ctrl_testutils_wait_for_dai(const dif_otp_ctrl_t *otp_ctrl) {
  TRY(otp_ctrl_testutils_wait_for_dai_pre_hook(otp_ctrl));
  IBEX_TRY_SPIN_FOR(dai_finished(otp_ctrl), kOtpDaiTimeoutUs);
  TRY(otp_ctrl_testutils_wait_for_dai_post_hook(otp_ctrl));
  return OK_STATUS();
}

/**
 * Checks whether the last DAI operation reported an error.
 *
 * A corrected ECC error is ignored because the read data is valid.
 *
 * @param otp otp_ctrl instance
 * @return OK_STATUS if there were no errors detected.
 */
OT_WARN_UNUSED_RESULT
static status_t otp_ctrl_dai_error_check(const dif_otp_ctrl_t *otp) {
  dif_otp_ctrl_status_t status;
  TRY(dif_otp_ctrl_get_status(otp, &status));
  dif_otp_ctrl_error_t error = status.causes[kDifOtpCtrlPartitionDaiError];
  if (bitfield_bit32_read(status.codes, kDifOtpCtrlStatusCodeDaiError) &&
      error != kDifOtpCtrlErrorMacroRecoverableRead) {
    return INTERNAL((int32_t)error);
  }
  return OK_STATUS();
}

status_t otp_ctrl_testutils_lock_partition(const dif_otp_ctrl_t *otp,
                                           dif_otp_ctrl_partition_t partition,
                                           uint64_t digest) {
  TRY(otp_ctrl_testutils_wait_for_dai(otp));
  TRY(dif_otp_ctrl_dai_digest(otp, partition, digest));
  TRY(otp_ctrl_testutils_wait_for_dai(otp));
  return otp_ctrl_dai_error_check(otp);
}

status_t otp_ctrl_testutils_dai_read32(const dif_otp_ctrl_t *otp,
                                       dif_otp_ctrl_partition_t partition,
                                       uint32_t address, uint32_t *result) {
  TRY(otp_ctrl_testutils_wait_for_dai(otp));
  TRY(otp_ctrl_testutils_dai_read_pre_hook(otp));
  TRY(dif_otp_ctrl_dai_read_start(otp, partition, address));
  TRY(otp_ctrl_testutils_wait_for_dai(otp));
  status_t error = otp_ctrl_dai_error_check(otp);
  TRY(dif_otp_ctrl_dai_read32_end(otp, result));
  TRY(otp_ctrl_testutils_dai_read_post_hook(otp));
  return error;
}

/**
 * Reads `len` 32-bit words of a partition, starting at `start_address`.
 *
 * If `check` is set, a DAI error other than a corrected ECC error stops the
 * loop once the failing read has completed.
 *
 * @return OK_STATUS if there were no errors detected.
 */
static status_t dai_read32_array(const dif_otp_ctrl_t *otp,
                                 dif_otp_ctrl_partition_t partition,
                                 uint32_t start_address, uint32_t *buffer,
                                 size_t len, bool check) {
  uint32_t stop_address = start_address + (len * sizeof(uint32_t));
  for (uint32_t addr = start_address, i = 0; addr < stop_address;
       addr += sizeof(uint32_t), ++i) {
    TRY(otp_ctrl_testutils_wait_for_dai(otp));
    TRY(otp_ctrl_testutils_dai_read_pre_hook(otp));
    TRY(dif_otp_ctrl_dai_read_start(otp, partition, addr));
    TRY(otp_ctrl_testutils_wait_for_dai(otp));
    status_t error = check ? otp_ctrl_dai_error_check(otp) : OK_STATUS();
    TRY(dif_otp_ctrl_dai_read32_end(otp, &buffer[i]));
    TRY(otp_ctrl_testutils_dai_read_post_hook(otp));
    TRY(error);
  }
  return OK_STATUS();
}

status_t otp_ctrl_testutils_dai_read32_array(const dif_otp_ctrl_t *otp,
                                             dif_otp_ctrl_partition_t partition,
                                             uint32_t start_address,
                                             uint32_t *buffer, size_t len) {
  return dai_read32_array(otp, partition, start_address, buffer, len,
                          /*check=*/true);
}

status_t otp_ctrl_testutils_dai_read32_array_unchecked(
    const dif_otp_ctrl_t *otp, dif_otp_ctrl_partition_t partition,
    uint32_t start_address, uint32_t *buffer, size_t len) {
  return dai_read32_array(otp, partition, start_address, buffer, len,
                          /*check=*/false);
}

status_t otp_ctrl_testutils_dai_read64(const dif_otp_ctrl_t *otp,
                                       dif_otp_ctrl_partition_t partition,
                                       uint32_t address, uint64_t *result) {
  TRY(otp_ctrl_testutils_wait_for_dai(otp));
  TRY(otp_ctrl_testutils_dai_read_pre_hook(otp));
  TRY(dif_otp_ctrl_dai_read_start(otp, partition, address));
  TRY(otp_ctrl_testutils_wait_for_dai(otp));
  status_t error = otp_ctrl_dai_error_check(otp);
  TRY(dif_otp_ctrl_dai_read64_end(otp, result));
  TRY(otp_ctrl_testutils_dai_read_post_hook(otp));
  return error;
}

status_t otp_ctrl_testutils_dai_read64_array(const dif_otp_ctrl_t *otp,
                                             dif_otp_ctrl_partition_t partition,
                                             uint32_t start_address,
                                             uint64_t *buffer, size_t len) {
  uint32_t stop_address = start_address + (len * sizeof(uint64_t));
  for (uint32_t addr = start_address, i = 0; addr < stop_address;
       addr += sizeof(uint64_t), ++i) {
    TRY(otp_ctrl_testutils_wait_for_dai(otp));
    TRY(otp_ctrl_testutils_dai_read_pre_hook(otp));
    TRY(dif_otp_ctrl_dai_read_start(otp, partition, addr));
    TRY(otp_ctrl_testutils_wait_for_dai(otp));
    status_t error = otp_ctrl_dai_error_check(otp);
    TRY(dif_otp_ctrl_dai_read64_end(otp, &buffer[i]));
    TRY(otp_ctrl_testutils_dai_read_post_hook(otp));
    TRY(error);
  }
  return OK_STATUS();
}

/**
 * Checks if there were any errors found after executing a DAI write transaction
 * to the SECRET2 partition.
 *
 * @param otp otp_ctrl instance
 * @return OK_STATUS if there were no errors detected.
 */
OT_WARN_UNUSED_RESULT
static status_t otp_ctrl_dai_write_error_check(const dif_otp_ctrl_t *otp) {
  dif_otp_ctrl_status_t status;
  TRY(dif_otp_ctrl_get_status(otp, &status));

  // TODO: Check for other OTP errors.
  if (bitfield_bit32_read(status.codes, kDifOtpCtrlStatusCodeDaiIdle) &&
      !bitfield_bit32_read(status.codes, kDifOtpCtrlStatusCodeDaiError)) {
    return OK_STATUS();
  }
  LOG_ERROR("dai_write_error_check code: 0x%x", status.codes);
  return INTERNAL();
}

status_t otp_ctrl_testutils_dai_write32(const dif_otp_ctrl_t *otp,
                                        dif_otp_ctrl_partition_t partition,
                                        uint32_t start_address,
                                        const uint32_t *buffer, size_t len) {
  // Software partitions don't have scrambling or ECC enabled, so it is possible
  // to read the value and compare it against the expected value before
  // performing the write.
  bool check_before_write = (
#ifdef OPENTITAN_IS_EARLGREY
      partition == kDifOtpCtrlPartitionRotCreatorAuthCodesign ||
      partition == kDifOtpCtrlPartitionRotCreatorAuthState ||
#endif  // OPENTITAN_IS_EARLGREY
      partition == kDifOtpCtrlPartitionCreatorSwCfg ||
      partition == kDifOtpCtrlPartitionOwnerSwCfg);
  uint32_t stop_address = start_address + (len * sizeof(uint32_t));
  for (uint32_t addr = start_address, i = 0; addr < stop_address;
       addr += sizeof(uint32_t), ++i) {
    uint32_t read_data;
    if (check_before_write) {
      TRY(otp_ctrl_testutils_dai_read32(otp, partition, addr, &read_data));
      if (read_data == buffer[i]) {
        continue;
      }
      if (read_data != 0) {
        LOG_ERROR("OTP partition: %d addr[0x%x] got: 0x%08x, expected: 0x%08x",
                  partition, addr, read_data, buffer[i]);
        return INTERNAL();
      }
    }

    TRY(otp_ctrl_testutils_wait_for_dai(otp));
    TRY(otp_ctrl_testutils_dai_write_pre_hook(otp));
    TRY(dif_otp_ctrl_dai_program32(otp, partition, addr, buffer[i]));
    TRY(otp_ctrl_testutils_dai_write_post_hook(otp));
    TRY(otp_ctrl_testutils_wait_for_dai(otp));
    TRY(otp_ctrl_testutils_dai_write_pre_error_check_hook(otp));
    TRY(otp_ctrl_dai_write_error_check(otp));
    TRY(otp_ctrl_testutils_dai_write_post_error_check_hook(otp));

    TRY(otp_ctrl_testutils_dai_read32(otp, partition, addr, &read_data));
    if (read_data != buffer[i]) {
      return INTERNAL();
    }
  }
  return OK_STATUS();
}

status_t otp_ctrl_testutils_dai_write64(const dif_otp_ctrl_t *otp,
                                        dif_otp_ctrl_partition_t partition,
                                        uint32_t start_address,
                                        const uint64_t *buffer, size_t len) {
  uint32_t stop_address = start_address + (len * sizeof(uint64_t));
  for (uint32_t addr = start_address, i = 0; addr < stop_address;
       addr += sizeof(uint64_t), ++i) {
    TRY(otp_ctrl_testutils_wait_for_dai(otp));
    TRY(otp_ctrl_testutils_dai_write_pre_hook(otp));
    TRY(dif_otp_ctrl_dai_program64(otp, partition, addr, buffer[i]));
    TRY(otp_ctrl_testutils_dai_write_post_hook(otp));
    TRY(otp_ctrl_testutils_wait_for_dai(otp));
    TRY(otp_ctrl_testutils_dai_write_pre_error_check_hook(otp));
    TRY(otp_ctrl_dai_write_error_check(otp));
    TRY(otp_ctrl_testutils_dai_write_post_error_check_hook(otp));

    uint64_t read_data;
    TRY(otp_ctrl_testutils_dai_read64(otp, partition, addr, &read_data));
    if (read_data != buffer[i]) {
      return INTERNAL();
    }
  }
  return OK_STATUS();
}

OT_WEAK
status_t otp_ctrl_testutils_wait_for_dai_pre_hook(
    const dif_otp_ctrl_t *otp_ctrl) {
  return OK_STATUS();
}

OT_WEAK
status_t otp_ctrl_testutils_wait_for_dai_post_hook(
    const dif_otp_ctrl_t *otp_ctrl) {
  return OK_STATUS();
}

OT_WEAK
status_t otp_ctrl_testutils_dai_write_pre_hook(const dif_otp_ctrl_t *otp_ctrl) {
  return OK_STATUS();
}

OT_WEAK
status_t otp_ctrl_testutils_dai_write_post_hook(
    const dif_otp_ctrl_t *otp_ctrl) {
  return OK_STATUS();
}

OT_WEAK
status_t otp_ctrl_testutils_dai_read_pre_hook(const dif_otp_ctrl_t *otp_ctrl) {
  return OK_STATUS();
}

OT_WEAK
status_t otp_ctrl_testutils_dai_read_post_hook(const dif_otp_ctrl_t *otp_ctrl) {
  return OK_STATUS();
}

OT_WEAK
status_t otp_ctrl_testutils_dai_write_pre_error_check_hook(
    const dif_otp_ctrl_t *otp_ctrl) {
  return OK_STATUS();
}

OT_WEAK
status_t otp_ctrl_testutils_dai_write_post_error_check_hook(
    const dif_otp_ctrl_t *otp_ctrl) {
  return OK_STATUS();
}
