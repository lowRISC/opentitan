// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdbool.h>
#include <stdint.h>

#include "hw/top/dt/otp_ctrl.h"
#include "hw/top/dt/rstmgr.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/dif/dif_otp_ctrl.h"
#include "sw/device/lib/dif/dif_rstmgr.h"
#include "sw/device/lib/runtime/hart.h"
#include "sw/device/lib/runtime/ibex.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/otp_ctrl_testutils.h"
#include "sw/device/lib/testing/rstmgr_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"

#include "hw/top/otp_ctrl_regs.h"

OTTF_DEFINE_TEST_CONFIG();

enum {
  kPartition = kDifOtpCtrlPartitionSecret0,
  // The zeroization marker is the last word of the partition.
  kMarkerAddress = OTP_CTRL_PARAM_SECRET0_SIZE - sizeof(uint64_t),
  // Minimum number of set bits for a 64-bit word to count as zeroized. See
  // `ZeroizationValidBound` in `otp_ctrl_top_specific_pkg.sv`.
  kZeroizationValidBound = 58,
};

static dif_otp_ctrl_t otp;
static dif_rstmgr_t rstmgr;

// Returns whether `word` is zeroized.
static bool is_zeroized(uint64_t word) {
  return bitfield_popcount32((uint32_t)word) +
             bitfield_popcount32((uint32_t)(word >> 32)) >=
         kZeroizationValidBound;
}

// Returns whether the controller is idle.
static bool otp_is_ok(void) {
  dif_otp_ctrl_status_t status;
  CHECK_DIF_OK(dif_otp_ctrl_get_status(&otp, &status));
  return status.codes == (1 << kDifOtpCtrlStatusCodeDaiIdle);
}

// Zeroize a 64-bit word at `address`.
static void zeroize_word(uint32_t address) {
  CHECK_DIF_OK(dif_otp_ctrl_dai_zeroize(&otp, kPartition, address));
  CHECK_STATUS_OK(otp_ctrl_testutils_wait_for_dai(&otp));
  CHECK(otp_is_ok());

  uint32_t set_bits;
  CHECK_DIF_OK(dif_otp_ctrl_dai_read32_end(&otp, &set_bits));
  CHECK(set_bits >= kZeroizationValidBound, "Address 0x%x: only %d bits set",
        address, set_bits);
}

// Zeroize the entire `SECRET0` partition.
static void zeroize_partition(void) {
  uint64_t marker;
  CHECK_STATUS_OK(
      otp_ctrl_testutils_dai_read64(&otp, kPartition, kMarkerAddress, &marker));
  CHECK(marker == 0, "The partition is already zeroized");

  // Zeroizing must succeed directly after a `DIGEST` command (see #32342). The
  // digest itself is rejected if the partition is already locked.
  CHECK_DIF_OK(dif_otp_ctrl_dai_digest(&otp, kPartition, /*digest=*/0));
  CHECK_STATUS_OK(otp_ctrl_testutils_wait_for_dai(&otp));

  // Zeroize the marker first.
  zeroize_word(kMarkerAddress);
  for (uint32_t addr = 0; addr < kMarkerAddress; addr += sizeof(uint64_t)) {
    zeroize_word(addr);
  }

  // Triggering a consistency check would fail under normal circumstances but
  // since the partition was zeroized, the check must not run.
  CHECK_DIF_OK(dif_otp_ctrl_check_consistency(&otp));
  IBEX_SPIN_FOR(otp_is_ok(), 100000);
}

// Check whether the digest and marker are zeroized and the partition is locked.
static void check_partition_zeroized(void) {
  CHECK(otp_is_ok());

  uint64_t marker, digest;
  CHECK_STATUS_OK(
      otp_ctrl_testutils_dai_read64(&otp, kPartition, kMarkerAddress, &marker));
  CHECK(is_zeroized(marker));
  CHECK_DIF_OK(dif_otp_ctrl_get_digest(&otp, kPartition, &digest));
  CHECK(is_zeroized(digest));

  // The non-zero digest write-locks the partition.
  CHECK_DIF_OK(dif_otp_ctrl_dai_program64(&otp, kPartition, /*address=*/0,
                                          /*value=*/UINT64_MAX));
  CHECK_STATUS_OK(otp_ctrl_testutils_wait_for_dai(&otp));
  dif_otp_ctrl_status_t status;
  CHECK_DIF_OK(dif_otp_ctrl_get_status(&otp, &status));
  CHECK(status.causes[kDifOtpCtrlPartitionDaiError] ==
        kDifOtpCtrlErrorLockedAccess);
}

/**
 * Rudimentary functest that zeroizes the `SECRET0` partition, then resets
 * the devices and checks whether the `otp_ctrl` recognizes the partition as
 * zeroized.
 */
bool test_main(void) {
  CHECK_DIF_OK(dif_otp_ctrl_init_from_dt(kDtOtpCtrl, &otp));
  CHECK_DIF_OK(dif_rstmgr_init_from_dt(kDtRstmgr, &rstmgr));

  const dif_rstmgr_reset_info_bitfield_t reset_info =
      rstmgr_testutils_reason_get();
  if (reset_info == kDifRstmgrResetInfoPor) {
    LOG_INFO("Zeroizing the SECRET0 partition.");
    zeroize_partition();

    rstmgr_testutils_reason_clear();
    CHECK_DIF_OK(dif_rstmgr_software_device_reset(&rstmgr));
    wait_for_interrupt();

    // Should never reach this.
    return false;
  }

  CHECK(reset_info == kDifRstmgrResetInfoSw, "Unexpected reset reason: %08x",
        reset_info);

  LOG_INFO("Checking the zeroized SECRET0 partition.");
  check_partition_zeroized();
  return true;
}
