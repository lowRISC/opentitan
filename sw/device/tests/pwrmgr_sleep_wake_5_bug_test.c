// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/runtime/irq.h"
#include "sw/device/lib/testing/ret_sram_testutils.h"
#include "sw/device/lib/testing/rstmgr_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/tests/pwrmgr_sleep_all_wake_ups_impl.h"

#include "hw/top/pwrmgr_regs.h"  // Generated.

// The sensor event raises a recoverable alert that the test checks and clears.
OTTF_DEFINE_TEST_CONFIG(.ignore_alerts = true);

// This sensor wake request was source 5 on the original Earl Grey.
enum { kSensorWake = PWRMGR_PARAM_SENSOR_CTRL_WKUP_REQ_IDX };

bool test_main(void) {
  irq_global_ctrl(true);
  irq_external_ctrl(true);
  init_units();
  ret_sram_testutils_init();

  uint32_t reset_reason = rstmgr_testutils_reason_get();
  if (reset_reason == kDifRstmgrResetInfoLowPowerExit) {
    uint32_t normal_sleep_done;
    CHECK_STATUS_OK(
        ret_sram_testutils_counter_get(kCounterCases, &normal_sleep_done));
    CHECK(normal_sleep_done == 1, "Normal sleep did not finish");
    check_wakeup_reason(kSensorWake);
    clear_wakeup(kSensorWake);
    return true;
  }

  CHECK(reset_reason == kDifRstmgrResetInfoPor, "Unexpected reset 0x%x",
        reset_reason);
  CHECK_STATUS_OK(ret_sram_testutils_counter_clear(kCounterCases));
  rstmgr_testutils_reason_clear();

  CHECK(execute_test(kSensorWake, /*deep_sleep=*/false));
  check_wakeup_reason(kSensorWake);
  clear_wakeup(kSensorWake);
  CHECK_STATUS_OK(ret_sram_testutils_counter_increment(kCounterCases));

  // Deep sleep resumes at the reset vector.
  CHECK(!execute_test(kSensorWake, /*deep_sleep=*/true),
        "Deep sleep returned without a reset");
  return false;
}
