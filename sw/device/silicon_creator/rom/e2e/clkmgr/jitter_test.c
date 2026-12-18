// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

#include "hw/top/dt/aon_timer.h"
#include "hw/top/dt/clkmgr.h"
#include "hw/top/dt/pwrmgr.h"
#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/base/status.h"
#include "sw/device/lib/dif/dif_aon_timer.h"
#include "sw/device/lib/dif/dif_base.h"
#include "sw/device/lib/dif/dif_clkmgr.h"
#include "sw/device/lib/dif/dif_pwrmgr.h"
#include "sw/device/lib/dif/dif_rstmgr.h"
#include "sw/device/lib/runtime/hart.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/aon_timer_testutils.h"
#include "sw/device/lib/testing/pwrmgr_testutils.h"
#include "sw/device/lib/testing/rstmgr_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"

#include "hw/top/clkmgr_regs.h"  // Generated.

OTTF_DEFINE_TEST_CONFIG(.clear_reset_reason = true);

static const dt_clkmgr_t kClkmgrDt = (dt_clkmgr_t)0;
static_assert(kDtClkmgrCount >= 1, "this test expects a clkmgr");
static const dt_pwrmgr_t kPwrmgrDt = (dt_pwrmgr_t)0;
static_assert(kDtPwrmgrCount == 1, "this test expects a pwrmgr");
static const dt_aon_timer_t kAonTimerDt = (dt_aon_timer_t)0;
static_assert(kDtAonTimerCount == 1, "this test expects an aon_timer");

#if defined(TEST_JITTER_DISABLED)
static const dif_toggle_t kExpectedJitterState = kDifToggleDisabled;
#elif defined(TEST_JITTER_ENABLED)
static const dif_toggle_t kExpectedJitterState = kDifToggleEnabled;
#else
#error "no jitter test variant is defined"
#endif

bool test_main(void) {
  dif_clkmgr_t clkmgr;
  dif_pwrmgr_t pwrmgr;
  dif_aon_timer_t aon_timer;

  CHECK_DIF_OK(dif_clkmgr_init_from_dt(kClkmgrDt, &clkmgr));
  CHECK_DIF_OK(dif_pwrmgr_init_from_dt(kPwrmgrDt, &pwrmgr));
  CHECK_DIF_OK(dif_aon_timer_init_from_dt(kAonTimerDt, &aon_timer));

  dif_pwrmgr_request_sources_t wakeup_sources;
  CHECK_DIF_OK(dif_pwrmgr_find_request_source(
      &pwrmgr, kDifPwrmgrReqTypeWakeup, dt_aon_timer_instance_id(kAonTimerDt),
      kDtAonTimerWakeupWkupReq, &wakeup_sources));

  dif_rstmgr_reset_info_bitfield_t reset_reasons =
      rstmgr_testutils_reason_get();
  dif_toggle_t opposite_state =
      dif_bool_to_toggle(!dif_toggle_to_bool(kExpectedJitterState));
  dif_toggle_t state = opposite_state;
  bool locked = true;

  if (UNWRAP(pwrmgr_testutils_is_wakeup_reason(&pwrmgr, 0))) {
    LOG_INFO("POR boot (reset_reasons=0x%x)", reset_reasons);
    CHECK((reset_reasons & kDifRstmgrResetInfoPor) != 0,
          "Expected POR reset reason, got 0x%x", reset_reasons);

    // Check JITTER_ENABLE matches OTP (hardware reset to disabled when ROM
    // skips the write, or rewritten by ROM when CREATOR_SW_CFG_AST_INIT_EN is
    // enabled in STD_OTP_OVERLAYS) and JITTER_REGWEN is unlocked.
    CHECK_DIF_OK(dif_clkmgr_jitter_get_enabled(&clkmgr, &state));
    CHECK(state == kExpectedJitterState,
          "POR jitter state mismatch: want %d, got %d", kExpectedJitterState,
          state);
    CHECK_DIF_OK(dif_clkmgr_jitter_enable_is_locked(&clkmgr, &locked));
    CHECK(!locked, "Expected JITTER_REGWEN unlocked after POR");

    // Flip JITTER_ENABLE to the opposite state and lock JITTER_REGWEN before
    // deep sleep. Deep sleep resets the primary clkmgr partition, so on wakeup
    // JITTER_REGWEN must be unlocked again and JITTER_ENABLE must match OTP
    // (hardware reset when disabled, or rewritten by ROM without colliding with
    // the pre-sleep lock when enabled).
    CHECK_DIF_OK(dif_clkmgr_jitter_set_enabled(&clkmgr, opposite_state));
    CHECK_DIF_OK(dif_clkmgr_jitter_get_enabled(&clkmgr, &state));
    CHECK(state == opposite_state,
          "Failed to flip JITTER_ENABLE before deep sleep: want %d, got %d",
          opposite_state, state);

    CHECK_DIF_OK(dif_clkmgr_lock_jitter_enable(&clkmgr));
    CHECK_DIF_OK(dif_clkmgr_jitter_enable_is_locked(&clkmgr, &locked));
    CHECK(locked, "Expected JITTER_REGWEN locked before deep sleep");
    CHECK(dif_clkmgr_jitter_set_enabled(&clkmgr, kExpectedJitterState) ==
          kDifLocked);

    // Bypass the DIF to verify hardware actually blocks writes while locked.
    multi_bit_bool_t expected_mubi = kExpectedJitterState == kDifToggleEnabled
                                         ? kMultiBitBool4True
                                         : kMultiBitBool4False;
    mmio_region_write32(clkmgr.base_addr, CLKMGR_JITTER_ENABLE_REG_OFFSET,
                        expected_mubi);
    CHECK_DIF_OK(dif_clkmgr_jitter_get_enabled(&clkmgr, &state));
    CHECK(state == opposite_state,
          "Locked JITTER_REGWEN failed to block direct MMIO write");

    // Log before arming the AON wakeup timer so UART polling does not consume
    // the wakeup window before WFI.
    LOG_INFO("Entering deep sleep");
    uint64_t wakeup_threshold = kDeviceType == kDeviceSimVerilator ? 1000 : 100;
    CHECK_STATUS_OK(
        aon_timer_testutils_wakeup_config(&aon_timer, wakeup_threshold));
    CHECK_STATUS_OK(pwrmgr_testutils_enable_low_power(
        &pwrmgr, wakeup_sources, kDifPwrmgrDomainOptionUsbClockInActivePower));

    wait_for_interrupt();
    CHECK(false, "Should have entered deep sleep");
  } else if (UNWRAP(
                 pwrmgr_testutils_is_wakeup_reason(&pwrmgr, wakeup_sources))) {
    LOG_INFO("Deep-sleep wakeup (reset_reasons=0x%x)", reset_reasons);
    CHECK((reset_reasons & kDifRstmgrResetInfoLowPowerExit) != 0 &&
              (reset_reasons & kDifRstmgrResetInfoPor) == 0,
          "Expected LOW_POWER_EXIT reset reason, got 0x%x", reset_reasons);

    // Verify deep sleep reset JITTER_REGWEN to unlocked and JITTER_ENABLE
    // matches OTP (hardware reset when disabled, or rewritten by ROM when
    // enabled).
    CHECK_DIF_OK(dif_clkmgr_jitter_enable_is_locked(&clkmgr, &locked));
    CHECK(!locked, "Expected JITTER_REGWEN unlocked after deep sleep");

    CHECK_DIF_OK(dif_clkmgr_jitter_get_enabled(&clkmgr, &state));
    CHECK(state == kExpectedJitterState,
          "Post-deep-sleep jitter state mismatch: want %d, got %d",
          kExpectedJitterState, state);

    // Verify JITTER_ENABLE is writable again after wakeup.
    CHECK_DIF_OK(dif_clkmgr_jitter_set_enabled(&clkmgr, opposite_state));
    CHECK_DIF_OK(dif_clkmgr_jitter_get_enabled(&clkmgr, &state));
    CHECK(state == opposite_state);
    CHECK_DIF_OK(dif_clkmgr_jitter_set_enabled(&clkmgr, kExpectedJitterState));
    CHECK_DIF_OK(dif_clkmgr_jitter_get_enabled(&clkmgr, &state));
    CHECK(state == kExpectedJitterState);

    return true;
  } else {
    dif_pwrmgr_wakeup_reason_t wakeup_reason;
    CHECK_DIF_OK(dif_pwrmgr_wakeup_reason_get(&pwrmgr, &wakeup_reason));
    LOG_ERROR("Unexpected wakeup: types=0x%x, request_sources=0x%x",
              wakeup_reason.types, wakeup_reason.request_sources);
    return false;
  }

  return false;
}
