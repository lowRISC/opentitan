// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdbool.h>
#include <stdint.h>

#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/dif/dif_aon_timer.h"
#include "sw/device/lib/dif/dif_pwrmgr.h"
#include "sw/device/lib/runtime/hart.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/pwrmgr_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/silicon_creator/lib/cert/ram_msg.h"
#include "sw/device/silicon_creator/lib/drivers/retention_sram.h"
#include "sw/device/silicon_creator/lib/drivers/rstmgr.h"

#include "aon_timer_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

OTTF_DEFINE_TEST_CONFIG();

typedef struct test_scratchpad {
  uint32_t magic;
} test_scratchpad_t;

enum {
  kWdogBase = TOP_EARLGREY_AON_TIMER_AON_BASE_ADDR,
  kExpectedWdogCtrl = 1 << AON_TIMER_WDOG_CTRL_ENABLE_BIT,
  kMinBiteThreshold = 600000,
  kMinBarkThreshold = kMinBiteThreshold + kMinBiteThreshold / 8,
  kHighBiteThreshold = 2800000,
  kHighBarkThreshold = 2600000,
  kExpectedHighBarkThreshold = kHighBiteThreshold + kHighBiteThreshold / 8,
  kWakeupTicks = 100,
  kTestScratchPadMagic = 0x57444c50,  // "WDLP" (Watchdog Low Power)
};

static void enter_deep_sleep(void) {
  dif_aon_timer_t aon_timer;
  dif_pwrmgr_t pwrmgr;
  CHECK_DIF_OK(dif_aon_timer_init(
      mmio_region_from_addr(TOP_EARLGREY_AON_TIMER_AON_BASE_ADDR), &aon_timer));
  CHECK_DIF_OK(dif_pwrmgr_init(
      mmio_region_from_addr(TOP_EARLGREY_PWRMGR_AON_BASE_ADDR), &pwrmgr));

  // `dif_aon_timer_watchdog_start` subtracts 1 when writing the registers.
  CHECK_DIF_OK(dif_aon_timer_watchdog_start(
      &aon_timer, kHighBarkThreshold + 1, kHighBiteThreshold + 1,
      /*pause_in_sleep=*/false, /*lock=*/false));

  dif_pwrmgr_domain_config_t pwrmgr_domain_cfg = 0;
  CHECK_STATUS_OK(pwrmgr_testutils_enable_low_power(
      &pwrmgr, kDifPwrmgrWakeupRequestSourceFive, pwrmgr_domain_cfg));
  CHECK_DIF_OK(dif_aon_timer_wakeup_start(&aon_timer, kWakeupTicks,
                                          /*prescaler=*/0));

  LOG_INFO("Entering deep sleep with high watchdog threshold (%u)...",
           kHighBiteThreshold);
  wait_for_interrupt();
  CHECK(false, "Unexpected wakeup without reset");
}

bool test_main(void) {
  retention_sram_t *retram = retention_sram_get();
  dice_cert_gen_msg_t *msg = &retram->creator.dice_cert_gen;
  test_scratchpad_t *scratch = (test_scratchpad_t *)retram->owner.reserved;
  uint32_t reset_reasons = retram->creator.reset_reasons;

  CHECK(!bitfield_bit32_read(reset_reasons, kRstmgrReasonWatchdog),
        "Unexpected watchdog bite reset: 0x%x", reset_reasons);

  uint32_t ctrl = abs_mmio_read32(kWdogBase + AON_TIMER_WDOG_CTRL_REG_OFFSET);
  CHECK(ctrl == kExpectedWdogCtrl, "WDOG_CTRL = 0x%x, expected 0x%x", ctrl,
        kExpectedWdogCtrl);

  uint32_t bite_threshold =
      abs_mmio_read32(kWdogBase + AON_TIMER_WDOG_BITE_THOLD_REG_OFFSET);
  uint32_t bark_threshold =
      abs_mmio_read32(kWdogBase + AON_TIMER_WDOG_BARK_THOLD_REG_OFFSET);

  if (bitfield_bit32_read(reset_reasons, kRstmgrReasonPowerOn)) {
    LOG_INFO("First boot (PowerOn): verifying OTP 350ms raised to 600k");
    CHECK(bite_threshold == kMinBiteThreshold,
          "WDOG_BITE_THOLD = %u, expected %u", bite_threshold,
          kMinBiteThreshold);
    CHECK(bark_threshold == kMinBarkThreshold,
          "WDOG_BARK_THOLD = %u, expected %u", bark_threshold,
          kMinBarkThreshold);

    scratch->magic = kTestScratchPadMagic;
    msg->hdr.type = kDiceCertGenRequest;
    msg->hdr.version = 0;
    enter_deep_sleep();
    return false;
  }

  CHECK(scratch->magic == kTestScratchPadMagic,
        "Expected magic 0x%08x from previous boot, got 0x%08x",
        kTestScratchPadMagic, scratch->magic);
  scratch->magic = 0;

  CHECK(bitfield_bit32_read(reset_reasons, kRstmgrReasonLowPowerExit),
        "Expected LowPowerExit reset reason, got: 0x%x", reset_reasons);
  LOG_INFO(
      "Second boot (LowPowerExit): verifying ML-DSA cert gen ran and high "
      "watchdog threshold was preserved");

  CHECK(msg->hdr.type == kDiceCertGenResponse,
        "Expected kDiceCertGenResponse (0x%x), got 0x%x", kDiceCertGenResponse,
        msg->hdr.type);
  CHECK(bite_threshold == kHighBiteThreshold,
        "WDOG_BITE_THOLD = %u, expected %u", bite_threshold,
        kHighBiteThreshold);
  CHECK(bark_threshold == kExpectedHighBarkThreshold,
        "WDOG_BARK_THOLD = %u, expected %u", bark_threshold,
        kExpectedHighBarkThreshold);

  return true;
}
