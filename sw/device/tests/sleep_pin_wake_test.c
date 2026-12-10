// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/dif/dif_pinmux.h"
#include "sw/device/lib/dif/dif_pwrmgr.h"
#include "sw/device/lib/dif/dif_rv_plic.h"
#include "sw/device/lib/runtime/irq.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/nvm_testutils.h"
#include "sw/device/lib/testing/pwrmgr_testutils.h"
#include "sw/device/lib/testing/rand_testutils.h"
#include "sw/device/lib/testing/rv_plic_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/lib/testing/test_framework/ottf_utils.h"

#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"
// Below includes are generated during compile time.
#include "hw/top/pinmux_regs.h"

/* We need control flow for the ujson messages exchanged
 * with the host in OTTF_WAIT_FOR on real devices. */
OTTF_DEFINE_TEST_CONFIG(.enable_uart_flow_control = true);

static const dt_pwrmgr_t kPwrmgrDt = 0;
static_assert(kDtPwrmgrCount == 1, "this library expects exactly one pwrmgr");
static const dt_pinmux_t kPinmuxDt = 0;
static_assert(kDtPinmuxCount == 1, "this library expects exactly one pinmux");
static const dt_rv_plic_t kRvPlicDt = 0;
static_assert(kDtRvPlicCount == 1, "this library expects exactly one rv_plic");
// PLIC structures
static dif_pwrmgr_t pwrmgr;
static dif_pinmux_t pinmux;
static dif_rv_plic_t plic;

enum {
  kPlicTarget = 0,
};

// kWakeupPads lists the pads that the wakeup detectors can sample and the TB
// can control. SPI_DEV_CS_L could be sampled as well, but the SPI agent drives
// it so we must exclude it. See top's hjson which pads are wakeup capable.
static const struct {
  dif_pinmux_pad_kind_t kind;
  dif_pinmux_index_t pad;
} kWakeupPads[] = {
    {kDifPinmuxPadKindMio, kTopEarlgreyMuxedPadsIoa2},
    {kDifPinmuxPadKindMio, kTopEarlgreyMuxedPadsIoa3},
    {kDifPinmuxPadKindMio, kTopEarlgreyMuxedPadsIoa7},
    {kDifPinmuxPadKindMio, kTopEarlgreyMuxedPadsIoa8},
    {kDifPinmuxPadKindMio, kTopEarlgreyMuxedPadsIob6},
    {kDifPinmuxPadKindMio, kTopEarlgreyMuxedPadsIoc3},
    {kDifPinmuxPadKindMio, kTopEarlgreyMuxedPadsIoc7},
    {kDifPinmuxPadKindMio, kTopEarlgreyMuxedPadsIoc12},
    {kDifPinmuxPadKindMio, kTopEarlgreyMuxedPadsIor0},
    {kDifPinmuxPadKindMio, kTopEarlgreyMuxedPadsIor2},
    {kDifPinmuxPadKindMio, kTopEarlgreyMuxedPadsIor11},
    {kDifPinmuxPadKindDio, kTopEarlgreyDirectPadsUsbdevUsbDp},
    {kDifPinmuxPadKindDio, kTopEarlgreyDirectPadsUsbdevUsbDn},
};

// Preserve wakeup_detector_selected over multiple resets
OT_SET_BSS_SECTION(".non_volatile_scratch", uint32_t wakeup_detector_idx;)

OTTF_BACKDOOR_VAR
int8_t sival_mio_pad = -1;  // -1 means not assigned yet.
OTTF_BACKDOOR_VAR
int8_t sival_wakeup_detector_idx = -1;  // -1 means not assigned yet.
OTTF_BACKDOOR_VAR
bool sival_ready_to_sleep = false;

/**
 * External interrupt handler.
 */
bool ottf_handle_irq(ottf_trapframe_t *exc_info, dt_instance_id_t devid,
                     dif_rv_plic_irq_id_t irq_id) {
  if (devid == dt_pwrmgr_instance_id(kPwrmgrDt) &&
      irq_id == dt_pwrmgr_irq_to_plic_id(kPwrmgrDt, kDtPwrmgrIrqWakeup)) {
    CHECK_DIF_OK(dif_pwrmgr_irq_acknowledge(&pwrmgr, kDtPwrmgrIrqWakeup));
    return true;
  } else {
    return false;
  }
}

bool test_main(void) {
  dif_pinmux_wakeup_config_t wakeup_cfg;

  // Default Deep Power Down
  dif_pwrmgr_domain_config_t pwrmgr_domain_cfg = 0;

  // Enable global and external IRQ at Ibex.
  irq_global_ctrl(true);
  irq_external_ctrl(true);

  // Initialize power manager
  CHECK_DIF_OK(dif_pwrmgr_init_from_dt(kPwrmgrDt, &pwrmgr));
  CHECK_DIF_OK(dif_rv_plic_init_from_dt(kRvPlicDt, &plic));
  CHECK_DIF_OK(dif_pinmux_init_from_dt(kPinmuxDt, &pinmux));

  // Wakeup source for pinmux.
  dif_pwrmgr_request_sources_t wakeup_sources;
  CHECK_DIF_OK(dif_pwrmgr_find_request_source(
      &pwrmgr, kDifPwrmgrReqTypeWakeup, dt_pinmux_instance_id(kPinmuxDt),
      kDtPinmuxWakeupPinWkupReq, &wakeup_sources));

  if (kDeviceType == kDeviceSimDV) {
    // Enable access to NVM for storing info across resets.
    CHECK_STATUS_OK(
        nvm_testutils_default_region_setup(kPageReadWrite, kPageRawCfg));
  }

  // Randomly pick one of the wakeup detectors
  // only after the first boot.
  dif_pinmux_index_t wakeup_detector_selected = 0;

  if (UNWRAP(pwrmgr_testutils_is_wakeup_reason(&pwrmgr, 0)) == true) {
    LOG_INFO("Test in POR phase");

    // After randomly generated wake detector index,
    // store to non volatile area to preserve from the reset event.
    wakeup_detector_selected =
        rand_testutils_gen32_range(0, PINMUX_PARAM_N_WKUP_DETECT - 1);
    if (kDeviceType == kDeviceSimDV) {
      CHECK(nvm_ctrl_data_write(
                (uint32_t)(&wakeup_detector_idx) - NVM_DATA_BASE_ADDR, 1,
                &wakeup_detector_selected) == kErrorOk);
    }
    LOG_INFO("detector %d is selected", wakeup_detector_selected);
    // TODO(lowrisc/opentitan#15889): The weak pull on IOC3 needs to be
    // disabled for this test. Remove this later.
    dif_pinmux_pad_attr_t out_attr;
    dif_pinmux_pad_attr_t in_attr = {0};
    CHECK_DIF_OK(dif_pinmux_pad_write_attrs(&pinmux, kTopEarlgreyMuxedPadsIoc3,
                                            kDifPinmuxPadKindMio, in_attr,
                                            &out_attr));

    // This print is placed here on purpose.
    // sv sequence is waiting for this print log followed by
    // Pad Section. So do not put any other print between
    // this LOG_INFO and LOG_INFO("Pad Selection");
    LOG_INFO("pinmux_init end");
    // Random choose low power or deep powerdown
    uint32_t deep_powerdown_en = rand_testutils_gen32_range(0, 1);

    // Prepare which PAD SW want to select. In SiVal we only test the MIO pads,
    // as the DIO ones are generally not testable with our setup.
    dif_pinmux_pad_kind_t mio0_dio1 = kDifPinmuxPadKindMio;
    dif_pinmux_index_t pad = 0;

    // Enable AonWakeup Interrupt if normal sleep
    if (deep_powerdown_en == 0) {
      // Enable all the AON interrupts used in this test.
      dif_rv_plic_irq_id_t irq_id =
          dt_pwrmgr_irq_to_plic_id(kPwrmgrDt, kDtPwrmgrIrqWakeup);
      rv_plic_testutils_irq_range_enable(&plic, kPlicTarget, irq_id, irq_id);
      // Enable pwrmgr interrupt
      CHECK_DIF_OK(dif_pwrmgr_irq_set_enabled(&pwrmgr, 0, kDifToggleEnabled));
    }

    if (kDeviceType == kDeviceSimDV) {
      uint32_t idx = rand_testutils_gen32_range(0, ARRAYSIZE(kWakeupPads) - 1);
      mio0_dio1 = kWakeupPads[idx].kind;
      pad = kWakeupPads[idx].pad;
    } else {
      OTTF_WAIT_FOR(sival_mio_pad != -1, 1000000);
      pad = (dif_pinmux_index_t)sival_mio_pad;
    }

    LOG_INFO("Pad Selection: %d / %d", mio0_dio1, pad);

    if (mio0_dio1 == kDifPinmuxPadKindMio) {
      // TODO: Check if the PAD is locked (kDifPinmuxLockTargetOutsel), then
      // skip if locked.
      // Turn off Pinmux output selection
      CHECK_DIF_OK(dif_pinmux_output_select(
          &pinmux, pad, kTopEarlgreyPinmuxOutselConstantHighZ));
    }

    wakeup_cfg.mode = kDifPinmuxWakeupModePositiveEdge;
    wakeup_cfg.signal_filter = false;
    wakeup_cfg.pad_type = mio0_dio1;
    // The MIO pad selects 0 and 1 are the constants 0 and 1.
    wakeup_cfg.pad_select = mio0_dio1 == kDifPinmuxPadKindMio ? pad + 2 : pad;

    // TODO: A better test would be to program ALL wakeup detectors with
    // randomly chosen pin wakeup sources and prove the right wakeup source
    // woke up the chip from sleep.
    CHECK_DIF_OK(dif_pinmux_wakeup_detector_enable(
        &pinmux, wakeup_detector_selected, wakeup_cfg));

    if (deep_powerdown_en == 0) {
      CHECK_DIF_OK(dif_pwrmgr_get_domain_config(&pwrmgr, &pwrmgr_domain_cfg));
      pwrmgr_domain_cfg |= kDifPwrmgrDomainOptionMainPowerInLowPower;
    }

    if (kDeviceType != kDeviceSimDV) {
      OTTF_WAIT_FOR(sival_ready_to_sleep != 0, 1000000);
    }

    // Enter low power
    CHECK_STATUS_OK(pwrmgr_testutils_enable_low_power(&pwrmgr, wakeup_sources,
                                                      pwrmgr_domain_cfg));

    LOG_INFO("Entering low power mode.");
    wait_for_interrupt();
  }

  if (UNWRAP(pwrmgr_testutils_is_wakeup_reason(&pwrmgr, wakeup_sources))) {
    LOG_INFO("Test in post-sleep pin wakeup phase");
    uint32_t wakeup_cause;
    CHECK_DIF_OK(dif_pinmux_wakeup_cause_get(&pinmux, &wakeup_cause));
    // Get the wakeup dectector index from stored variable.
    if (kDeviceType == kDeviceSimDV) {
      wakeup_detector_selected = wakeup_detector_idx;
    } else {
      OTTF_WAIT_FOR(sival_wakeup_detector_idx != -1, 1000000);
      wakeup_detector_selected = (uint32_t)sival_wakeup_detector_idx;
    }

    LOG_INFO("wakeup_cause: %x %d %d", wakeup_cause,
             1 << wakeup_detector_selected, wakeup_detector_selected);
    CHECK(wakeup_cause == 1 << wakeup_detector_selected);
    CHECK_DIF_OK(
        dif_pinmux_wakeup_detector_disable(&pinmux, wakeup_detector_selected));
    return true;

  } else {
    // Other wakeup. This is a failure.
    dif_pwrmgr_wakeup_reason_t wakeup_reason;
    CHECK_DIF_OK(dif_pwrmgr_wakeup_reason_get(&pwrmgr, &wakeup_reason));
    LOG_ERROR("Unexpected wakeup detected: type = %d, request_source = %d",
              wakeup_reason.types, wakeup_reason.request_sources);
    return false;
  }

  return false;
}

#undef NUM_LOCKED_MIO
