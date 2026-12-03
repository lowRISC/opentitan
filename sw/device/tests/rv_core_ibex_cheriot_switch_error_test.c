// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/base/mmio.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/runtime/irq.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/lib/testing/test_framework/ottf_utils.h"

#include "hw/top/rv_core_ibex_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

// Locks an invalid CHERIoT mode selection. The testbench checks that Ibex
// reports a fatal core error and stops (chip_sw_cheriot_switch_error_vseq.sv).

// The fatal alerts are expected, so leave the alert handler unconfigured.
OTTF_DEFINE_TEST_CONFIG(.ignore_alerts = true);

// Values for CHERIOT_ENA and CHERIOT_ENA_BAR, overwritten by the testbench.
OTTF_BACKDOOR_VAR_DV uint8_t cheriot_ena_dv = kMultiBitBool4True;
OTTF_BACKDOOR_VAR_DV uint8_t cheriot_ena_bar_dv = kMultiBitBool4True;

enum {
  // Loop iterations after the lock, which cover the instructions in flight.
  kSpinCount = 100,
};

static volatile uint32_t spin_count;

bool test_main(void) {
  mmio_region_t ibex =
      mmio_region_from_addr(TOP_EARLGREY_RV_CORE_IBEX_CFG_BASE_ADDR);

  CHECK(mmio_region_read32(ibex, RV_CORE_IBEX_CHERIOT_ENA_REGWEN_REG_OFFSET) ==
        1);
  mmio_region_write32(ibex, RV_CORE_IBEX_CHERIOT_ENA_REG_OFFSET,
                      cheriot_ena_dv);
  mmio_region_write32(ibex, RV_CORE_IBEX_CHERIOT_ENA_BAR_REG_OFFSET,
                      cheriot_ena_bar_dv);
  CHECK(mmio_region_read32(ibex, RV_CORE_IBEX_CHERIOT_ENA_REG_OFFSET) ==
        cheriot_ena_dv);
  CHECK(mmio_region_read32(ibex, RV_CORE_IBEX_CHERIOT_ENA_BAR_REG_OFFSET) ==
        cheriot_ena_bar_dv);

  LOG_INFO("Locking an invalid mode selection");
  irq_global_ctrl(false);
  mmio_region_write32(ibex, RV_CORE_IBEX_CHERIOT_LOCK_REG_OFFSET,
                      kMultiBitBool4True);

  // Fetch stops a few cycles after the lock, so this loop must not finish.
  for (spin_count = 0; spin_count < kSpinCount; ++spin_count) {
  }
  LOG_ERROR("Ibex still runs after the switch error");
  return false;
}
