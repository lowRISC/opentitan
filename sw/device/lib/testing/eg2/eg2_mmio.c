// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// The capability behind an MMIO address in the EG2 framework's CHERIoT build
// (sw/device/lib/base/cheriot_mmio.h): what makes OpenTitan's DIFs, testutils
// and `abs_mmio` work in CHERIoT mode unchanged.

#include <stdbool.h>
#include <stddef.h>

#include "hw/top/top_earlgrey.h"
#include "sw/device/lib/base/cheriot_mmio.h"

#ifdef __CHERIOT__

typedef struct eg2_window {
  uint32_t base;
  uint32_t size;
} eg2_window_t;

// Every register and memory window of the chip, in the order of the first
// match.
static const eg2_window_t kWindows[] = {
    {TOP_EARLGREY_UART0_BASE_ADDR, TOP_EARLGREY_UART0_SIZE_BYTES},
    {TOP_EARLGREY_UART1_BASE_ADDR, TOP_EARLGREY_UART1_SIZE_BYTES},
    {TOP_EARLGREY_UART2_BASE_ADDR, TOP_EARLGREY_UART2_SIZE_BYTES},
    {TOP_EARLGREY_UART3_BASE_ADDR, TOP_EARLGREY_UART3_SIZE_BYTES},
    {TOP_EARLGREY_GPIO0_BASE_ADDR, TOP_EARLGREY_GPIO0_SIZE_BYTES},
    {TOP_EARLGREY_GPIO1_BASE_ADDR, TOP_EARLGREY_GPIO1_SIZE_BYTES},
    {TOP_EARLGREY_SPI_DEVICE_BASE_ADDR, TOP_EARLGREY_SPI_DEVICE_SIZE_BYTES},
    {TOP_EARLGREY_I2C0_BASE_ADDR, TOP_EARLGREY_I2C0_SIZE_BYTES},
    {TOP_EARLGREY_I2C1_BASE_ADDR, TOP_EARLGREY_I2C1_SIZE_BYTES},
    {TOP_EARLGREY_I2C2_BASE_ADDR, TOP_EARLGREY_I2C2_SIZE_BYTES},
    {TOP_EARLGREY_I3C0_BASE_ADDR, TOP_EARLGREY_I3C0_SIZE_BYTES},
    {TOP_EARLGREY_I3C1_BASE_ADDR, TOP_EARLGREY_I3C1_SIZE_BYTES},
    {TOP_EARLGREY_RV_TIMER_BASE_ADDR, TOP_EARLGREY_RV_TIMER_SIZE_BYTES},
    {TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR,
     TOP_EARLGREY_OTP_CTRL_CORE_SIZE_BYTES},
    {TOP_EARLGREY_LC_CTRL_REGS_BASE_ADDR, TOP_EARLGREY_LC_CTRL_REGS_SIZE_BYTES},
    {TOP_EARLGREY_ALERT_HANDLER_BASE_ADDR,
     TOP_EARLGREY_ALERT_HANDLER_SIZE_BYTES},
    {TOP_EARLGREY_SPI_HOST0_BASE_ADDR, TOP_EARLGREY_SPI_HOST0_SIZE_BYTES},
    {TOP_EARLGREY_SPI_HOST1_BASE_ADDR, TOP_EARLGREY_SPI_HOST1_SIZE_BYTES},
    {TOP_EARLGREY_USBDEV_BASE_ADDR, TOP_EARLGREY_USBDEV_SIZE_BYTES},
    {TOP_EARLGREY_PWRMGR_BASE_ADDR, TOP_EARLGREY_PWRMGR_SIZE_BYTES},
    {TOP_EARLGREY_RSTMGR_BASE_ADDR, TOP_EARLGREY_RSTMGR_SIZE_BYTES},
    {TOP_EARLGREY_CLKMGR_BASE_ADDR, TOP_EARLGREY_CLKMGR_SIZE_BYTES},
    {TOP_EARLGREY_SYSRST_CTRL_BASE_ADDR, TOP_EARLGREY_SYSRST_CTRL_SIZE_BYTES},
    {TOP_EARLGREY_ADC_CTRL_BASE_ADDR, TOP_EARLGREY_ADC_CTRL_SIZE_BYTES},
    {TOP_EARLGREY_PINMUX_BASE_ADDR, TOP_EARLGREY_PINMUX_SIZE_BYTES},
    {TOP_EARLGREY_AON_TIMER_BASE_ADDR, TOP_EARLGREY_AON_TIMER_SIZE_BYTES},
    {TOP_EARLGREY_AST_BASE_ADDR, TOP_EARLGREY_AST_SIZE_BYTES},
    {TOP_EARLGREY_SENSOR_CTRL_BASE_ADDR, TOP_EARLGREY_SENSOR_CTRL_SIZE_BYTES},
    {TOP_EARLGREY_SRAM_CTRL_RET_REGS_BASE_ADDR,
     TOP_EARLGREY_SRAM_CTRL_RET_REGS_SIZE_BYTES},
    {TOP_EARLGREY_SRAM_CTRL_RET_RAM_BASE_ADDR,
     TOP_EARLGREY_SRAM_CTRL_RET_RAM_SIZE_BYTES},
    {TOP_EARLGREY_RRAM_CTRL_CORE_BASE_ADDR,
     TOP_EARLGREY_RRAM_CTRL_CORE_SIZE_BYTES},
    {TOP_EARLGREY_RRAM_CTRL_HOST_BASE_ADDR,
     TOP_EARLGREY_RRAM_CTRL_HOST_SIZE_BYTES},
    {TOP_EARLGREY_RRAM_MACRO_PRIM_BASE_ADDR,
     TOP_EARLGREY_RRAM_MACRO_PRIM_SIZE_BYTES},
    {TOP_EARLGREY_RV_DM_MEM_BASE_ADDR, TOP_EARLGREY_RV_DM_MEM_SIZE_BYTES},
    {TOP_EARLGREY_RV_DM_REGS_BASE_ADDR, TOP_EARLGREY_RV_DM_REGS_SIZE_BYTES},
    {TOP_EARLGREY_RV_PLIC_BASE_ADDR, TOP_EARLGREY_RV_PLIC_SIZE_BYTES},
    {TOP_EARLGREY_AES_BASE_ADDR, TOP_EARLGREY_AES_SIZE_BYTES},
    {TOP_EARLGREY_HMAC_BASE_ADDR, TOP_EARLGREY_HMAC_SIZE_BYTES},
    {TOP_EARLGREY_KMAC_BASE_ADDR, TOP_EARLGREY_KMAC_SIZE_BYTES},
    {TOP_EARLGREY_OTBN_BASE_ADDR, TOP_EARLGREY_OTBN_SIZE_BYTES},
    {TOP_EARLGREY_KEYMGR_DPE_BASE_ADDR, TOP_EARLGREY_KEYMGR_DPE_SIZE_BYTES},
    {TOP_EARLGREY_CSRNG_BASE_ADDR, TOP_EARLGREY_CSRNG_SIZE_BYTES},
    {TOP_EARLGREY_ENTROPY_SRC_BASE_ADDR, TOP_EARLGREY_ENTROPY_SRC_SIZE_BYTES},
    {TOP_EARLGREY_EDN0_BASE_ADDR, TOP_EARLGREY_EDN0_SIZE_BYTES},
    {TOP_EARLGREY_EDN1_BASE_ADDR, TOP_EARLGREY_EDN1_SIZE_BYTES},
    {TOP_EARLGREY_SRAM_CTRL_MAIN_REGS_BASE_ADDR,
     TOP_EARLGREY_SRAM_CTRL_MAIN_REGS_SIZE_BYTES},
    {TOP_EARLGREY_SRAM_CTRL_MAIN_RAM_BASE_ADDR,
     TOP_EARLGREY_SRAM_CTRL_MAIN_RAM_SIZE_BYTES},
    {TOP_EARLGREY_SRAM_CTRL_SEC_REGS_BASE_ADDR,
     TOP_EARLGREY_SRAM_CTRL_SEC_REGS_SIZE_BYTES},
    {TOP_EARLGREY_SRAM_CTRL_SEC_RAM_BASE_ADDR,
     TOP_EARLGREY_SRAM_CTRL_SEC_RAM_SIZE_BYTES},
    {TOP_EARLGREY_ROM_CTRL_ROM_BASE_ADDR, TOP_EARLGREY_ROM_CTRL_ROM_SIZE_BYTES},
    {TOP_EARLGREY_ROM_CTRL_REGS_BASE_ADDR,
     TOP_EARLGREY_ROM_CTRL_REGS_SIZE_BYTES},
    {TOP_EARLGREY_RV_CORE_IBEX_CFG_BASE_ADDR,
     TOP_EARLGREY_RV_CORE_IBEX_CFG_SIZE_BYTES},
    {TOP_EARLGREY_CHERIOT_MEM_SYS_REGS_BASE_ADDR,
     TOP_EARLGREY_CHERIOT_MEM_SYS_REGS_SIZE_BYTES},
    {TOP_EARLGREY_CHERIOT_MEM_SYS_REVBM_BASE_ADDR,
     TOP_EARLGREY_CHERIOT_MEM_SYS_REVBM_SIZE_BYTES},
    {TOP_EARLGREY_SRAM_CTRL_META_REGS_BASE_ADDR,
     TOP_EARLGREY_SRAM_CTRL_META_REGS_SIZE_BYTES},
    {TOP_EARLGREY_SRAM_CTRL_META_RAM_BASE_ADDR,
     TOP_EARLGREY_SRAM_CTRL_META_RAM_SIZE_BYTES},
};

// Keep separate hints for interleaved peripherals. A single previous-window
// hint thrashes when cryptolib alternates AES with the Ibex random-number
// register. The address selects a slot, not an authority: every hit still
// checks the full window bounds. Collisions or an intervening interrupt only
// cost a table search. Four slots also collide AES with EDN1 and Ibex RND with
// EDN0 during cryptolib's health checks. Sixteen byte-sized indices keep these
// devices separate without growing the cache's 16-byte footprint on RV32
// CHERIoT.
enum { kWindowCacheSize = 16 };
_Static_assert(sizeof(kWindows) / sizeof(kWindows[0]) <= UINT8_MAX + 1u,
               "window indices must fit in the byte-sized cache");
static uint8_t cached_window[kWindowCacheSize];
// Eligibility depends only on the immutable map. Calculate it once per window:
// 0 = unknown, 1 = cacheable, 2 = overlaps an earlier entry.
static uint8_t window_cacheable[sizeof(kWindows) / sizeof(kWindows[0])];

volatile void *ot_cheriot_mmio_cap(uintptr_t address) {
  const size_t addr = (size_t)address;
  const size_t n = sizeof(kWindows) / sizeof(kWindows[0]);
  const size_t slot = (addr >> 16) & (kWindowCacheSize - 1);
  const eg2_window_t *w = &kWindows[cached_window[slot]];
  if (addr - w->base >= w->size) {
    size_t i;
    for (i = 0; i < n; ++i) {
      w = &kWindows[i];
      if (addr - w->base < w->size) {
        break;
      }
    }
    if (i == n) {
      // In no window: untagged, even if the argument carried a capability, so
      // any access through it traps.
      return (volatile void *)__builtin_cheri_tag_clear((void *)address);
    }
    // Preserve the table's first-match selection even for overlapping windows
    // (the revocation bitmap aliases part of the metadata SRAM). A wider,
    // later entry must not become a hit over an earlier entry on the next call.
    if (window_cacheable[i] == 0) {
      bool cacheable = true;
      for (size_t j = 0; j < i; ++j) {
        const eg2_window_t *prior = &kWindows[j];
        if (w->base - prior->base < prior->size ||
            prior->base - w->base < w->size) {
          cacheable = false;
          break;
        }
      }
      window_cacheable[i] = cacheable ? 1 : 2;
    }
    if (window_cacheable[i] == 1) {
      cached_window[slot] = (uint8_t)i;
    }
  }
  // The memory root stays in MTDC for the whole test. Keep exact window bounds;
  // if they are not representable, the tag is cleared and an access traps.
  void *root;
  __asm__ volatile("cspecialr %0, mtdc" : "=C"(root));
  void *cap = __builtin_cheri_address_set(root, w->base);
  cap = __builtin_cheri_bounds_set_exact(cap, w->size);
  return (volatile void *)__builtin_cheri_address_set(cap, addr);
}

#endif  // __CHERIOT__
