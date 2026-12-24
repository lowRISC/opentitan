// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/testing/eg2/eg2_dev.h"

#include "hw/top/top_earlgrey.h"

// A device's primary register window. Names are held, not pointed to: in
// CHERIoT a pointer table is a table of capabilities, which the linker puts in
// .data, and every CHERIoT image must keep .data within 0x1000 bytes. A char
// array has no capabilities and stays in .rodata.
typedef struct eg2_dev_window {
  uint32_t base;
  uint32_t size;
  char name[24];
} eg2_dev_window_t;

// Instances without an entry have size 0, so any access to them traps.
static const eg2_dev_window_t kWindows[kDtInstanceIdCount] = {
    [kDtInstanceIdUart0] = {TOP_EARLGREY_UART0_BASE_ADDR,
                            TOP_EARLGREY_UART0_SIZE_BYTES, "uart0"},
    [kDtInstanceIdUart1] = {TOP_EARLGREY_UART1_BASE_ADDR,
                            TOP_EARLGREY_UART1_SIZE_BYTES, "uart1"},
    [kDtInstanceIdUart2] = {TOP_EARLGREY_UART2_BASE_ADDR,
                            TOP_EARLGREY_UART2_SIZE_BYTES, "uart2"},
    [kDtInstanceIdUart3] = {TOP_EARLGREY_UART3_BASE_ADDR,
                            TOP_EARLGREY_UART3_SIZE_BYTES, "uart3"},
    [kDtInstanceIdGpio0] = {TOP_EARLGREY_GPIO0_BASE_ADDR,
                            TOP_EARLGREY_GPIO0_SIZE_BYTES, "gpio0"},
    [kDtInstanceIdGpio1] = {TOP_EARLGREY_GPIO1_BASE_ADDR,
                            TOP_EARLGREY_GPIO1_SIZE_BYTES, "gpio1"},
    [kDtInstanceIdSpiDevice] = {TOP_EARLGREY_SPI_DEVICE_BASE_ADDR,
                                TOP_EARLGREY_SPI_DEVICE_SIZE_BYTES,
                                "spi_device"},
    [kDtInstanceIdI2c0] = {TOP_EARLGREY_I2C0_BASE_ADDR,
                           TOP_EARLGREY_I2C0_SIZE_BYTES, "i2c0"},
    [kDtInstanceIdI2c1] = {TOP_EARLGREY_I2C1_BASE_ADDR,
                           TOP_EARLGREY_I2C1_SIZE_BYTES, "i2c1"},
    [kDtInstanceIdI2c2] = {TOP_EARLGREY_I2C2_BASE_ADDR,
                           TOP_EARLGREY_I2C2_SIZE_BYTES, "i2c2"},
    [kDtInstanceIdI3c0] = {TOP_EARLGREY_I3C0_BASE_ADDR,
                           TOP_EARLGREY_I3C0_SIZE_BYTES, "i3c0"},
    [kDtInstanceIdI3c1] = {TOP_EARLGREY_I3C1_BASE_ADDR,
                           TOP_EARLGREY_I3C1_SIZE_BYTES, "i3c1"},
    [kDtInstanceIdRvTimer] = {TOP_EARLGREY_RV_TIMER_BASE_ADDR,
                              TOP_EARLGREY_RV_TIMER_SIZE_BYTES, "rv_timer"},
    [kDtInstanceIdOtpCtrl] = {TOP_EARLGREY_OTP_CTRL_CORE_BASE_ADDR,
                              TOP_EARLGREY_OTP_CTRL_CORE_SIZE_BYTES,
                              "otp_ctrl.core"},
    [kDtInstanceIdLcCtrl] = {TOP_EARLGREY_LC_CTRL_REGS_BASE_ADDR,
                             TOP_EARLGREY_LC_CTRL_REGS_SIZE_BYTES,
                             "lc_ctrl.regs"},
    [kDtInstanceIdAlertHandler] = {TOP_EARLGREY_ALERT_HANDLER_BASE_ADDR,
                                   TOP_EARLGREY_ALERT_HANDLER_SIZE_BYTES,
                                   "alert_handler"},
    [kDtInstanceIdSpiHost0] = {TOP_EARLGREY_SPI_HOST0_BASE_ADDR,
                               TOP_EARLGREY_SPI_HOST0_SIZE_BYTES, "spi_host0"},
    [kDtInstanceIdSpiHost1] = {TOP_EARLGREY_SPI_HOST1_BASE_ADDR,
                               TOP_EARLGREY_SPI_HOST1_SIZE_BYTES, "spi_host1"},
    [kDtInstanceIdUsbdev] = {TOP_EARLGREY_USBDEV_BASE_ADDR,
                             TOP_EARLGREY_USBDEV_SIZE_BYTES, "usbdev"},
    [kDtInstanceIdPwrmgr] = {TOP_EARLGREY_PWRMGR_BASE_ADDR,
                             TOP_EARLGREY_PWRMGR_SIZE_BYTES, "pwrmgr"},
    [kDtInstanceIdRstmgr] = {TOP_EARLGREY_RSTMGR_BASE_ADDR,
                             TOP_EARLGREY_RSTMGR_SIZE_BYTES, "rstmgr"},
    [kDtInstanceIdClkmgr] = {TOP_EARLGREY_CLKMGR_BASE_ADDR,
                             TOP_EARLGREY_CLKMGR_SIZE_BYTES, "clkmgr"},
    [kDtInstanceIdSysrstCtrl] = {TOP_EARLGREY_SYSRST_CTRL_BASE_ADDR,
                                 TOP_EARLGREY_SYSRST_CTRL_SIZE_BYTES,
                                 "sysrst_ctrl"},
    [kDtInstanceIdAdcCtrl] = {TOP_EARLGREY_ADC_CTRL_BASE_ADDR,
                              TOP_EARLGREY_ADC_CTRL_SIZE_BYTES, "adc_ctrl"},
    [kDtInstanceIdPinmux] = {TOP_EARLGREY_PINMUX_BASE_ADDR,
                             TOP_EARLGREY_PINMUX_SIZE_BYTES, "pinmux"},
    [kDtInstanceIdAonTimer] = {TOP_EARLGREY_AON_TIMER_BASE_ADDR,
                               TOP_EARLGREY_AON_TIMER_SIZE_BYTES, "aon_timer"},
    [kDtInstanceIdAst] = {TOP_EARLGREY_AST_BASE_ADDR,
                          TOP_EARLGREY_AST_SIZE_BYTES, "ast"},
    [kDtInstanceIdSensorCtrl] = {TOP_EARLGREY_SENSOR_CTRL_BASE_ADDR,
                                 TOP_EARLGREY_SENSOR_CTRL_SIZE_BYTES,
                                 "sensor_ctrl"},
    [kDtInstanceIdSramCtrlRet] = {TOP_EARLGREY_SRAM_CTRL_RET_REGS_BASE_ADDR,
                                  TOP_EARLGREY_SRAM_CTRL_RET_REGS_SIZE_BYTES,
                                  "sram_ctrl_ret.regs"},
    [kDtInstanceIdRramCtrl] = {TOP_EARLGREY_RRAM_CTRL_CORE_BASE_ADDR,
                               TOP_EARLGREY_RRAM_CTRL_CORE_SIZE_BYTES,
                               "rram_ctrl.core"},
    [kDtInstanceIdRvDm] = {TOP_EARLGREY_RV_DM_REGS_BASE_ADDR,
                           TOP_EARLGREY_RV_DM_REGS_SIZE_BYTES, "rv_dm.regs"},
    [kDtInstanceIdRvPlic] = {TOP_EARLGREY_RV_PLIC_BASE_ADDR,
                             TOP_EARLGREY_RV_PLIC_SIZE_BYTES, "rv_plic"},
    [kDtInstanceIdAes] = {TOP_EARLGREY_AES_BASE_ADDR,
                          TOP_EARLGREY_AES_SIZE_BYTES, "aes"},
    [kDtInstanceIdHmac] = {TOP_EARLGREY_HMAC_BASE_ADDR,
                           TOP_EARLGREY_HMAC_SIZE_BYTES, "hmac"},
    [kDtInstanceIdKmac] = {TOP_EARLGREY_KMAC_BASE_ADDR,
                           TOP_EARLGREY_KMAC_SIZE_BYTES, "kmac"},
    [kDtInstanceIdOtbn] = {TOP_EARLGREY_OTBN_BASE_ADDR,
                           TOP_EARLGREY_OTBN_SIZE_BYTES, "otbn"},
    [kDtInstanceIdKeymgrDpe] = {TOP_EARLGREY_KEYMGR_DPE_BASE_ADDR,
                                TOP_EARLGREY_KEYMGR_DPE_SIZE_BYTES,
                                "keymgr_dpe"},
    [kDtInstanceIdCsrng] = {TOP_EARLGREY_CSRNG_BASE_ADDR,
                            TOP_EARLGREY_CSRNG_SIZE_BYTES, "csrng"},
    [kDtInstanceIdEntropySrc] = {TOP_EARLGREY_ENTROPY_SRC_BASE_ADDR,
                                 TOP_EARLGREY_ENTROPY_SRC_SIZE_BYTES,
                                 "entropy_src"},
    [kDtInstanceIdEdn0] = {TOP_EARLGREY_EDN0_BASE_ADDR,
                           TOP_EARLGREY_EDN0_SIZE_BYTES, "edn0"},
    [kDtInstanceIdEdn1] = {TOP_EARLGREY_EDN1_BASE_ADDR,
                           TOP_EARLGREY_EDN1_SIZE_BYTES, "edn1"},
    [kDtInstanceIdSramCtrlMain] = {TOP_EARLGREY_SRAM_CTRL_MAIN_REGS_BASE_ADDR,
                                   TOP_EARLGREY_SRAM_CTRL_MAIN_REGS_SIZE_BYTES,
                                   "sram_ctrl_main.regs"},
    [kDtInstanceIdSramCtrlSec] = {TOP_EARLGREY_SRAM_CTRL_SEC_REGS_BASE_ADDR,
                                  TOP_EARLGREY_SRAM_CTRL_SEC_REGS_SIZE_BYTES,
                                  "sram_ctrl_sec.regs"},
    [kDtInstanceIdRomCtrl] = {TOP_EARLGREY_ROM_CTRL_REGS_BASE_ADDR,
                              TOP_EARLGREY_ROM_CTRL_REGS_SIZE_BYTES,
                              "rom_ctrl.regs"},
    [kDtInstanceIdRvCoreIbex] = {TOP_EARLGREY_RV_CORE_IBEX_CFG_BASE_ADDR,
                                 TOP_EARLGREY_RV_CORE_IBEX_CFG_SIZE_BYTES,
                                 "rv_core_ibex.cfg"},
    [kDtInstanceIdCheriotMemSys] =
        {TOP_EARLGREY_CHERIOT_MEM_SYS_REGS_BASE_ADDR,
         TOP_EARLGREY_CHERIOT_MEM_SYS_REGS_SIZE_BYTES, "cheriot_mem_sys.regs"},
    [kDtInstanceIdSramCtrlMeta] = {TOP_EARLGREY_SRAM_CTRL_META_REGS_BASE_ADDR,
                                   TOP_EARLGREY_SRAM_CTRL_META_REGS_SIZE_BYTES,
                                   "sram_ctrl_meta.regs"},
};

static const eg2_dev_window_t *window(dt_instance_id_t id) {
  if ((uint32_t)id >= kDtInstanceIdCount) {
    __builtin_trap();
  }
  return &kWindows[id];
}

volatile uint32_t *eg2_dev(dt_instance_id_t id) {
  const eg2_dev_window_t *w = window(id);
  if (w->size == 0) {
    __builtin_trap();  // Unknown, or a device without a register window here
  }
#ifdef __CHERIOT__
  // The memory root stays in MTDC for the whole test (the CRT never replaces
  // it). A window's base and size are powers of two aligned to the size, so
  // exact bounds are representable; were they not, the tag would be cleared and
  // the first access would trap.
  void *root;
  __asm__ volatile("cspecialr %0, mtdc" : "=C"(root));
  void *cap = __builtin_cheri_address_set(root, w->base);
  return (volatile uint32_t *)__builtin_cheri_bounds_set_exact(cap, w->size);
#else
  return (volatile uint32_t *)(uintptr_t)w->base;
#endif
}

uint32_t eg2_dev_base(dt_instance_id_t id) { return window(id)->base; }

uint32_t eg2_dev_size(dt_instance_id_t id) { return window(id)->size; }

const char *eg2_dev_name(dt_instance_id_t id) { return window(id)->name; }

// The register at `offset`. A misaligned offset traps in both modes, as does an
// offset past the window: in CHERIoT mode through the capability's bounds, in
// RISC-V mode here.
static volatile uint32_t *dev_reg(dt_instance_id_t id, uint32_t offset) {
  if ((offset & (sizeof(uint32_t) - 1)) != 0) {
    __builtin_trap();
  }
#ifndef __CHERIOT__
  if (offset >= window(id)->size) {
    __builtin_trap();
  }
#endif
  return &eg2_dev(id)[offset / sizeof(uint32_t)];
}

uint32_t eg2_dev_read32(dt_instance_id_t id, uint32_t offset) {
  return *dev_reg(id, offset);
}

void eg2_dev_write32(dt_instance_id_t id, uint32_t offset, uint32_t value) {
  *dev_reg(id, offset) = value;
}

void eg2_dev_write32_shadowed(dt_instance_id_t id, uint32_t offset,
                              uint32_t value) {
  volatile uint32_t *reg = dev_reg(id, offset);
  *reg = value;
  *reg = value;
}
