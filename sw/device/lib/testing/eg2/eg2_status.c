// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/testing/eg2/eg2_status.h"

#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/testing/eg2/eg2_result.h"

#include "hw/top/adc_ctrl_regs.h"         // Generated.
#include "hw/top/aes_regs.h"              // Generated.
#include "hw/top/alert_handler_regs.h"    // Generated.
#include "hw/top/aon_timer_regs.h"        // Generated.
#include "hw/top/cheriot_mem_sys_regs.h"  // Generated.
#include "hw/top/clkmgr_regs.h"           // Generated.
#include "hw/top/csrng_regs.h"            // Generated.
#include "hw/top/edn_regs.h"              // Generated.
#include "hw/top/entropy_src_regs.h"      // Generated.
#include "hw/top/gpio_regs.h"             // Generated.
#include "hw/top/hmac_regs.h"             // Generated.
#include "hw/top/i2c_regs.h"              // Generated.
#include "hw/top/i3c_regs.h"              // Generated.
#include "hw/top/keymgr_dpe_regs.h"       // Generated.
#include "hw/top/kmac_regs.h"             // Generated.
#include "hw/top/lc_ctrl_regs.h"          // Generated.
#include "hw/top/otbn_regs.h"             // Generated.
#include "hw/top/otp_ctrl_regs.h"         // Generated.
#include "hw/top/pinmux_regs.h"           // Generated.
#include "hw/top/pwrmgr_regs.h"           // Generated.
#include "hw/top/rom_ctrl_regs.h"         // Generated.
#include "hw/top/rram_ctrl_regs.h"        // Generated.
#include "hw/top/rstmgr_regs.h"           // Generated.
#include "hw/top/rv_core_ibex_regs.h"     // Generated.
#include "hw/top/rv_dm_regs.h"            // Generated.
#include "hw/top/rv_plic_regs.h"          // Generated.
#include "hw/top/rv_timer_regs.h"         // Generated.
#include "hw/top/sensor_ctrl_regs.h"      // Generated.
#include "hw/top/spi_device_regs.h"       // Generated.
#include "hw/top/spi_host_regs.h"         // Generated.
#include "hw/top/sram_ctrl_regs.h"        // Generated.
#include "hw/top/sysrst_ctrl_regs.h"      // Generated.
#include "hw/top/uart_regs.h"             // Generated.
#include "hw/top/usbdev_regs.h"           // Generated.

// Per-alert and per-class register arrays of the alert handler.
#define AH_ALERT_STRIDE                           \
  (ALERT_HANDLER_ALERT_EN_SHADOWED_1_REG_OFFSET - \
   ALERT_HANDLER_ALERT_EN_SHADOWED_0_REG_OFFSET)
#define AH_CLASS_STRIDE                              \
  ((ALERT_HANDLER_CLASSD_CTRL_SHADOWED_REG_OFFSET -  \
    ALERT_HANDLER_CLASSA_CTRL_SHADOWED_REG_OFFSET) / \
   3)
_Static_assert(AH_ALERT_STRIDE == 4, "one 32-bit register per alert");
_Static_assert(ALERT_HANDLER_CLASSD_STATE_REG_OFFSET ==
                   ALERT_HANDLER_CLASSA_STATE_REG_OFFSET + 3 * AH_CLASS_STRIDE,
               "class registers are evenly spaced");
_Static_assert(ALERT_HANDLER_PARAM_N_ALERTS == kDtAlertCount,
               "one alert ID per alert");

enum {
  kAlertWords = (kDtAlertCount + 31) / 32,
  kClassD = 3,
  kMisaE = 1u << 4,
  kMisaI = 1u << 8,
};

// Which interrupts and registers the health check reads is test policy, not top
// description, so it is listed here; the offsets come from the IPs' generated
// register headers.

// The error interrupts of each device with any: the event-type interrupts that
// signal an error.
static const eg2_status_intr_t kIntrs[] = {
    // rx_overflow rx_frame_err rx_break_err rx_timeout rx_parity_err
    {kDtInstanceIdUart0, UART_INTR_STATE_REG_OFFSET, UART_INTR_TEST_REG_OFFSET,
     0xf8},
    // rx_overflow rx_frame_err rx_break_err rx_timeout rx_parity_err
    {kDtInstanceIdUart1, UART_INTR_STATE_REG_OFFSET, UART_INTR_TEST_REG_OFFSET,
     0xf8},
    // rx_overflow rx_frame_err rx_break_err rx_timeout rx_parity_err
    {kDtInstanceIdUart2, UART_INTR_STATE_REG_OFFSET, UART_INTR_TEST_REG_OFFSET,
     0xf8},
    // rx_overflow rx_frame_err rx_break_err rx_timeout rx_parity_err
    {kDtInstanceIdUart3, UART_INTR_STATE_REG_OFFSET, UART_INTR_TEST_REG_OFFSET,
     0xf8},
    // upload_payload_overflow tpm_rdfifo_drop
    {kDtInstanceIdSpiDevice, SPI_DEVICE_INTR_STATE_REG_OFFSET,
     SPI_DEVICE_INTR_TEST_REG_OFFSET, 0x84},
    // rx_overflow scl_interference sda_interference stretch_timeout
    // sda_unstable unexp_stop host_timeout
    {kDtInstanceIdI2c0, I2C_INTR_STATE_REG_OFFSET, I2C_INTR_TEST_REG_OFFSET,
     0x61e8},
    // rx_overflow scl_interference sda_interference stretch_timeout
    // sda_unstable unexp_stop host_timeout
    {kDtInstanceIdI2c1, I2C_INTR_STATE_REG_OFFSET, I2C_INTR_TEST_REG_OFFSET,
     0x61e8},
    // rx_overflow scl_interference sda_interference stretch_timeout
    // sda_unstable unexp_stop host_timeout
    {kDtInstanceIdI2c2, I2C_INTR_STATE_REG_OFFSET, I2C_INTR_TEST_REG_OFFSET,
     0x61e8},
    // otp_error
    {kDtInstanceIdOtpCtrl, OTP_CTRL_INTR_STATE_REG_OFFSET,
     OTP_CTRL_INTR_TEST_REG_OFFSET, 0x2},
    // error
    {kDtInstanceIdSpiHost0, SPI_HOST_INTR_STATE_REG_OFFSET,
     SPI_HOST_INTR_TEST_REG_OFFSET, 0x1},
    // error
    {kDtInstanceIdSpiHost1, SPI_HOST_INTR_STATE_REG_OFFSET,
     SPI_HOST_INTR_TEST_REG_OFFSET, 0x1},
    // host_lost av_overflow link_in_err rx_crc_err rx_pid_err rx_bitstuff_err
    // link_out_err
    {kDtInstanceIdUsbdev, USBDEV_INTR_STATE_REG_OFFSET,
     USBDEV_INTR_TEST_REG_OFFSET, 0x13e08},
    // wdog_timer_bark
    {kDtInstanceIdAonTimer, AON_TIMER_INTR_STATE_REG_OFFSET,
     AON_TIMER_INTR_TEST_REG_OFFSET, 0x2},
    // corr1_err corr2_err
    {kDtInstanceIdRramCtrl, RRAM_CTRL_INTR_STATE_REG_OFFSET,
     RRAM_CTRL_INTR_TEST_REG_OFFSET, 0x60},
    // hmac_err
    {kDtInstanceIdHmac, HMAC_INTR_STATE_REG_OFFSET, HMAC_INTR_TEST_REG_OFFSET,
     0x4},
    // kmac_err
    {kDtInstanceIdKmac, KMAC_INTR_STATE_REG_OFFSET, KMAC_INTR_TEST_REG_OFFSET,
     0x4},
    // cs_hw_inst_exc cs_fatal_err
    {kDtInstanceIdCsrng, CSRNG_INTR_STATE_REG_OFFSET,
     CSRNG_INTR_TEST_REG_OFFSET, 0xc},
    // es_health_test_failed es_fatal_err
    {kDtInstanceIdEntropySrc, ENTROPY_SRC_INTR_STATE_REG_OFFSET,
     ENTROPY_SRC_INTR_TEST_REG_OFFSET, 0xa},
    // edn_fatal_err
    {kDtInstanceIdEdn0, EDN_INTR_STATE_REG_OFFSET, EDN_INTR_TEST_REG_OFFSET,
     0x2},
    // edn_fatal_err
    {kDtInstanceIdEdn1, EDN_INTR_STATE_REG_OFFSET, EDN_INTR_TEST_REG_OFFSET,
     0x2},
};

// The error flags in status and error registers. Names are held, not pointed
// to: a table of pointers needs capability relocations, so in CHERIoT mode it
// would sit with the globals in RAM and push them beyond CGP's 12-bit reach.
// Without pointers the table is read-only data.
typedef struct eg2_err {
  dt_instance_id_t dev;
  uint32_t offset;
  uint32_t mask;
  char reg[24];
} eg2_err_t;

static const eg2_err_t kErrs[] = {
    {kDtInstanceIdI3c0, I3C_TARG_STATUS_REG_OFFSET, 0x4000000, "TARG_STATUS"},
    {kDtInstanceIdI3c0, I3C_TARG_SINK_STATUS_REG_OFFSET, 0x2,
     "TARG_SINK_STATUS"},
    {kDtInstanceIdI3c0, I3C_BUFFER_STATUS_REG_OFFSET, 0xc0000000,
     "BUFFER_STATUS"},
    {kDtInstanceIdI3c0, I3C_PIO_INTR_STATUS_REG_OFFSET, 0x200,
     "PIO_INTR_STATUS"},
    {kDtInstanceIdI3c0, I3C_STBY_CR_INTR_STATUS_REG_OFFSET, 0x8400c,
     "STBY_CR_INTR_STATUS"},
    {kDtInstanceIdI3c0, I3C_TARG_INTR_STATUS_REG_OFFSET, 0x400000f0,
     "TARG_INTR_STATUS"},
    {kDtInstanceIdI3c1, I3C_TARG_STATUS_REG_OFFSET, 0x4000000, "TARG_STATUS"},
    {kDtInstanceIdI3c1, I3C_TARG_SINK_STATUS_REG_OFFSET, 0x2,
     "TARG_SINK_STATUS"},
    {kDtInstanceIdI3c1, I3C_BUFFER_STATUS_REG_OFFSET, 0xc0000000,
     "BUFFER_STATUS"},
    {kDtInstanceIdI3c1, I3C_PIO_INTR_STATUS_REG_OFFSET, 0x200,
     "PIO_INTR_STATUS"},
    {kDtInstanceIdI3c1, I3C_STBY_CR_INTR_STATUS_REG_OFFSET, 0x8400c,
     "STBY_CR_INTR_STATUS"},
    {kDtInstanceIdI3c1, I3C_TARG_INTR_STATUS_REG_OFFSET, 0x400000f0,
     "TARG_INTR_STATUS"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_STATUS_REG_OFFSET, 0xff, "STATUS"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_PARTITION_STATUS_0_REG_OFFSET, 0xfff,
     "PARTITION_STATUS_0"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_ERR_CODE_0_REG_OFFSET, 0x7, "ERR_CODE_0"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_ERR_CODE_1_REG_OFFSET, 0x7, "ERR_CODE_1"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_ERR_CODE_2_REG_OFFSET, 0x7, "ERR_CODE_2"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_ERR_CODE_3_REG_OFFSET, 0x7, "ERR_CODE_3"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_ERR_CODE_4_REG_OFFSET, 0x7, "ERR_CODE_4"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_ERR_CODE_5_REG_OFFSET, 0x7, "ERR_CODE_5"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_ERR_CODE_6_REG_OFFSET, 0x7, "ERR_CODE_6"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_ERR_CODE_7_REG_OFFSET, 0x7, "ERR_CODE_7"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_ERR_CODE_8_REG_OFFSET, 0x7, "ERR_CODE_8"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_ERR_CODE_9_REG_OFFSET, 0x7, "ERR_CODE_9"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_ERR_CODE_10_REG_OFFSET, 0x7, "ERR_CODE_10"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_ERR_CODE_11_REG_OFFSET, 0x7, "ERR_CODE_11"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_ERR_CODE_12_REG_OFFSET, 0x7, "ERR_CODE_12"},
    {kDtInstanceIdOtpCtrl, OTP_CTRL_ERR_CODE_13_REG_OFFSET, 0x7, "ERR_CODE_13"},
    {kDtInstanceIdLcCtrl, LC_CTRL_STATUS_REG_OFFSET, 0xff0, "STATUS"},
    {kDtInstanceIdSpiHost0, SPI_HOST_ERROR_STATUS_REG_OFFSET, 0x3f,
     "ERROR_STATUS"},
    {kDtInstanceIdSpiHost1, SPI_HOST_ERROR_STATUS_REG_OFFSET, 0x3f,
     "ERROR_STATUS"},
    {kDtInstanceIdPwrmgr, PWRMGR_FAULT_STATUS_REG_OFFSET, 0x7, "FAULT_STATUS"},
    {kDtInstanceIdRstmgr, RSTMGR_ERR_CODE_REG_OFFSET, 0x7, "ERR_CODE"},
    {kDtInstanceIdClkmgr, CLKMGR_RECOV_ERR_CODE_REG_OFFSET, 0x1ff,
     "RECOV_ERR_CODE"},
    {kDtInstanceIdClkmgr, CLKMGR_FATAL_ERR_CODE_REG_OFFSET, 0x7,
     "FATAL_ERR_CODE"},
    {kDtInstanceIdSensorCtrl, SENSOR_CTRL_RECOV_ALERT_REG_OFFSET, 0x7ff,
     "RECOV_ALERT"},
    {kDtInstanceIdSensorCtrl, SENSOR_CTRL_FATAL_ALERT_REG_OFFSET, 0xfff,
     "FATAL_ALERT"},
    {kDtInstanceIdSramCtrlRet, SRAM_CTRL_STATUS_REG_OFFSET, 0x1c3, "STATUS"},
    {kDtInstanceIdRramCtrl, RRAM_CTRL_ERR_CODE_REG_OFFSET, 0xf, "ERR_CODE"},
    {kDtInstanceIdRramCtrl, RRAM_CTRL_STD_FAULT_STATUS_REG_OFFSET, 0x1fff,
     "STD_FAULT_STATUS"},
    {kDtInstanceIdRramCtrl, RRAM_CTRL_FAULT_STATUS_REG_OFFSET, 0x3fff,
     "FAULT_STATUS"},
    {kDtInstanceIdAes, AES_STATUS_REG_OFFSET, 0x60, "STATUS"},
    {kDtInstanceIdHmac, HMAC_ERR_CODE_REG_OFFSET, 0xffffffff, "ERR_CODE"},
    {kDtInstanceIdKmac, KMAC_STATUS_REG_OFFSET, 0x30000000, "STATUS"},
    {kDtInstanceIdKmac, KMAC_ERR_CODE_REG_OFFSET, 0xffffffff, "ERR_CODE"},
    {kDtInstanceIdOtbn, OTBN_FATAL_ALERT_CAUSE_REG_OFFSET, 0xff,
     "FATAL_ALERT_CAUSE"},
    {kDtInstanceIdKeymgrDpe, KEYMGR_DPE_ERR_CODE_REG_OFFSET, 0x7, "ERR_CODE"},
    {kDtInstanceIdKeymgrDpe, KEYMGR_DPE_FAULT_STATUS_REG_OFFSET, 0x3fff,
     "FAULT_STATUS"},
    {kDtInstanceIdCsrng, CSRNG_ERR_CODE_REG_OFFSET, 0x76700003, "ERR_CODE"},
    {kDtInstanceIdEntropySrc, ENTROPY_SRC_DEBUG_STATUS_REG_OFFSET, 0x200,
     "DEBUG_STATUS"},
    {kDtInstanceIdEntropySrc, ENTROPY_SRC_ERR_CODE_REG_OFFSET, 0x71f0000f,
     "ERR_CODE"},
    {kDtInstanceIdEdn0, EDN_ERR_CODE_REG_OFFSET, 0x70700003, "ERR_CODE"},
    {kDtInstanceIdEdn1, EDN_ERR_CODE_REG_OFFSET, 0x70700003, "ERR_CODE"},
    {kDtInstanceIdSramCtrlMain, SRAM_CTRL_STATUS_REG_OFFSET, 0x1c3, "STATUS"},
    {kDtInstanceIdSramCtrlSec, SRAM_CTRL_STATUS_REG_OFFSET, 0x1c3, "STATUS"},
    {kDtInstanceIdRomCtrl, ROM_CTRL_FATAL_ALERT_CAUSE_REG_OFFSET, 0x3,
     "FATAL_ALERT_CAUSE"},
    {kDtInstanceIdRvCoreIbex, RV_CORE_IBEX_ERR_STATUS_REG_OFFSET, 0x701,
     "ERR_STATUS"},
    {kDtInstanceIdCheriotMemSys, CHERIOT_MEM_SYS_RECOV_ERR_CODE_REG_OFFSET, 0x1,
     "RECOV_ERR_CODE"},
    {kDtInstanceIdCheriotMemSys, CHERIOT_MEM_SYS_FATAL_ERR_CODE_REG_OFFSET, 0x3,
     "FATAL_ERR_CODE"},
    {kDtInstanceIdCheriotMemSys, CHERIOT_MEM_SYS_TBRE_STATUS_REG_OFFSET, 0x300,
     "TBRE_STATUS"},
    {kDtInstanceIdSramCtrlMeta, SRAM_CTRL_STATUS_REG_OFFSET, 0x1c3, "STATUS"},
};

// The ALERT_TEST register of a device type.
static uint32_t alert_test_offset(dt_device_type_t type) {
  switch (type) {
    case kDtDeviceTypeAdcCtrl:
      return ADC_CTRL_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeAes:
      return AES_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeAonTimer:
      return AON_TIMER_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeCheriotMemSys:
      return CHERIOT_MEM_SYS_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeClkmgr:
      return CLKMGR_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeCsrng:
      return CSRNG_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeEdn:
      return EDN_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeEntropySrc:
      return ENTROPY_SRC_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeGpio:
      return GPIO_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeHmac:
      return HMAC_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeI2c:
      return I2C_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeI3c:
      return I3C_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeKeymgrDpe:
      return KEYMGR_DPE_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeKmac:
      return KMAC_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeLcCtrl:
      return LC_CTRL_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeOtbn:
      return OTBN_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeOtpCtrl:
      return OTP_CTRL_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypePinmux:
      return PINMUX_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypePwrmgr:
      return PWRMGR_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeRomCtrl:
      return ROM_CTRL_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeRramCtrl:
      return RRAM_CTRL_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeRstmgr:
      return RSTMGR_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeRvCoreIbex:
      return RV_CORE_IBEX_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeRvDm:
      return RV_DM_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeRvPlic:
      return RV_PLIC_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeRvTimer:
      return RV_TIMER_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeSensorCtrl:
      return SENSOR_CTRL_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeSpiDevice:
      return SPI_DEVICE_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeSpiHost:
      return SPI_HOST_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeSramCtrl:
      return SRAM_CTRL_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeSysrstCtrl:
      return SYSRST_CTRL_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeUart:
      return UART_ALERT_TEST_REG_OFFSET;
    case kDtDeviceTypeUsbdev:
      return USBDEV_ALERT_TEST_REG_OFFSET;
    default:
      __builtin_trap();
  }
}

static uint32_t expected_alerts[kAlertWords];
static uint32_t expected_kmac_error;
static uint32_t expected_hmac_error;
static uint32_t expected_intrs[kDtInstanceIdCount];

static uint32_t ah_read(uint32_t offset) {
  return eg2_dev_read32(kDtInstanceIdAlertHandler, offset);
}

static void ah_write_shadowed(uint32_t offset, uint32_t value) {
  eg2_dev_write32_shadowed(kDtInstanceIdAlertHandler, offset, value);
}

static bool alert_expected(size_t alert) {
  return (expected_alerts[alert / 32] >> (alert % 32)) & 1;
}

static bool any_alert_expected(void) {
  for (size_t i = 0; i < kAlertWords; ++i) {
    if (expected_alerts[i] != 0) {
      return true;
    }
  }
  return false;
}

static const eg2_status_intr_t *intr_row(dt_instance_id_t dev) {
  for (size_t i = 0; i < sizeof(kIntrs) / sizeof(kIntrs[0]); ++i) {
    if (kIntrs[i].dev == dev) {
      return &kIntrs[i];
    }
  }
  return NULL;
}

// Traps for an alert ID the alert handler does not have.
static void check_alert_id(size_t alert) {
  if (alert >= kDtAlertCount) {
    __builtin_trap();
  }
}

static dt_instance_id_t alert_device(size_t alert) {
  return dt_alert_id_to_instance_id((dt_alert_id_t)alert);
}

// The alert's index among its device's alerts: its bit in the device's
// ALERT_TEST.
static uint32_t alert_bit(size_t alert) {
  dt_instance_id_t dev = alert_device(alert);
  uint32_t bit = 0;
  while (alert > 0 && alert_device(alert - 1) == dev) {
    --alert;
    ++bit;
  }
  return bit;
}

// "<device> alert <n>", at most 24 characters plus the terminator.
static void alert_label(size_t alert, char *buf, size_t size) {
  const char *name = eg2_dev_name(alert_device(alert));
  size_t n = 0;
  for (; *name != '\0' && n + 1 < size; ++name) {
    buf[n++] = *name;
  }
  for (const char *s = " alert "; *s != '\0' && n + 1 < size; ++s) {
    buf[n++] = *s;
  }
  uint32_t bit = alert_bit(alert);
  if (bit >= 10 && n + 1 < size) {
    buf[n++] = (char)('0' + bit / 10);
  }
  if (n + 1 < size) {
    buf[n++] = (char)('0' + bit % 10);
  }
  buf[n] = '\0';
}

// One line per finding: `STATUS <what> <where> = <value>`. Each finding is a
// failed check `check` for the must-fail markers (eg2_inject_failed).
static void report(const char *check, const char *what, const char *where,
                   const char *reg, uint32_t value) {
  eg2_puts("STATUS ");
  eg2_puts(what);
  eg2_puts(" ");
  eg2_puts(where);
  if (reg != NULL) {
    eg2_puts(" ");
    eg2_puts(reg);
  }
  eg2_puts(" = 0x");
  eg2_puthex(value);
  eg2_puts("\r\n");
  eg2_inject_failed(check);
}

// The INTR_TEST offset of a device whose interrupts the sweep checks: the alert
// handler's class interrupts, or a device with error interrupts. Any other
// device traps, so a test cannot expect or raise an interrupt that is never
// checked.
static uint32_t intr_test_offset(dt_instance_id_t dev) {
  if (dev == kDtInstanceIdAlertHandler) {
    return ALERT_HANDLER_INTR_TEST_REG_OFFSET;
  }
  const eg2_status_intr_t *r = intr_row(dev);
  if (r == NULL) {
    __builtin_trap();
  }
  return r->test_offset;
}

void eg2_status_init(void) {
  for (uint32_t i = 0; i < ALERT_HANDLER_PARAM_N_ALERTS; ++i) {
    ah_write_shadowed(
        ALERT_HANDLER_ALERT_CLASS_SHADOWED_0_REG_OFFSET + 4 * i,
        ALERT_HANDLER_ALERT_CLASS_SHADOWED_0_CLASS_A_0_VALUE_CLASSD);
    ah_write_shadowed(ALERT_HANDLER_ALERT_EN_SHADOWED_0_REG_OFFSET + 4 * i, 1);
  }
  for (uint32_t i = 0; i < ALERT_HANDLER_PARAM_N_LOC_ALERT; ++i) {
    ah_write_shadowed(
        ALERT_HANDLER_LOC_ALERT_CLASS_SHADOWED_0_REG_OFFSET + 4 * i,
        ALERT_HANDLER_LOC_ALERT_CLASS_SHADOWED_0_CLASS_LA_0_VALUE_CLASSD);
    ah_write_shadowed(ALERT_HANDLER_LOC_ALERT_EN_SHADOWED_0_REG_OFFSET + 4 * i,
                      1);
  }
  // Class D's CTRL is left at reset: EN clear, so it never escalates.
}

static bool check_alert_handler(void) {
  bool ok = true;
  for (size_t i = 0; i < kDtAlertCount; ++i) {
    bool cause =
        ah_read(ALERT_HANDLER_ALERT_CAUSE_0_REG_OFFSET + 4 * (uint32_t)i) & 1;
    if (cause != alert_expected(i)) {
      char label[kEg2AlertLabelSize];
      alert_label(i, label, sizeof(label));
      report(cause ? label : "status",
             cause ? "unexpected alert" : "missing alert", label, NULL, cause);
      ok = false;
    }
  }
  for (uint32_t i = 0; i < ALERT_HANDLER_PARAM_N_LOC_ALERT; ++i) {
    uint32_t cause =
        ah_read(ALERT_HANDLER_LOC_ALERT_CAUSE_0_REG_OFFSET + 4 * i) & 1;
    if (cause) {
      static const char kLocal[][25] = {
          // names held, not pointed to (see eg2_err_t)
          "alert_ping_fail",
          "esc_ping_fail",
          "alert_integfail",
          "esc_integfail",
          "bus_integfail",
          "shadow_reg_update_error",
          "shadow_reg_storage_error",
      };
      report("status", "unexpected local alert", i < 7 ? kLocal[i] : "?", NULL,
             cause);
      ok = false;
    }
  }
  bool d_allowed = any_alert_expected();
  for (uint32_t c = 0; c < ALERT_HANDLER_PARAM_N_CLASSES; ++c) {
    static const char kClass[][8] = {"class A", "class B", "class C",
                                     "class D"};
    uint32_t accum = ah_read(ALERT_HANDLER_CLASSA_ACCUM_CNT_REG_OFFSET +
                             c * AH_CLASS_STRIDE);
    uint32_t state =
        ah_read(ALERT_HANDLER_CLASSA_STATE_REG_OFFSET + c * AH_CLASS_STRIDE);
    if (accum != 0 && !(c == kClassD && d_allowed)) {
      report("status", "alerts accumulated in", kClass[c], "ACCUM_CNT", accum);
      ok = false;
    }
    if (state != ALERT_HANDLER_CLASSA_STATE_CLASSA_STATE_VALUE_IDLE) {
      report("status", "escalation in", kClass[c], "STATE", state);
      ok = false;
    }
  }
  uint32_t intr = ah_read(ALERT_HANDLER_INTR_STATE_REG_OFFSET);
  // The alert handler is not in kIntrs (its class interrupts are not error
  // interrupts), so a class interrupt a test declares (eg2_status_expect_intr)
  // is allowed and checked here.
  uint32_t expected = expected_intrs[kDtInstanceIdAlertHandler];
  uint32_t allowed =
      (d_allowed ? 1u << ALERT_HANDLER_INTR_STATE_CLASSD_BIT : 0) | expected;
  if (intr & ~allowed) {
    report("status", "unexpected interrupt", "alert_handler", "INTR_STATE",
           intr);
    ok = false;
  }
  if ((intr & expected) != expected) {
    report("status", "missing interrupt", "alert_handler", "INTR_STATE", intr);
    ok = false;
  }
  return ok;
}

static bool check_interrupts(void) {
  bool ok = true;
  for (size_t i = 0; i < sizeof(kIntrs) / sizeof(kIntrs[0]); ++i) {
    const eg2_status_intr_t *r = &kIntrs[i];
    uint32_t state = eg2_dev_read32(r->dev, r->state_offset);
    uint32_t expected = expected_intrs[r->dev];
    if (state & r->mask & ~expected) {
      report("status", "unexpected interrupt", eg2_dev_name(r->dev),
             "INTR_STATE", state);
      ok = false;
    }
    if ((state & expected) != expected) {
      report("status", "missing interrupt", eg2_dev_name(r->dev), "INTR_STATE",
             state);
      ok = false;
    }
  }
  return ok;
}

static bool check_error_registers(void) {
  bool ok = true;
  for (size_t i = 0; i < sizeof(kErrs) / sizeof(kErrs[0]); ++i) {
    const eg2_err_t *r = &kErrs[i];
    uint32_t value = eg2_dev_read32(r->dev, r->offset);
    uint32_t expected =
        r->dev == kDtInstanceIdKmac && r->offset == KMAC_ERR_CODE_REG_OFFSET
            ? expected_kmac_error
        : r->dev == kDtInstanceIdHmac && r->offset == HMAC_ERR_CODE_REG_OFFSET
            ? expected_hmac_error
            : 0;
    if ((value & r->mask) != expected) {
      report("status", "error flag", eg2_dev_name(r->dev), r->reg, value);
      ok = false;
    }
  }
  return ok;
}

static bool check_core(void) {
  bool ok = true;
  uint32_t misa;
  __asm__ volatile("csrr %0, misa" : "=r"(misa));
#ifdef __CHERIOT__
  const uint32_t want = kMisaE;
#else
  const uint32_t want = kMisaI;
#endif
  if ((misa & (kMisaE | kMisaI)) != want) {
    report("status", "wrong execution mode", "rv_core_ibex", "misa", misa);
    ok = false;
  }
#ifdef __CHERIOT__
  // The mode is locked: a second lock, for RISC-V mode, must change nothing.
  // Only in CHERIoT builds, whose start-up code locked the mode; a broken lock
  // flips the core to RISC-V mode here, and the code below still runs far
  // enough to say so.
  eg2_dev_write32(kDtInstanceIdRvCoreIbex, RV_CORE_IBEX_CHERIOT_ENA_REG_OFFSET,
                  kMultiBitBool4False);
  eg2_dev_write32(kDtInstanceIdRvCoreIbex, RV_CORE_IBEX_CHERIOT_LOCK_REG_OFFSET,
                  kMultiBitBool4True);
  __asm__ volatile("fence.i");
  __asm__ volatile("csrr %0, misa" : "=r"(misa));
  if ((misa & (kMisaE | kMisaI)) != kMisaE) {
    report("status", "mode switch not locked", "rv_core_ibex", "misa", misa);
    ok = false;
  }
#endif
  uint32_t info =
      eg2_dev_read32(kDtInstanceIdRstmgr, RSTMGR_RESET_INFO_REG_OFFSET);
  if (info & ~(1u << RSTMGR_RESET_INFO_POR_BIT)) {
    report("status", "unexpected reset", "rstmgr", "RESET_INFO", info);
    ok = false;
  }
  return ok;
}

bool eg2_status_check(void) {
  // Every part runs, so one sweep reports everything.
  bool ok = check_alert_handler();
  ok = check_interrupts() && ok;
  ok = check_error_registers() && ok;
  ok = check_core() && ok;
  return ok;
}

void eg2_status_alert_label(size_t alert, char *buf, size_t size) {
  check_alert_id(alert);
  if (size == 0) {
    __builtin_trap();
  }
  alert_label(alert, buf, size);
}

void eg2_status_put_alert(size_t alert) {
  check_alert_id(alert);
  char label[kEg2AlertLabelSize];
  alert_label(alert, label, sizeof(label));
  eg2_puts(label);
}

void eg2_status_expect_kmac_error(uint32_t expected) {
  expected_kmac_error = expected;
}

void eg2_status_expect_hmac_error(uint32_t expected) {
  expected_hmac_error = expected;
}

void eg2_status_expect_alert(size_t alert) {
  check_alert_id(alert);
  expected_alerts[alert / 32] |= 1u << (alert % 32);
}

void eg2_status_expect_intr(dt_instance_id_t dev, uint32_t mask) {
  (void)intr_test_offset(dev);  // Traps for a device the sweep does not check.
  expected_intrs[dev] |= mask;
}

void eg2_status_raise_alert(size_t alert) {
  check_alert_id(alert);
  dt_instance_id_t dev = alert_device(alert);
  // ALERT_TEST's top bit is its in-register write enable (reggen: rw0c, reset
  // 1): a write with it 0 raises the alert and also locks ALERT_TEST until
  // reset, so a second alert of the same block would never be raised. Keep it
  // 1.
  eg2_dev_write32(dev, alert_test_offset(dt_device_type(dev)),
                  (1u << alert_bit(alert)) | (1u << 31));
}

size_t eg2_status_intr_count(void) {
  return sizeof(kIntrs) / sizeof(kIntrs[0]);
}

const eg2_status_intr_t *eg2_status_intr(size_t i) {
  if (i >= sizeof(kIntrs) / sizeof(kIntrs[0])) {
    __builtin_trap();
  }
  return &kIntrs[i];
}

void eg2_status_raise_intr(dt_instance_id_t dev, uint32_t mask) {
  eg2_dev_write32(dev, intr_test_offset(dev), mask);
}

bool eg2_status_wait_alert(size_t alert, uint32_t max_polls) {
  check_alert_id(alert);
  for (uint32_t polls = 0; polls < max_polls; ++polls) {
    if (ah_read(ALERT_HANDLER_ALERT_CAUSE_0_REG_OFFSET + 4 * (uint32_t)alert) &
        1) {
      return true;
    }
  }
  return false;
}

void eg2_status_clear_expected(void) {
  for (size_t i = 0; i < kDtAlertCount; ++i) {
    if (alert_expected(i)) {
      eg2_dev_write32(kDtInstanceIdAlertHandler,
                      ALERT_HANDLER_ALERT_CAUSE_0_REG_OFFSET + 4 * (uint32_t)i,
                      1);
    }
  }
  if (any_alert_expected()) {
    ah_write_shadowed(ALERT_HANDLER_CLASSD_CLR_SHADOWED_REG_OFFSET, 1);
    eg2_dev_write32(kDtInstanceIdAlertHandler,
                    ALERT_HANDLER_INTR_STATE_REG_OFFSET,
                    1u << ALERT_HANDLER_INTR_STATE_CLASSD_BIT);
  }
  // The declared class interrupts of the alert handler, which the kIntrs loop
  // below does not reach.
  if (expected_intrs[kDtInstanceIdAlertHandler] != 0) {
    eg2_dev_write32(kDtInstanceIdAlertHandler,
                    ALERT_HANDLER_INTR_STATE_REG_OFFSET,
                    expected_intrs[kDtInstanceIdAlertHandler]);
  }
  for (size_t i = 0; i < sizeof(kIntrs) / sizeof(kIntrs[0]); ++i) {
    const eg2_status_intr_t *r = &kIntrs[i];
    if (expected_intrs[r->dev] != 0) {
      eg2_dev_write32(r->dev, r->state_offset, expected_intrs[r->dev]);
    }
  }
  for (size_t i = 0; i < kAlertWords; ++i) {
    expected_alerts[i] = 0;
  }
  for (size_t i = 0; i < kDtInstanceIdCount; ++i) {
    expected_intrs[i] = 0;
  }
}
