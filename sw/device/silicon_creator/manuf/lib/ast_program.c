// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/manuf/lib/ast_program.h"

#include "hw/top_earlgrey/ip/ast/data/ast_trim.h"
#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/status.h"
#include "sw/device/lib/dif/dif_flash_ctrl.h"
#include "sw/device/lib/dif/dif_pinmux.h"
#include "sw/device/lib/dif/dif_uart.h"
#include "sw/device/lib/runtime/ibex.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/runtime/print.h"
#include "sw/device/lib/testing/flash_ctrl_testutils.h"
#include "sw/device/silicon_creator/manuf/lib/flash_info_fields.h"

#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

#ifndef AST_PROGRAM_UNITTEST
// In normal operation, AST writes should go directly to the AST
// peripheral.  The DIF variables should be only visible to this
// source unit.
#define ast_read(addr) abs_mmio_read32(addr)
#define ast_write(addr, data) abs_mmio_write32(addr, data)
static dif_flash_ctrl_state_t flash_state;
static dif_pinmux_t pinmux;
static dif_uart_t uart0;
#else
// If we're running a unit test, we want to supply AST reading and writing
// functions and make the DIFs externally visible so the test program can
// verify the written values and examine/modify the flash.
extern uint32_t ast_read(uint32_t addr);
extern void ast_write(uint32_t addr, uint32_t data);
dif_flash_ctrl_state_t flash_state;
dif_pinmux_t pinmux;
dif_uart_t uart0;
#endif

// Tops that split the AST into several bus windows name the register window
// TOP_EARLGREY_AST_CORE_BASE_ADDR; tops with a single window name it
// TOP_EARLGREY_AST_BASE_ADDR.
#ifndef TOP_EARLGREY_AST_CORE_BASE_ADDR
#define TOP_EARLGREY_AST_CORE_BASE_ADDR TOP_EARLGREY_AST_BASE_ADDR
#endif

static_assert(AST_TRIM_MAX_OTP_WORD <
                  kFlashInfoAstCalibrationDataSizeIn32BitWords,
              "The AST configuration map must fit in the calibration data");

// AST configuration map of this top (ast_trim.h), the one the ROM uses.
static const uint32_t kAstTrimFields[] = {AST_TRIM_FIELDS};
static const uint32_t kAstTrimPhases[] = {AST_TRIM_PHASES};

static_assert(ARRAYSIZE(kAstTrimFields) == AST_TRIM_FIELD_COUNT,
              "AST_TRIM_FIELD_COUNT must match AST_TRIM_FIELDS");
static_assert(ARRAYSIZE(kAstTrimPhases) == AST_TRIM_PHASE_COUNT,
              "AST_TRIM_PHASE_COUNT must match AST_TRIM_PHASES");

// Whether to log the AST register writes. Set by `ast_program_init()`, so the
// SRAM programs that call `ast_program_write_fields()` directly do not print
// to their console.
static bool ast_program_verbose;

static void ast_reg_write(uint32_t addr, uint32_t data) {
  if (ast_program_verbose) {
    LOG_INFO("\tAddress = 0x%08x, Data = 0x%08x", addr, data);
  }
  ast_write(addr, data);
}

/**
 * Each field whose group is set in the group valid word is merged into its
 * register, the fields of one register in a phase with a single write, and
 * each phase in which a field is written is followed by its wait.
 *
 * Only the phases from AST_TRIM_MANUF_FIRST_PHASE on are written: the earlier
 * ones configure the entropy source, which the SRAM program start code
 * (sram_start.S, sram_start_no_ast_init.S) has already enabled. Those phases,
 * the jittery clock, the generic patch entries, the sensor sequences and REGAL
 * are left to the ROM, which applies them from OTP on the next boot.
 */
void ast_program_write_fields(const uint32_t *cfg) {
  uint32_t valid = cfg[AST_TRIM_GROUP_VALID_WORD];
  size_t field = 0;
#if AST_TRIM_MANUF_FIRST_PHASE > 0
  field =
      kAstTrimPhases[AST_TRIM_MANUF_FIRST_PHASE - 1] & AST_TRIM_PHASE_END_MASK;
#endif
  for (size_t phase = AST_TRIM_MANUF_FIRST_PHASE; phase < AST_TRIM_PHASE_COUNT;
       ++phase) {
    size_t end = kAstTrimPhases[phase] & AST_TRIM_PHASE_END_MASK;
    uint32_t addr = 0;
    uint32_t reg = 0;
    bool pending = false;
    for (; field < end; ++field) {
      uint32_t e = kAstTrimFields[field];
      if (!bitfield_bit32_read(valid, e >> AST_TRIM_FIELD_GROUP_SHIFT)) {
        continue;
      }
      uint32_t field_addr = TOP_EARLGREY_AST_CORE_BASE_ADDR +
                            (e & AST_TRIM_FIELD_REG_MASK) * sizeof(uint32_t);
      if (!pending || field_addr != addr) {
        if (pending) {
          ast_reg_write(addr, reg);
        }
        addr = field_addr;
        reg = ast_read(addr);
        pending = true;
      }
      uint32_t otp_word =
          (e >> AST_TRIM_FIELD_OTP_WORD_SHIFT) & AST_TRIM_FIELD_OTP_WORD_MASK;
      uint32_t src_lsb =
          (e >> AST_TRIM_FIELD_SRC_LSB_SHIFT) & AST_TRIM_FIELD_BITS_MASK;
      uint32_t dst_lsb =
          (e >> AST_TRIM_FIELD_DST_LSB_SHIFT) & AST_TRIM_FIELD_BITS_MASK;
      uint32_t mask =
          UINT32_MAX >>
          (31 - ((e >> AST_TRIM_FIELD_WIDTH_SHIFT) & AST_TRIM_FIELD_BITS_MASK));
      reg = (reg & ~(mask << dst_lsb)) |
            (((cfg[otp_word] >> src_lsb) & mask) << dst_lsb);
    }
    if (!pending) {
      // No field of the phase is valid: nothing changed, nothing to wait for.
      continue;
    }
    ast_reg_write(addr, reg);
    uint64_t start = ibex_mcycle_read();
    while (ibex_mcycle_read() - start <
           (kAstTrimPhases[phase] >> AST_TRIM_PHASE_SETTLE_SHIFT)) {
    }
  }
}

static status_t setup_uart(bool enable) {
  if (enable) {
    TRY(dif_pinmux_init(
        mmio_region_from_addr(TOP_EARLGREY_PINMUX_AON_BASE_ADDR), &pinmux));
    TRY(dif_pinmux_input_select(&pinmux, kTopEarlgreyPinmuxPeripheralInUart0Rx,
                                kTopEarlgreyPinmuxInselIoc3));
    TRY(dif_pinmux_output_select(&pinmux, kTopEarlgreyPinmuxMioOutIoc3,
                                 kTopEarlgreyPinmuxOutselConstantHighZ));
    TRY(dif_pinmux_output_select(&pinmux, kTopEarlgreyPinmuxMioOutIoc4,
                                 kTopEarlgreyPinmuxOutselUart0Tx));
    TRY(dif_uart_init(mmio_region_from_addr(TOP_EARLGREY_UART0_BASE_ADDR),
                      &uart0));
    TRY(dif_uart_configure(&uart0,
                           (dif_uart_config_t){
                               .baudrate = (uint32_t)kUartBaudrate,
                               .clk_freq_hz = (uint32_t)kClockFreqPeripheralHz,
                               .parity_enable = kDifToggleDisabled,
                               .parity = kDifUartParityEven,
                               .tx_enable = kDifToggleEnabled,
                               .rx_enable = kDifToggleEnabled,
                           }));
    base_uart_stdout(&uart0);
  } else {
    base_uart_stdout(NULL);
  }
  return OK_STATUS();
}

status_t ast_program_init(bool verbose) {
  ast_program_verbose = verbose;
  setup_uart(verbose);
  LOG_INFO("Starting AST config");
  // Initialize the flash_ctrl DIF.
  TRY(dif_flash_ctrl_init_state(
      &flash_state,
      mmio_region_from_addr(TOP_EARLGREY_FLASH_CTRL_CORE_BASE_ADDR)));
  TRY(flash_ctrl_testutils_wait_for_init(&flash_state));

  // Set up parameters for accessing the AST calibration data in flash info page
  // 0.
  TRY(flash_ctrl_testutils_info_region_setup_properties(
      &flash_state, kFlashInfoFieldAstCalibrationData.page,
      kFlashInfoFieldAstCalibrationData.bank,
      kFlashInfoFieldAstCalibrationData.partition,
      (dif_flash_ctrl_region_properties_t){
          .ecc_en = kMultiBitBool4False,
          .high_endurance_en = kMultiBitBool4False,
          .erase_en = kMultiBitBool4True,
          .prog_en = kMultiBitBool4True,
          .rd_en = kMultiBitBool4True,
          .scramble_en = kMultiBitBool4False},
      /*offset=*/NULL));

  return OK_STATUS();
}

status_t ast_program_config(bool verbose) {
  TRY(ast_program_init(verbose));

  // Read AST calibration values from flash.
  LOG_INFO("Reading AST data");
  TRY(flash_ctrl_testutils_wait_for_init(&flash_state));
  uint32_t ast_data[kFlashInfoAstCalibrationDataSizeIn32BitWords];
  TRY(manuf_flash_info_field_read(
      &flash_state, kFlashInfoFieldAstCalibrationData, ast_data,
      kFlashInfoAstCalibrationDataSizeIn32BitWords));

  // Program AST CSRs. The data is copied to OTP later and applied by the ROM
  // on every boot.
  LOG_INFO("Programming the AST fields from phase %u",
           (uint32_t)AST_TRIM_MANUF_FIRST_PHASE);
  ast_program_write_fields(ast_data);

  return OK_STATUS();
}
