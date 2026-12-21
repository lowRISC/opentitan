// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "hw/top_earlgrey/ip/ast/data/ast_trim.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/status.h"
#include "sw/device/lib/dif/dif_flash_ctrl.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/flash_ctrl_testutils.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/silicon_creator/manuf/lib/flash_info_fields.h"

#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

OTTF_DEFINE_TEST_CONFIG(.console.test_may_clobber = true);

static uint32_t ast_cfg_data[kFlashInfoAstCalibrationDataSizeIn32BitWords] = {
    0};

// These symbols come from the `ast_program` module.
extern status_t ast_program_config(bool verbose);
extern status_t ast_program_init(bool verbose);
extern dif_flash_ctrl_state_t flash_state;

#ifndef TOP_EARLGREY_AST_CORE_BASE_ADDR
#define TOP_EARLGREY_AST_CORE_BASE_ADDR TOP_EARLGREY_AST_BASE_ADDR
#endif

static const uint32_t kAstTrimFields[] = {AST_TRIM_FIELDS};
static const uint32_t kAstTrimPhases[] = {AST_TRIM_PHASES};

enum {
  kAstRegCount = AST_TRIM_FIELD_REG_MASK + 1,
};

// Light-weight mocking: we export `ast_read` and `ast_write` to the
// `ast_program` module, so that it reads and writes this array instead of the
// AST registers.
static uint32_t ast_regs[kAstRegCount];
static uint32_t ast_regs_init[kAstRegCount];
static bool ast_bad_addr;
uint32_t ast_nr_writes;

static uint32_t *ast_reg(uint32_t addr) {
  uint32_t offset = addr - TOP_EARLGREY_AST_CORE_BASE_ADDR;
  if (addr < TOP_EARLGREY_AST_CORE_BASE_ADDR || offset % sizeof(uint32_t) ||
      offset / sizeof(uint32_t) >= kAstRegCount) {
    ast_bad_addr = true;
    return &ast_regs[0];
  }
  return &ast_regs[offset / sizeof(uint32_t)];
}

uint32_t ast_read(uint32_t addr) { return *ast_reg(addr); }

void ast_write(uint32_t addr, uint32_t data) {
  *ast_reg(addr) = data;
  ast_nr_writes += 1;
}

/**
 * Reset the registers and the count between tests.
 */
static void test_state_reset(void) {
  for (size_t i = 0; i < kAstRegCount; ++i) {
    ast_regs_init[i] = 0xa5a5a5a5 ^ (i * 0x01010101);
    ast_regs[i] = ast_regs_init[i];
  }
  ast_bad_addr = false;
  ast_nr_writes = 0;
}

/**
 * Checks the AST registers after `ast_program_config()`.
 *
 * Every valid field from phase AST_TRIM_MANUF_FIRST_PHASE on holds its value
 * from the calibration data; every other register bit keeps its value.
 */
static status_t check_regs(uint32_t valid) {
  uint32_t written[kAstRegCount] = {0};
  size_t first = 0;
#if AST_TRIM_MANUF_FIRST_PHASE > 0
  first =
      kAstTrimPhases[AST_TRIM_MANUF_FIRST_PHASE - 1] & AST_TRIM_PHASE_END_MASK;
#endif
  for (size_t i = first; i < AST_TRIM_FIELD_COUNT; ++i) {
    uint32_t e = kAstTrimFields[i];
    if (!bitfield_bit32_read(valid, e >> AST_TRIM_FIELD_GROUP_SHIFT)) {
      continue;
    }
    uint32_t reg = e & AST_TRIM_FIELD_REG_MASK;
    uint32_t otp_word =
        (e >> AST_TRIM_FIELD_OTP_WORD_SHIFT) & AST_TRIM_FIELD_OTP_WORD_MASK;
    uint32_t src_lsb =
        (e >> AST_TRIM_FIELD_SRC_LSB_SHIFT) & AST_TRIM_FIELD_BITS_MASK;
    uint32_t dst_lsb =
        (e >> AST_TRIM_FIELD_DST_LSB_SHIFT) & AST_TRIM_FIELD_BITS_MASK;
    uint32_t mask =
        UINT32_MAX >>
        (31 - ((e >> AST_TRIM_FIELD_WIDTH_SHIFT) & AST_TRIM_FIELD_BITS_MASK));
    TRY_CHECK(((ast_regs[reg] >> dst_lsb) & mask) ==
              ((ast_cfg_data[otp_word] >> src_lsb) & mask));
    written[reg] |= mask << dst_lsb;
  }
  for (size_t i = 0; i < kAstRegCount; ++i) {
    TRY_CHECK((ast_regs[i] & ~written[i]) == (ast_regs_init[i] & ~written[i]));
  }
  TRY_CHECK(!ast_bad_addr);
  return OK_STATUS();
}

/**
 * Erase the INFO page containing the AST calibration data.
 */
static status_t erase_page(void) {
  dif_flash_ctrl_device_info_t device_info = dif_flash_ctrl_get_device_info();
  uint32_t byte_address =
      (kFlashInfoFieldAstCalibrationData.page * device_info.bytes_per_page);

  return flash_ctrl_testutils_erase_page(
      &flash_state, byte_address, kFlashInfoFieldAstCalibrationData.partition,
      kDifFlashCtrlPartitionTypeInfo);
}

/**
 * Program a blob into the AST calibration info page.
 */
static status_t program_page(uint32_t valid) {
  dif_flash_ctrl_device_info_t device_info = dif_flash_ctrl_get_device_info();
  uint32_t byte_address =
      (kFlashInfoFieldAstCalibrationData.page * device_info.bytes_per_page) +
      kFlashInfoFieldAstCalibrationData.byte_offset;

  // Set dummy AST values for testing.
  for (size_t i = 0; i < ARRAYSIZE(ast_cfg_data); ++i) {
    ast_cfg_data[i] = 0x9e3779b9 * (i + 1);
  }
  ast_cfg_data[AST_TRIM_GROUP_VALID_WORD] = valid;

  // The AST blob is 1 count word plus 2 additional words for every <count>.
  return flash_ctrl_testutils_write(
      &flash_state, byte_address, kFlashInfoFieldAstCalibrationData.partition,
      ast_cfg_data, kDifFlashCtrlPartitionTypeInfo,
      kFlashInfoAstCalibrationDataSizeIn32BitWords);
}

static status_t program_and_check(uint32_t valid) {
  TRY(erase_page());
  test_state_reset();
  TRY(program_page(valid));
  TRY(ast_program_config(true));
  TRY(check_regs(valid));
  return OK_STATUS();
}

static status_t execute_test(void) {
  LOG_INFO("Initialize");
  TRY(ast_program_init(true));
  LOG_INFO(
      "Erase and program a sample blob into the INFO page, and verify AST "
      "programming.");
  // All groups valid: every field from AST_TRIM_MANUF_FIRST_PHASE on is
  // written, nothing else.
  TRY(program_and_check(UINT32_MAX));
  TRY_CHECK(ast_nr_writes > 0);
  // No group valid: no register is written.
  TRY(program_and_check(0));
  TRY_CHECK(ast_nr_writes == 0);
  return OK_STATUS();
}

bool test_main(void) {
  // Run once just to get the flash controller initialzed.
  status_t sts = execute_test();
  LOG_INFO("result = %r", sts);
  return status_ok(sts);
}
