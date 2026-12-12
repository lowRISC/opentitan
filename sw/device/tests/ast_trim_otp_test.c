// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdbool.h>
#include <stdint.h>

#include "hw/top_earlgrey/ip/ast/data/ast_trim.h"
#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/ast.h"
#include "sw/device/silicon_creator/lib/drivers/otp.h"

#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"
#include "otp_ctrl_regs.h"

// Tops that split the AST into several bus windows name the register window
// TOP_EARLGREY_AST_CORE_BASE_ADDR; tops with a single window name it
// TOP_EARLGREY_AST_BASE_ADDR.
#ifndef TOP_EARLGREY_AST_CORE_BASE_ADDR
#define TOP_EARLGREY_AST_CORE_BASE_ADDR TOP_EARLGREY_AST_BASE_ADDR
#endif

/**
 * Exercises the OTP -> AST configuration path for the
 * `chip_sw_ast_cfg_otp_debug` DV test. The OTP values are written by the DV
 * environment through backdoor, and AST_INIT_EN is cleared so that the test
 * ROM does not apply them itself.
 *
 * 1. Read back every CREATOR_SW_CFG_AST_CFG word from OTP and log it.
 * 2. Apply the early fields, as rom_start.S does.
 * 3. Apply the configuration with `ast_trim_apply()`, which also compares the
 *    AST registers with OTP.
 * 4. Check the sec_mmio values and write count, as the ROM does.
 * 5. Read back the AST registers of the configuration map and log them.
 *
 * Steps 3 and 4 fail the test if a field differs from OTP, if a register
 * written through sec_mmio no longer holds the written value, or if the write
 * count is not `kAstSecMmioTrimApply`. The logged values are compared against
 * the backdoor pattern in the simulation log or waveform.
 */
OTTF_DEFINE_TEST_CONFIG();

enum {
  kAstCfgWords = OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_SIZE / sizeof(uint32_t),
};

typedef struct field {
  uint8_t otp_word;
  uint8_t reg_idx;
  uint8_t src_lsb;
  uint8_t dst_lsb;
  uint8_t width;
  uint8_t group;
} field_t;

static const field_t kFields[] = {AST_TRIM_FIELDS};

static uint32_t ast_cfg_read(uint32_t word) {
  return otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET +
                    word * sizeof(uint32_t));
}

static uint32_t rega_read(uint32_t idx) {
  return abs_mmio_read32(TOP_EARLGREY_AST_CORE_BASE_ADDR +
                         idx * sizeof(uint32_t));
}

/**
 * The test ROM skips the early fields because AST_INIT_EN is cleared. Apply
 * them as rom_start.S does, so that `ast_trim_apply()` finds them in place.
 */
static void early_fields_apply(void) {
  uint32_t valid = ast_cfg_read(AST_TRIM_GROUP_VALID_WORD);
  if (!bitfield_bit32_read(valid, AST_TRIM_EARLY_GROUP)) {
    return;
  }
  uint32_t word = ast_cfg_read(AST_TRIM_EARLY_OTP_WORD);
  uint32_t reg = rega_read(AST_TRIM_EARLY_REG_IDX) & AST_TRIM_EARLY_KEEP_MASK;
  reg |= ((word >> AST_TRIM_EARLY_F0_SRC_LSB) & AST_TRIM_EARLY_F0_MASK)
         << AST_TRIM_EARLY_F0_DST_LSB;
  reg |= ((word >> AST_TRIM_EARLY_F1_SRC_LSB) & AST_TRIM_EARLY_F1_MASK)
         << AST_TRIM_EARLY_F1_DST_LSB;
  abs_mmio_write32(TOP_EARLGREY_AST_CORE_BASE_ADDR +
                       AST_TRIM_EARLY_REG_IDX * sizeof(uint32_t),
                   reg);
}

bool test_main(void) {
  // `otp_read32()` goes through sec_mmio, which keeps its state in RAM.
  sec_mmio_init();

  for (uint32_t i = 0; i < kAstCfgWords; ++i) {
    LOG_INFO("AST_CFG word %d = 0x%08x", i, ast_cfg_read(i));
  }

  early_fields_apply();
  CHECK(ast_trim_apply() == kErrorOk, "AST configuration differs from OTP");
  SEC_MMIO_WRITE_INCREMENT(kAstSecMmioTrimApply);
  sec_mmio_check_values(/*rnd_offset=*/0);
  sec_mmio_check_counters(/*expected_check_count=*/1);
  LOG_INFO("sec_mmio check passed");

  // Log each register of the map once.
  uint32_t logged[2] = {0, 0};
  for (size_t i = 0; i < ARRAYSIZE(kFields); ++i) {
    uint32_t idx = kFields[i].reg_idx;
    if (bitfield_bit32_read(logged[idx >> 5], idx & 31)) {
      continue;
    }
    logged[idx >> 5] |= 1u << (idx & 31);
    LOG_INFO("REGA%d = 0x%08x", idx, rega_read(idx));
  }
  LOG_INFO("REGA%d = 0x%08x", AST_TRIM_EARLY_REG_IDX,
           rega_read(AST_TRIM_EARLY_REG_IDX));
#ifdef AST_TRIM_FINAL_WRITE_REG_OFFSET
  LOG_INFO("final write register = 0x%08x",
           abs_mmio_read32(TOP_EARLGREY_AST_CORE_BASE_ADDR +
                           AST_TRIM_FINAL_WRITE_REG_OFFSET));
#endif
  return true;
}
