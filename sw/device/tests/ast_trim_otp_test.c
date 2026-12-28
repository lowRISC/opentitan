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
 * 2. Apply the fields of the configuration map, as rom_start.S does.
 * 3. Complete the configuration with `ast_trim_apply()`, which also compares
 *    the AST registers with OTP and registers them with sec_mmio.
 * 4. Check the sec_mmio values, as the ROM does.
 * 5. Read back the AST registers of the configuration map and log them.
 *
 * Steps 3 and 4 fail the test if a field differs from OTP or if a register
 * registered with sec_mmio no longer holds its value. The logged values are
 * compared against the backdoor pattern in the simulation log or waveform.
 */
OTTF_DEFINE_TEST_CONFIG();

enum {
  kAstCfgWords = OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_SIZE / sizeof(uint32_t),
};

static uint32_t ast_cfg_read(uint32_t word) {
  return otp_read32(OTP_CTRL_PARAM_CREATOR_SW_CFG_AST_CFG_OFFSET +
                    word * sizeof(uint32_t));
}

static uint32_t rega_read(uint32_t idx) {
  return abs_mmio_read32(TOP_EARLGREY_AST_CORE_BASE_ADDR +
                         idx * sizeof(uint32_t));
}

static uint32_t field_get(uint32_t entry, uint32_t shift) {
  return (entry >> shift) & AST_TRIM_FIELD_BITS_MASK;
}

/**
 * The test ROM skips the configuration map because AST_INIT_EN is cleared.
 * Apply its fields in the order of rom_start.S, one read-modify-write each
 * and without the settling waits, so that `ast_trim_apply()` finds them in
 * place.
 */
static void fields_apply(void) {
  uint32_t valid = ast_cfg_read(AST_TRIM_GROUP_VALID_WORD);
  for (size_t i = 0; i < AST_TRIM_FIELD_COUNT; ++i) {
    uint32_t e = kAstTrimFields[i];
    if (!bitfield_bit32_read(valid, e >> AST_TRIM_FIELD_GROUP_SHIFT)) {
      continue;
    }
    uint32_t idx = e & AST_TRIM_FIELD_REG_MASK;
    uint32_t word = ast_cfg_read((e >> AST_TRIM_FIELD_OTP_WORD_SHIFT) &
                                 AST_TRIM_FIELD_OTP_WORD_MASK);
    uint32_t src_lsb = field_get(e, AST_TRIM_FIELD_SRC_LSB_SHIFT);
    uint32_t dst_lsb = field_get(e, AST_TRIM_FIELD_DST_LSB_SHIFT);
    uint32_t mask =
        UINT32_MAX >> (31 - field_get(e, AST_TRIM_FIELD_WIDTH_SHIFT));
    uint32_t reg = rega_read(idx) & ~(mask << dst_lsb);
    reg |= ((word >> src_lsb) & mask) << dst_lsb;
    abs_mmio_write32(TOP_EARLGREY_AST_CORE_BASE_ADDR + idx * sizeof(uint32_t),
                     reg);
  }
}

bool test_main(void) {
  // `otp_read32()` goes through sec_mmio, which keeps its state in RAM.
  sec_mmio_init();

  for (uint32_t i = 0; i < kAstCfgWords; ++i) {
    LOG_INFO("AST_CFG word %d = 0x%08x", i, ast_cfg_read(i));
  }

  fields_apply();
  CHECK(ast_trim_apply() == kErrorOk, "AST configuration differs from OTP");
  sec_mmio_check_values(/*rnd_offset=*/0);
  sec_mmio_check_counters(/*expected_check_count=*/1);
  LOG_INFO("sec_mmio check passed");

  // Log each register of the map once.
  const uint32_t regs[2] = {AST_TRIM_REGS_LO, AST_TRIM_REGS_HI};
  for (uint32_t idx = 0; idx < 2 * 32; ++idx) {
    if (bitfield_bit32_read(regs[idx >> 5], idx & 31)) {
      LOG_INFO("REGA%d = 0x%08x", idx, rega_read(idx));
    }
  }
#ifdef AST_TRIM_FINAL_WRITE_REG_OFFSET
  LOG_INFO("final write register = 0x%08x",
           abs_mmio_read32(TOP_EARLGREY_AST_CORE_BASE_ADDR +
                           AST_TRIM_FINAL_WRITE_REG_OFFSET));
#endif
  return true;
}
