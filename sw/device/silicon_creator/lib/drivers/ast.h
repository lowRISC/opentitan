// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_AST_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_AST_H_

#include "hw/top_earlgrey/ip/ast/data/ast_trim.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/error.h"

#ifdef __cplusplus
extern "C" {
#endif

/**
 * Number of `sec_mmio` writes in `ast_trim_apply()`; the caller adds it
 * with `SEC_MMIO_WRITE_INCREMENT()`. It does not depend on OTP.
 */
enum {
#ifdef AST_TRIM_FINAL_WRITE_REG_OFFSET
  kAstSecMmioTrimApply = AST_TRIM_SEC_MMIO_WRITES + 1,
#else
  kAstSecMmioTrimApply = AST_TRIM_SEC_MMIO_WRITES,
#endif
};

/**
 * Check that the AST is in the expected state.
 *
 * Unless AST initialization is disabled in OTP, or the life cycle state is
 * TEST or RMA, checks that `AST_INIT_DONE` is set and, when the configuration
 * map has a final write, that `ast_trim_apply()` committed it.
 *
 * @param lc_state The current life cycle state.
 *
 * @return an error if the AST is not in the expected state.
 */
OT_WARN_UNUSED_RESULT
rom_error_t ast_check(lifecycle_state_t lc_state);

/**
 * Reports whether the AST has been initialized and the `AST_INIT_DONE`
 * flag is set.
 *
 * @return a hardened bool representing the state of `AST_INIT_DONE`.
 */
OT_WARN_UNUSED_RESULT
hardened_bool_t ast_init_done(void);

/**
 * Apply the AST configuration stored in CREATOR_SW_CFG_AST_CFG to the AST
 * registers.
 *
 * The configuration map of this top (hw/top_earlgrey/ip/ast/data/
 * ast_trim.hjson, generated into ast_trim.h) says which OTP bit-field goes to
 * which AST register bit-field. Each field whose group is enabled in the
 * group valid word is written with a read-modify-write, so register bits
 * without a mapping keep their value. The fields are written in phases, each
 * followed by the settling wait given in the map. The jittery clock is
 * enabled after the phase named in the map, unless CREATOR_SW_CFG_JITTER_EN
 * is kMultiBitBool4False, and its setting is then locked with JITTER_REGWEN
 * where the clock manager has it.
 *
 * After the last phase, the configuration is read from OTP again and every
 * applied field, including the early fields written by rom_start.S, is
 * compared with the AST registers. A difference returns
 * `kErrorAstTrimMismatch` before REGAL is written, so AST_INIT_DONE stays
 * clear.
 *
 * The generic patch entries from CREATOR_SW_CFG_RESERVED are then applied,
 * REGAL is written, which sets AST_INIT_DONE, and the final settling wait of
 * the map follows. If the map has a final write and the AST has its register,
 * that shadowed register is written last.
 *
 * Execution and memory: called from `rom_init()` (and from the test ROM)
 * after the C runtime is set up, SRAM is initialized and `sec_mmio_init()`
 * has run. Only the TRNG fields that must be in place before entropy_src is
 * enabled are written earlier, by rom_start.S. Uses the stack for one copy of
 * CREATOR_SW_CFG_AST_CFG (read twice into the same buffer) and the 7-word
 * patch table; the map itself is in ROM.
 *
 * The registers of the phases and the final write go through `sec_mmio`:
 * each write is read back, and the values are kept for
 * `sec_mmio_check_values()`. Every register of a phase is written once per
 * phase, even when OTP gates all its fields off, so the write count is always
 * `kAstSecMmioTrimApply`. A generic patch entry that targets one of these
 * registers updates the value kept by `sec_mmio`.
 *
 * @return `kErrorOk`, or `kErrorAstTrimMismatch` if a field in the AST
 * registers does not match OTP.
 */
OT_WARN_UNUSED_RESULT
rom_error_t ast_trim_apply(void);

/**
 * Conditionally patch the AST registers using data stored in an info partition
 * used to store manufacturing information.
 *
 * The patch is skipped if any of the first to AST words stored in the info
 * partition are equivalent to 0 or UINT32_MAX.
 *
 * This function also calls `ast_check()` before returning.
 *
 * @param lc_state The current life cycle state.
 *
 * @return an error if the AST is not in the expected state.
 */
OT_WARN_UNUSED_RESULT
rom_error_t ast_patch(lifecycle_state_t lc_state);

#ifdef __cplusplus
}
#endif

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_AST_H_
