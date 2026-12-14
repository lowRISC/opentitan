// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_AST_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_AST_H_

#include <stddef.h>
#include <stdint.h>

#include "hw/top_earlgrey/ip/ast/data/ast_trim.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/error.h"

#ifdef __cplusplus
extern "C" {
#endif

/**
 * Number of `sec_mmio` writes in `ast_trim_apply()`; the caller adds it
 * with `SEC_MMIO_WRITE_INCREMENT()`. It depends neither on OTP nor on whether
 * `ast_trim_apply()` returns an error.
 */
enum {
  kAstSecMmioTrimApply = AST_TRIM_SEC_MMIO_WRITES,
};

/**
 * Check that the AST is in the expected state.
 *
 * Unless AST initialization is disabled in OTP, or the life cycle state is
 * TEST or RMA, checks that `AST_INIT_DONE` is set and, when the configuration
 * map has a final write, that `ast_trim_apply()` committed it.
 *
 * When the top has the bus windows of the register sequences
 * (`AST_SEQ_ENABLED`), the check sequence of the configuration map is then
 * run with `ast_seq_run()`. It may hand blocks over to hardware control, after
 * which the bridge no longer reaches them, so this function must run once
 * per boot.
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
 * Every error is returned before the last write of the map (REGAL, or the
 * final write if the map has one). The caller does not need to stop the boot
 * on an error: `ast_check()` then fails in DEV, PROD and PROD_END, and passes
 * in TEST and RMA so that the chip can still be debugged.
 *
 * The generic patch entries from CREATOR_SW_CFG_RESERVED are then applied,
 * REGAL is written, which sets AST_INIT_DONE, and the final settling wait of
 * the map follows. When the top has the bus windows of the register
 * sequences, the apply sequence of the map is run next with `ast_seq_run()`.
 * If the map has a final write and the AST has its register, that shadowed
 * register is written last.
 *
 * Execution and memory: called from `rom_init()` (and from the test ROM)
 * after the C runtime is set up, SRAM is initialized and `sec_mmio_init()`
 * has run. Only the TRNG fields that must be in place before entropy_src is
 * enabled are written earlier, by rom_start.S. Uses the stack for one copy of
 * CREATOR_SW_CFG_AST_CFG (read twice into the same buffer) and the 7-word
 * patch table; the map itself is in ROM.
 *
 * The registers of the phases go through `sec_mmio`: each write is read
 * back, and the values are kept for `sec_mmio_check_values()`. Every register
 * of a phase is written once per phase, even when OTP gates all its fields
 * off, so the write count is always `kAstSecMmioTrimApply`. The final write is
 * not counted, but its committed value is also kept for
 * `sec_mmio_check_values()`. A generic patch entry that targets one of these
 * registers updates the value kept by `sec_mmio`.
 *
 * @return `kErrorOk`, `kErrorAstTrimMismatch` if a field in the AST
 * registers does not match OTP, or an error of `ast_seq_run()`.
 */
OT_WARN_UNUSED_RESULT
rom_error_t ast_trim_apply(void);

/**
 * One op of a register sequence, see `ast_seq_run()`.
 *
 * The sequences of a top are generated from its configuration map into
 * `AST_SEQ_APPLY_OPS` and `AST_SEQ_CHECK_OPS`. An entry is 16 bytes with no
 * padding and no misaligned member.
 */
typedef struct ast_seq_op {
  /**
   * `AST_SEQ_OP_*` in the bits of `AST_SEQ_OP_MASK`, and the index of the bus
   * window from bit `AST_SEQ_WINDOW_SHIFT`.
   */
  uint8_t op;
  /**
   * `AST_SEQ_GROUP_*`, optionally ORed with `AST_SEQ_NONZERO`, and the group
   * in the group valid word from bit `AST_SEQ_GROUP_SHIFT`.
   */
  uint8_t flags;
  /**
   * Number of registers, `addr_stride` bytes apart; for a repeat op, the
   * number of repetitions.
   */
  uint8_t count;
  /** Width of the OTP value in bits, 0 to use `value`. */
  uint8_t otp_width;
  /**
   * Bit position in CREATOR_SW_CFG_AST_CFG of the OTP value of the first
   * register; register k uses the bits at `otp_bit + k * otp_width`. For a
   * repeat op, the increment of the OTP bit positions in each repetition.
   */
  uint16_t otp_bit;
  /**
   * Register address behind the bridge, or CSR offset in the window. For a
   * repeat op, the increment of the addresses in each repetition.
   */
  uint16_t addr;
  /** Address increment from one register to the next. */
  uint8_t addr_stride;
  /**
   * Poll timeout of a bridge read in units of `AST_SEQ_POLL_UNIT_CYCLES`; 0
   * reads once.
   */
  uint8_t poll;
  /** Bits compared by the read ops; 0 compares all 32 bits. */
  uint16_t mask;
  /**
   * Value written or expected, when no OTP value is used. For a repeat op,
   * the number of ops that follow it and are repeated.
   */
  uint32_t value;
} ast_seq_op_t;

/**
 * Runs a register sequence.
 *
 * A register sequence configures and checks AST blocks that are not memory
 * mapped: each access to such a block is one transaction issued through the
 * register bridge of a bus window (`AST_SEQ_BRIDGE_*`). The ops, all
 * described by data, are:
 * - `AST_SEQ_OP_BRIDGE_WRITE`: write a register through the bridge.
 * - `AST_SEQ_OP_BRIDGE_READ`: read a register through the bridge and compare
 *   it with the value under the mask, reading again until it matches or the
 *   poll timeout ends.
 * - `AST_SEQ_OP_CSR_READ`: read a CSR of the window and compare it.
 * - `AST_SEQ_OP_CSR_WRITE_SHADOWED`: write a shadowed CSR of the window twice
 *   and compare the committed value.
 * - `AST_SEQ_OP_REPEAT`: run the ops that follow it several times, with
 *   their addresses and OTP bit positions moved in each repetition. Repeat
 *   ops do not nest.
 *
 * The value of an op is either fixed or a bit-field of
 * CREATOR_SW_CFG_AST_CFG, selected by the group mode of the op:
 * - `AST_SEQ_GROUP_NONE`: always used as given.
 * - `AST_SEQ_GROUP_REQUIRE`: OTP value; the group must be valid.
 * - `AST_SEQ_GROUP_SELECT`: OTP value if the group is valid, else `value`.
 * - `AST_SEQ_GROUP_IF`: the op only runs if the group is valid.
 * With `AST_SEQ_NONZERO`, a value of 0 is an error.
 *
 * Any error stops the sequence. All comparisons are hardened, and the loops
 * check their iteration counts.
 *
 * @param ops Ops of the sequence.
 * @param count Number of entries in `ops`.
 * @param bases Base address of each bus window.
 * @return `kErrorOk`, `kErrorAstSeqOtp` for a value that OTP does not
 * provide, `kErrorAstSeqBridge` for a bridge timeout or error, or
 * `kErrorAstSeqCheck` for a register that does not hold the expected value.
 */
OT_WARN_UNUSED_RESULT
rom_error_t ast_seq_run(const ast_seq_op_t *ops, size_t count,
                        const uint32_t *bases);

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
