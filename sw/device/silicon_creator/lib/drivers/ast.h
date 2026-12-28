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
 * Field table of the AST configuration map (ast_trim.h, AST_TRIM_FIELDS),
 * read by rom_start.S and by `ast_trim_apply()`.
 */
extern const uint32_t kAstTrimFields[];

/**
 * Phase table of the AST configuration map (ast_trim.h, AST_TRIM_PHASES),
 * read by rom_start.S.
 */
extern const uint32_t kAstTrimPhases[];

/**
 * Check that the AST is in the expected state.
 *
 * Unless the life cycle state is TEST or RMA, checks that entropy_src
 * CONF.RNG_FIPS holds the value that rom_start.S selects from OTP:
 * kMultiBitBool4True if CREATOR_SW_CFG_AST_INIT_EN and the RNG_FIPS field of
 * the SKU word in CREATOR_SW_CFG_RESERVED are both kMultiBitBool4True, else
 * kMultiBitBool4False. A difference returns `kErrorAstTrimMismatch`.
 *
 * Unless AST initialization is also disabled in OTP, it then checks that
 * `AST_INIT_DONE` is set and, when the configuration map has a final write,
 * that `ast_trim_apply()` committed it. When the top
 * has the bus windows of the register sequences and OTP does not enable them,
 * the register of the final write must instead still read 0.
 *
 * When the top has the bus windows of the register sequences
 * (`AST_SEQ_ENABLED`), the check sequence of the configuration map is then
 * run with `ast_seq_run()`, if OTP enables the sequences. It may hand blocks
 * over to hardware control, after which the bridge no longer reaches them, so
 * this function must run once per boot. On a top without these bus windows,
 * the sequences cannot run, so an enable field of kMultiBitBool4True returns
 * `kErrorAstSeqOtp`; the other values are checked as `ast_seq_run()` checks
 * them before it skips a sequence.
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
 * Check and complete the AST configuration stored in CREATOR_SW_CFG_AST_CFG.
 *
 * The configuration map of this top (hw/top_earlgrey/ip/ast/data/
 * ast_trim.hjson, generated into ast_trim.h) says which OTP bit-field goes to
 * which AST register bit-field. rom_start.S (and the test ROM) applies it
 * before entropy_src is enabled: each field whose group is enabled in the
 * group valid word is written with a read-modify-write, so register bits
 * without a mapping keep their value. The fields are written in phases, each
 * phase with a valid field followed by the settling wait given in the map,
 * and the jittery clock is enabled after the phase named in the map, unless
 * CREATOR_SW_CFG_JITTER_EN is kMultiBitBool4False. Its setting is then locked
 * with JITTER_REGWEN where the clock manager has it.
 *
 * This function reads the configuration from OTP again and compares every
 * applied field with the AST registers. A difference returns
 * `kErrorAstTrimMismatch` before REGAL is written, so AST_INIT_DONE stays
 * clear. Otherwise every register written by rom_start.S is registered with
 * `sec_mmio_read32()`, so that `sec_mmio_check_values()` checks it later; no
 * sec_mmio write is counted.
 *
 * Every error is returned before the last write of the map (REGAL, or the
 * final write if the map has one). The caller does not need to stop the boot
 * on an error: `ast_check()` then fails in DEV, PROD and PROD_END, and passes
 * in TEST and RMA so that the chip can still be debugged.
 *
 * The generic patch entries from CREATOR_SW_CFG_RESERVED are then applied
 * (an entry is enabled if its width is not 0), REGAL is written, which sets
 * AST_INIT_DONE, and the final settling wait of the map follows. The patch
 * entries are applied after entropy_src is enabled, so they must only change
 * settings that do not affect the entropy source and need no settling wait.
 * An enabled patch entry that names a register that is not a REGAn or is on
 * the deny list of the map, or a field that does not fit in 32 bits, returns
 * `kErrorAstTrimMismatch` before any register is read or written. Every
 * patch entry is read back; if the bits that it sets do not read back,
 * `kErrorAstTrimMismatch` is returned before REGAL is written. A patch entry
 * that targets a register written by rom_start.S also updates the value kept
 * by `sec_mmio`. If the map has a thermal sensor enable and the SKU word of
 * CREATOR_SW_CFG_RESERVED enables it, its bit is set and read back before
 * REGAL is written. When the top has the bus windows of the register
 * sequences, the apply sequence of the map is run next with `ast_seq_run()`,
 * if OTP enables the sequences. If the map has a final write and the AST has
 * its register, that shadowed register is written last; its committed value
 * is also kept for `sec_mmio_check_values()`. When the top has the bus
 * windows, the final write is part of the configuration of the blocks behind
 * them, so it is only done if OTP enables the sequences.
 *
 * Execution and memory: called from `rom_init()` (and from the test ROM)
 * after the C runtime is set up, SRAM is initialized and `sec_mmio_init()`
 * has run. Uses the stack for one copy of CREATOR_SW_CFG_AST_CFG and the
 * 7-word patch table; the map itself is in ROM.
 *
 * @return `kErrorOk`, `kErrorAstTrimMismatch` if a field in the AST
 * registers does not match OTP, a patch entry is invalid or does not read
 * back, or the thermal sensor setting is invalid or does not read back, or
 * an error of `ast_seq_run()`.
 */
OT_WARN_UNUSED_RESULT
rom_error_t ast_trim_apply(void);

/**
 * One op of a register sequence, see `ast_seq_run()`.
 *
 * The sequences of a top are generated from its configuration map into
 * `AST_SEQ_APPLY_OPS` and `AST_SEQ_CHECK_OPS`. An entry is 12 bytes with no
 * padding and no misaligned member.
 */
typedef struct ast_seq_op {
  /**
   * `AST_SEQ_OP_*` in the bits of `AST_SEQ_OP_MASK`, optionally ORed with
   * `AST_SEQ_OP_MASKED`, and the index of the bus window from bit
   * `AST_SEQ_WINDOW_SHIFT`.
   */
  uint8_t op;
  /**
   * `AST_SEQ_GROUP_*`, optionally ORed with `AST_SEQ_NONZERO`, and the group
   * in the group valid word from bit `AST_SEQ_GROUP_SHIFT`.
   */
  uint8_t flags;
  /**
   * Number of registers, `arg` words apart; for a repeat op, the number of
   * repetitions.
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
   * Register address behind the bridge, or CSR offset in the window, in
   * 32-bit words. For a repeat op, the increment of the addresses in each
   * repetition, in words.
   */
  uint8_t addr;
  /**
   * With `count` > 1, the address increment from one register to the next,
   * in words. For a bridge read op with `count` 1, the poll timeout in units
   * of `AST_SEQ_POLL_UNIT_CYCLES`; 0 reads once.
   */
  uint8_t arg;
  /**
   * Value written or expected, when no OTP value is used. With
   * `AST_SEQ_OP_MASKED`, bits [31:16] hold the bits compared by a read op
   * and bits [15:0] the value; otherwise all 32 bits are compared. For a
   * repeat op, the number of ops that follow it and are repeated.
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
 * - `AST_SEQ_OP_BRIDGE_WRITE_RANDOM`: write a register through the bridge
 *   with a value from `rnd_uint32()`, a new one for each register, for
 *   example to seed the PRNG of a block.
 * - `AST_SEQ_OP_BRIDGE_WRITE`: write a register through the bridge.
 * - `AST_SEQ_OP_BRIDGE_READ`: read a register through the bridge and compare
 *   it with the value under the mask, reading again until it matches or the
 *   poll timeout ends.
 * - `AST_SEQ_OP_CSR_READ`: read a CSR of the window and compare it.
 * - `AST_SEQ_OP_CSR_WRITE`: write a CSR of the window once, without reading
 *   it back, for example a write-1-to-clear register.
 * - `AST_SEQ_OP_CSR_WRITE_SHADOWED`: write a shadowed CSR of the window twice
 *   and compare the committed value, which is also registered with sec_mmio.
 * - `AST_SEQ_OP_REPEAT`: run the ops that follow it several times, with
 *   their addresses and OTP bit positions moved in each repetition. Repeat
 *   ops do not nest.
 *
 * The value of any other op is either fixed or a bit-field of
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
 * The sequence only runs if the enable field of the SKU word in
 * CREATOR_SW_CFG_RESERVED (4 bits from `AST_SEQ_ENABLE_SHIFT`) is
 * kMultiBitBool4True. kMultiBitBool4False skips it. 0 (not programmed) also
 * skips it, so that an OTP image without values for these blocks boots, but
 * only if no group in `AST_SEQ_EXPLICIT_GROUPS` is valid; otherwise the chip
 * holds values for the blocks, and 0 returns `kErrorAstSeqOtp`. Any other
 * value returns `kErrorAstSeqOtp`. Before a sequence is skipped, the field is
 * read again; if the two reads differ, a hardened check stops the boot.
 *
 * @param ops Ops of the sequence.
 * @param count Number of entries in `ops`.
 * @param bases Base address of each bus window, followed by those of the other
 * register blocks that the sequence accesses with the CSR ops.
 * @return `kErrorOk`, `kErrorAstSeqOtp` for a value that OTP does not
 * provide or an invalid enable field, `kErrorAstSeqBridge` for a bridge
 * timeout or error, or `kErrorAstSeqCheck` for a register that does not hold
 * the expected value.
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
