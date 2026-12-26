// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/drivers/hmac.h"

#include "hw/top/dt/hmac.h"
#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/crc32.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/crypto/drivers/rv_core_ibex.h"
#include "sw/device/lib/crypto/impl/status.h"
#include "sw/device/lib/crypto/include/integrity.h"

#include "hw/top/hmac_regs.h"  // Generated.

// Module ID for status codes.
#define MODULE_ID MAKE_MODULE_ID('d', 'h', 'm')

static const dt_hmac_t kHmacDt = kDtHmac;

static inline uint32_t hmac_base(void) {
  return dt_hmac_primary_reg_block(kHmacDt);
}

OT_ASSERT_ENUM_VALUE(HMAC_KEY_1_REG_OFFSET, HMAC_KEY_0_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_2_REG_OFFSET, HMAC_KEY_1_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_3_REG_OFFSET, HMAC_KEY_2_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_4_REG_OFFSET, HMAC_KEY_3_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_5_REG_OFFSET, HMAC_KEY_4_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_6_REG_OFFSET, HMAC_KEY_5_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_7_REG_OFFSET, HMAC_KEY_6_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_8_REG_OFFSET, HMAC_KEY_7_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_9_REG_OFFSET, HMAC_KEY_8_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_10_REG_OFFSET, HMAC_KEY_9_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_11_REG_OFFSET, HMAC_KEY_10_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_12_REG_OFFSET, HMAC_KEY_11_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_13_REG_OFFSET, HMAC_KEY_12_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_14_REG_OFFSET, HMAC_KEY_13_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_15_REG_OFFSET, HMAC_KEY_14_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_16_REG_OFFSET, HMAC_KEY_15_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_17_REG_OFFSET, HMAC_KEY_16_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_18_REG_OFFSET, HMAC_KEY_17_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_19_REG_OFFSET, HMAC_KEY_18_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_20_REG_OFFSET, HMAC_KEY_19_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_21_REG_OFFSET, HMAC_KEY_20_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_22_REG_OFFSET, HMAC_KEY_21_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_23_REG_OFFSET, HMAC_KEY_22_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_24_REG_OFFSET, HMAC_KEY_23_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_25_REG_OFFSET, HMAC_KEY_24_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_26_REG_OFFSET, HMAC_KEY_25_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_27_REG_OFFSET, HMAC_KEY_26_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_28_REG_OFFSET, HMAC_KEY_27_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_29_REG_OFFSET, HMAC_KEY_28_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_30_REG_OFFSET, HMAC_KEY_29_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_KEY_31_REG_OFFSET, HMAC_KEY_30_REG_OFFSET + 4);

OT_ASSERT_ENUM_VALUE(HMAC_DIGEST_1_REG_OFFSET, HMAC_DIGEST_0_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_DIGEST_2_REG_OFFSET, HMAC_DIGEST_1_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_DIGEST_3_REG_OFFSET, HMAC_DIGEST_2_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_DIGEST_4_REG_OFFSET, HMAC_DIGEST_3_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_DIGEST_5_REG_OFFSET, HMAC_DIGEST_4_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_DIGEST_6_REG_OFFSET, HMAC_DIGEST_5_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_DIGEST_7_REG_OFFSET, HMAC_DIGEST_6_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_DIGEST_8_REG_OFFSET, HMAC_DIGEST_7_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_DIGEST_9_REG_OFFSET, HMAC_DIGEST_8_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_DIGEST_10_REG_OFFSET, HMAC_DIGEST_9_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_DIGEST_11_REG_OFFSET, HMAC_DIGEST_10_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_DIGEST_12_REG_OFFSET, HMAC_DIGEST_11_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_DIGEST_13_REG_OFFSET, HMAC_DIGEST_12_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_DIGEST_14_REG_OFFSET, HMAC_DIGEST_13_REG_OFFSET + 4);
OT_ASSERT_ENUM_VALUE(HMAC_DIGEST_15_REG_OFFSET, HMAC_DIGEST_14_REG_OFFSET + 4);

enum {
  /* The beginning of the address space of HMAC. */
  /* Timeout value for the polling
   * As min 3 clock cycles are required to perform a read access to the STATUS
   * hmac_idle register. And as we should observe 240 cycles (80 for the inner
   * key, 80 for the outer key, and 80 for the result of the first round), plus
   * 80 for msg itself -> 360 cycles in total as max (when HMAC is enabled).
   * Which means, 360/3=120 loops before having the IDLE state.
   * Let's take a large margin and consider that 200 loops are enough.
   */
  kNumIterTimeout = 200,
};

/**
 * Digest size selector values.
 *
 * These values can be directly written into the configuration register.
 */
typedef enum hmac_digest_length {
  kDigestLengthSha256 = HMAC_CFG_DIGEST_SIZE_VALUE_SHA2_256,
  kDigestLengthSha384 = HMAC_CFG_DIGEST_SIZE_VALUE_SHA2_384,
  kDigestLengthSha512 = HMAC_CFG_DIGEST_SIZE_VALUE_SHA2_512,
} hmac_digest_length_t;

/**
 * Key length selector values.
 *
 * These values can be directly written into the configuration register.
 *
 * As per the HMAC documentation, the key length can also be between these
 * values; in this case, select the next size up and pad with zeroes.
 */
typedef enum hmac_key_length {
  kKeyLength128 = HMAC_CFG_KEY_LENGTH_VALUE_KEY_128,
  kKeyLength256 = HMAC_CFG_KEY_LENGTH_VALUE_KEY_256,
  kKeyLength384 = HMAC_CFG_KEY_LENGTH_VALUE_KEY_384,
  kKeyLength512 = HMAC_CFG_KEY_LENGTH_VALUE_KEY_512,
  kKeyLength1024 = HMAC_CFG_KEY_LENGTH_VALUE_KEY_1024,
  kKeyLengthNone = HMAC_CFG_KEY_LENGTH_VALUE_KEY_NONE,
} hmac_key_length_t;

static void sha2_init(hmac_digest_length_t digest_len, hmac_ctx_t *ctx);

/**
 * Wait until HMAC becomes idle.
 *
 * It returns error if HMAC HWIP becomes idle without firing `hmac_done`
 * interrupt.
 *
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT
static status_t hmac_idle_wait(void) {
  // Initialize `status = 0` so that the loop starts with the assumption
  // that HMAC is not idle.
  uint32_t status = 0;
  uint32_t attempt_cnt = 0;
  const uint32_t kBase = hmac_base();
  while (bitfield_bit32_read(status, HMAC_STATUS_HMAC_IDLE_BIT) == 0) {
    status = abs_mmio_read32(kBase + HMAC_STATUS_REG_OFFSET);
    attempt_cnt++;
    if (attempt_cnt >= kNumIterTimeout) {
      return OTCRYPTO_FATAL_ERR;
    }
  }
  HARDENED_CHECK_EQ(status, HMAC_STATUS_REG_RESVAL);

  // Verify that HMAC HWIP did not raise `hmac_err` and raised `hmac_done`.
  uint32_t intr_state = abs_mmio_read32(kBase + HMAC_INTR_STATE_REG_OFFSET);
  if (bitfield_bit32_read(intr_state, HMAC_INTR_STATE_HMAC_ERR_BIT)) {
    abs_mmio_write32(kBase + HMAC_INTR_STATE_REG_OFFSET, intr_state);
    return OTCRYPTO_RECOV_ERR;
  }
  if (bitfield_bit32_read(intr_state, HMAC_INTR_STATE_HMAC_DONE_BIT) == 0) {
    return OTCRYPTO_FATAL_ERR;
  }
  HARDENED_CHECK_EQ(
      bitfield_bit32_read(launder32(intr_state), HMAC_INTR_STATE_HMAC_DONE_BIT),
      true);
  HARDENED_CHECK_EQ(
      bitfield_bit32_read(launder32(intr_state), HMAC_INTR_STATE_HMAC_ERR_BIT),
      false);

  // Clear only the `hmac_done` interrupt here so that `hmac_verify()` can
  // independently check that `hmac_err` is not set.
  abs_mmio_write32(
      kBase + HMAC_INTR_STATE_REG_OFFSET,
      bitfield_bit32_write(0, HMAC_INTR_STATE_HMAC_DONE_BIT, true));
  return OTCRYPTO_OK;
}

/**
 * Verify the configuration, error code, status, and message length registers
 * from the HMAC block.
 *
 * @param cfg Expected configuration register value.
 * @param msg_len_bits Expected message length in bits.
 */
static void hmac_verify(uint32_t cfg, uint64_t msg_len_bits) {
  const uint32_t kBase = hmac_base();
  HARDENED_CHECK_EQ(abs_mmio_read32(kBase + HMAC_CFG_REG_OFFSET),
                    launder32(cfg));
  HARDENED_CHECK_EQ(
      bitfield_bit32_read(abs_mmio_read32(kBase + HMAC_INTR_STATE_REG_OFFSET),
                          HMAC_INTR_STATE_HMAC_ERR_BIT),
      false);
  HARDENED_CHECK_EQ(abs_mmio_read32(kBase + HMAC_STATUS_REG_OFFSET),
                    HMAC_STATUS_REG_RESVAL);
  HARDENED_CHECK_EQ(abs_mmio_read32(kBase + HMAC_MSG_LENGTH_LOWER_REG_OFFSET),
                    (uint32_t)msg_len_bits);
  HARDENED_CHECK_EQ(abs_mmio_read32(kBase + HMAC_MSG_LENGTH_UPPER_REG_OFFSET),
                    (uint32_t)(msg_len_bits >> 32));
}

/**
 * Clear the state of HMAC HWIP so that further driver calls can use it.
 *
 * This function cannot force stop HMAC HWIP, and ongoing operations will not
 * simply stop by deasserting `sha_en` bit. Instead it should be used after
 * HMAC HWIP indicates that it is idle (see `hmac_idle_wait`).
 *
 * It also clears the internal state of HMAC HWIP by overwriting sensitive
 * values with 1s.
 *
 * @return Result of the operation.
 */
/**
 * Ensures the HMAC core is idle and `cfg_block` is released before clearing
 * configuration registers.
 */
static void hmac_force_idle(void) {
  uint32_t status = abs_mmio_read32(hmac_base() + HMAC_STATUS_REG_OFFSET);
  if (bitfield_bit32_read(status, HMAC_STATUS_HMAC_IDLE_BIT)) {
    return;
  }

  uint32_t cmd =
      bitfield_bit32_write(HMAC_CMD_REG_RESVAL, HMAC_CMD_HASH_PROCESS_BIT, 1);
  abs_mmio_write32(hmac_base() + HMAC_CMD_REG_OFFSET, cmd);

  enum { kHmacClearMaxAttempts = 256 };
  for (uint32_t i = 0; i < kHmacClearMaxAttempts; i++) {
    status = abs_mmio_read32(hmac_base() + HMAC_STATUS_REG_OFFSET);
    if (bitfield_bit32_read(status, HMAC_STATUS_HMAC_IDLE_BIT)) {
      return;
    }
  }

  cmd = bitfield_bit32_write(HMAC_CMD_REG_RESVAL, HMAC_CMD_HASH_STOP_BIT, 1);
  abs_mmio_write32(hmac_base() + HMAC_CMD_REG_OFFSET, cmd);
}

static status_t clear(void) {
  hmac_force_idle();

  // Do not clear the config yet, we just need to deassert sha_en, see #23014.
  uint32_t cfg = abs_mmio_read32(hmac_base() + HMAC_CFG_REG_OFFSET);
  cfg = bitfield_bit32_write(cfg, HMAC_CFG_SHA_EN_BIT, false);
  abs_mmio_write32(hmac_base() + HMAC_CFG_REG_OFFSET, cfg);

  // Clear any pending interrupts.
  abs_mmio_write32(hmac_base() + HMAC_INTR_STATE_REG_OFFSET, UINT32_MAX);

  // Use a random value from EDN to wipe HMAC.
  abs_mmio_write32(hmac_base() + HMAC_WIPE_SECRET_REG_OFFSET,
                   (uint32_t)ibex_rnd32_read());
  return LAUNDERED_OTCRYPTO_OK;
}

/**
 * Hardware wipe guard.
 */
OT_USED static void hmac_wipe_guard(uint32_t *dummy) {
  (void)dummy;
  (void)clear();
}

static_assert(sizeof(hmac_key_t) % sizeof(uint32_t) == 0,
              "Size of `hmac_key_t` must be a multiple of the word size");
static_assert(sizeof(hmac_ctx_t) % sizeof(uint32_t) == 0,
              "Size of `hmac_ctx_t` must be a multiple of the word size");

/**
 * HMAC key cleanup guard.
 */
OT_USED static void hmac_key_shred(hmac_key_t *key) {
  hardened_memshred((uint32_t *)key, sizeof(*key) / sizeof(uint32_t));
}

/**
 * HMAC context cleanup guard.
 *
 * `hmac_final` wipes the context on success, which leaves `cfg_reg` at zero.
 * The guard then has nothing left to do.
 */
OT_USED static void hmac_ctx_shred(hmac_ctx_t *ctx) {
  if (launder32(ctx->cfg_reg) != 0) {
    hardened_memshred((uint32_t *)ctx, sizeof(*ctx) / sizeof(uint32_t));
  }
}

/**
 * Padded key block cleanup guard.
 */
OT_USED static void key_pad_shred(uint32_t (*key_pad)[kHmacMaxBlockWords]) {
  hardened_memshred(*key_pad, kHmacMaxBlockWords);
}

/**
 * Inner digest cleanup guard.
 */
OT_USED static void digest_shred(uint32_t (*digest)[kHmacMaxDigestWords]) {
  hardened_memshred(*digest, kHmacMaxDigestWords);
}

/**
 * Write given key to HMAC HWIP.
 *
 * This function does not return error, so it is the responsibility of the
 * caller to check that `key` and `key_len` are correctly set. Moreover, the
 * caller must ensure that HMAC HWIP is in an idle state that accepts writing
 * key words.
 *
 * The key may be NULL.
 *
 * @param key The buffer that points to the hmac_key_t key structure.
 * @return Result of the operation.
 */
static status_t key_write(const hmac_key_t *key) {
  if (launderw((ot_word_t)key) != 0) {
    uintptr_t key_reg = hmac_base() + HMAC_KEY_0_REG_OFFSET;
    HARDENED_TRY(
        hardened_memcpy((uint32_t *)key_reg, key->key_block, key->key_len));
    // We only check the integrity of the key when entering the CryptoLib. This
    // check here will catch any manipulations of the key or the pointer to the
    // key that might have happened in the meanwhile. We do it at this point as
    // the key just got written into the HMAC core in the `hardened_memcpy()`
    // above.
    if (launder32(key->key_len) != 0) {
      HARDENED_CHECK_EQ(hmac_key_integrity_checksum_check(key),
                        kHardenedBoolTrue);
    } else {
      HARDENED_CHECK_EQ(key->key_len, 0);
    }
  } else {
    HARDENED_CHECK_EQ(key, NULL);
  }

  return OTCRYPTO_OK;
}

/**
 * Checks that the HMAC block is idle and returns an error otherwise.
 *
 * @return OK if the block is idle, OTCRYPTO_RECOV_ERR otherwise.
 */
static status_t ensure_idle(void) {
  uint32_t status = abs_mmio_read32(hmac_base() + HMAC_STATUS_REG_OFFSET);
  if (bitfield_bit32_read(status, HMAC_STATUS_HMAC_IDLE_BIT) == 0) {
    return OTCRYPTO_RECOV_ERR;
  }
  uint32_t intr_state =
      abs_mmio_read32(hmac_base() + HMAC_INTR_STATE_REG_OFFSET);
  if (bitfield_bit32_read(intr_state, HMAC_INTR_STATE_HMAC_ERR_BIT)) {
    return OTCRYPTO_RECOV_ERR;
  }
  return OTCRYPTO_OK;
}

/**
 * Resume a streaming operation from a saved context.
 *
 * @param ctx Context object from which to restore.
 * @return Result of the operation.
 */
static status_t context_restore(hmac_ctx_t *ctx) {
  // Check that the block is idle and has no pending error interrupt.
  HARDENED_TRY(ensure_idle());

  // The previous caller should have left it clean, but it doesn't hurt to
  // clear again.
  HARDENED_TRY(clear());

  const uint32_t kBase = hmac_base();

  // Restore CFG register from `ctx->cfg_reg`. We need to keep `sha_en` low
  // until context is restored, see #23014.
  uint32_t cfg = bitfield_bit32_write(ctx->cfg_reg, HMAC_CFG_SHA_EN_BIT, false);
  abs_mmio_write32(kBase + HMAC_CFG_REG_OFFSET, cfg);

  // Write to KEY registers for HMAC operations. If the operation is SHA-2,
  // `key_len` is 0 or the hardware ignores the KEY registers.
  HARDENED_TRY(key_write(&ctx->key));

  uint32_t cmd = HMAC_CMD_REG_RESVAL;
  // Decide if we need to invoke `start` or `continue` command.
  if (ctx->upper == 0 && ctx->lower == 0) {
    cmd = bitfield_bit32_write(cmd, HMAC_CMD_HASH_START_BIT, 1);
  } else {
    cmd = bitfield_bit32_write(cmd, HMAC_CMD_HASH_CONTINUE_BIT, 1);

    // For SHA-256 and HMAC-256, we do not need to write to the second half of
    // DIGEST registers, but we do it anyway to keep the driver simple.
    HARDENED_TRY(hardened_memcpy((uint32_t *)(kBase + HMAC_DIGEST_0_REG_OFFSET),
                                 ctx->H, kHmacMaxDigestWords));
    abs_mmio_write32(kBase + HMAC_MSG_LENGTH_LOWER_REG_OFFSET, ctx->lower);
    abs_mmio_write32(kBase + HMAC_MSG_LENGTH_UPPER_REG_OFFSET, ctx->upper);
    HARDENED_CHECK_EQ(abs_mmio_read32(kBase + HMAC_MSG_LENGTH_LOWER_REG_OFFSET),
                      launder32(ctx->lower));
    HARDENED_CHECK_EQ(abs_mmio_read32(kBase + HMAC_MSG_LENGTH_UPPER_REG_OFFSET),
                      launder32(ctx->upper));
  }

  // We could not set `sha_en` before updating context registers (see #23014).
  // Now that context registers are restored, enable `sha_en`.
  cfg = bitfield_bit32_write(cfg, HMAC_CFG_SHA_EN_BIT, true);
  abs_mmio_write32(kBase + HMAC_CFG_REG_OFFSET, cfg);
  HARDENED_CHECK_EQ(abs_mmio_read32(kBase + HMAC_CFG_REG_OFFSET),
                    launder32(ctx->cfg_reg));
  HARDENED_CHECK_EQ(
      bitfield_bit32_read(abs_mmio_read32(kBase + HMAC_INTR_STATE_REG_OFFSET),
                          HMAC_INTR_STATE_HMAC_ERR_BIT),
      false);

  // Now we can finally write the command to the register to actually issue
  // `start` or `continue`.
  abs_mmio_write32(kBase + HMAC_CMD_REG_OFFSET, cmd);

  return OTCRYPTO_OK;
}

/**
 * Save the context from HMAC HWIP into `ctx` object.
 *
 * This function should be called only after `stop` command is invoked and
 * HMAC HWIP is idle.
 *
 * @param[out] ctx Context to which values are written.
 * @return Result of the operation.
 */
static status_t context_save(hmac_ctx_t *ctx) {
  // For SHA-256 and HMAC-256, we do not need to save to the second half of
  // DIGEST registers, but we do it anyway to keep the driver simple.
  HARDENED_TRY(hardened_memcpy(
      ctx->H, (const uint32_t *)(hmac_base() + HMAC_DIGEST_0_REG_OFFSET),
      kHmacMaxDigestWords));
  ctx->lower = abs_mmio_read32(hmac_base() + HMAC_MSG_LENGTH_LOWER_REG_OFFSET);
  ctx->upper = abs_mmio_read32(hmac_base() + HMAC_MSG_LENGTH_UPPER_REG_OFFSET);

  return OTCRYPTO_OK;
}

/**
 * Wipes the ctx struct by replacing sensitive data with randomness from the
 * Ibex EDN interface. Non-sensitive variables are zeroized.
 *
 * @param[out] ctx Initialized context object for SHA2/HMAC-SHA2 operations.
 * @return Result of the operation.
 */
static status_t hmac_context_wipe(hmac_ctx_t *ctx) {
  // Randomize sensitive data.
  hardened_memshred(ctx->key.key_block, kHmacMaxBlockWords);
  hardened_memshred(ctx->H, kHmacMaxDigestWords);
  hardened_memshred((uint32_t *)(ctx->partial_block),
                    kHmacMaxBlockBytes / sizeof(uint32_t));
  // Zero the remaining ctx fields.
  ctx->cfg_reg = 0;
  ctx->key.key_len = 0;
  ctx->key.checksum = 0;
  ctx->msg_block_wordlen = 0;
  ctx->digest_wordlen = 0;
  ctx->lower = 0;
  ctx->upper = 0;
  ctx->partial_block_bytelen = 0;
  ctx->checksum = 0;

  return OTCRYPTO_OK;
}

/**
 * Write given byte array into the `MSG_FIFO`. This function should only be
 * called when HMAC HWIP is already running and expecting further message bytes.
 *
 * @param msg The incoming message buffer to be fed into HMAC_FIFO.
 * @return Result of the operation.
 */
static status_t msg_fifo_write(const otcrypto_const_byte_buf_t *msg) {
  // TODO(#23191): Should we handle backpressure here?
  // Begin by writing a one byte at a time until the data is aligned.
  size_t i = 0;
  const uint32_t kBase = hmac_base();
  for (; misalignment32_of((uintptr_t)(&msg->data[i])) > 0 &&
         launder32(i) < msg->len;
       i++) {
    abs_mmio_write8(kBase + HMAC_MSG_FIFO_REG_OFFSET, msg->data[i]);
  }

  // Write one word at a time as long as there is a full word available.
  for (; launder32(i + sizeof(uint32_t)) <= msg->len; i += sizeof(uint32_t)) {
    uint32_t next_word = read_32(&msg->data[i]);
    abs_mmio_write32(kBase + HMAC_MSG_FIFO_REG_OFFSET, next_word);
  }

  // For the last few bytes, we need to write one byte at a time again.
  for (; launder32(i) < msg->len; i++) {
    abs_mmio_write8(kBase + HMAC_MSG_FIFO_REG_OFFSET, msg->data[i]);
  }
  // Check that the loops ran for the correct number of iterations.
  HARDENED_CHECK_EQ(i, msg->len);
  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(msg));

  return LAUNDERED_OTCRYPTO_OK;
}

/**
 * Determine the HMAC block configuration register.
 *
 * @param hmac_en Whether to enable HMAC (false for hashing only).
 * @param digest_len Digest length selector.
 * @param key_len Key length selector.
 * @return Configuration register.
 */
static uint32_t cfg_get(bool hmac_en, hmac_digest_length_t digest_len,
                        hmac_key_length_t key_len) {
  uint32_t cfg = HMAC_CFG_REG_RESVAL;
  // The endianness is fixed at driver level and not exposed to the caller.
  cfg = bitfield_bit32_write(cfg, HMAC_CFG_KEY_SWAP_BIT, true);

  // Digest should be big-endian to match the SHA-256 specification.
  cfg = bitfield_bit32_write(cfg, HMAC_CFG_DIGEST_SWAP_BIT, true);

  // Message should be little-endian to match Ibex's endianness.
  cfg = bitfield_bit32_write(cfg, HMAC_CFG_ENDIAN_SWAP_BIT, false);

  cfg = bitfield_bit32_write(cfg, HMAC_CFG_SHA_EN_BIT, true);
  cfg = bitfield_bit32_write(cfg, HMAC_CFG_HMAC_EN_BIT, hmac_en);
  cfg = bitfield_field32_write(cfg, HMAC_CFG_KEY_LENGTH_FIELD, key_len);
  cfg = bitfield_field32_write(cfg, HMAC_CFG_DIGEST_SIZE_FIELD, digest_len);
  return cfg;
}

/**
 * One-shot HMAC block operation.
 *
 * Configures the block, sends the START command, processes the message, and
 * reads the digest.
 *
 * @param cfg HMAC block configuration register.
 * @param key Key input for HMAC (may be NULL if `key_wordlen` is 0).
 * @param msg Message buffer.
 * @param digest_wordlen Digest length in 32-bit words.
 * @param[out] digest Buffer for the digest.
 */
static status_t oneshot(const uint32_t cfg, const hmac_key_t *key,
                        const otcrypto_const_byte_buf_t *msg,
                        size_t digest_wordlen, uint32_t *digest) {
  uint32_t hw_cleanup_guard __attribute__((cleanup(hmac_wipe_guard))) = 1;
  barrier32(hw_cleanup_guard);

  // Check that the block is idle.
  HARDENED_TRY(ensure_idle());

  // Configure the HMAC block.
  abs_mmio_write32(hmac_base() + HMAC_CFG_REG_OFFSET, cfg);

  // Write the key (no-op if the key length is 0, e.g. for hashing).
  HARDENED_TRY(key_write(key));

  // Send the START command.
  uint32_t cmd =
      bitfield_bit32_write(HMAC_CMD_REG_RESVAL, HMAC_CMD_HASH_START_BIT, 1);
  abs_mmio_write32(hmac_base() + HMAC_CMD_REG_OFFSET, cmd);

  // Write the message.
  HARDENED_TRY(msg_fifo_write(msg));

  // Send the PROCESS command.
  cmd = bitfield_bit32_write(HMAC_CMD_REG_RESVAL, HMAC_CMD_HASH_PROCESS_BIT, 1);
  abs_mmio_write32(hmac_base() + HMAC_CMD_REG_OFFSET, cmd);

  // Wait for the digest to be ready, then read it.
  HARDENED_TRY(hmac_idle_wait());
  // Copy the digest result from HMAC HWIP to given `digest` buffer.
  HARDENED_TRY(hardened_memcpy(
      digest, (const uint32_t *)(hmac_base() + HMAC_DIGEST_0_REG_OFFSET),
      digest_wordlen));
  HARDENED_CHECK_EQ(hardened_memeq(digest,
                                   (const uint32_t *)(launderw(hmac_base()) +
                                                      HMAC_DIGEST_0_REG_OFFSET),
                                   digest_wordlen),
                    kHardenedBoolTrue);

  // Verify the HMAC configuration, error code, status, and message length.
  hmac_verify(cfg, (uint64_t)msg->len << 3);

  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(msg));

  return OTCRYPTO_OK;
}

/**
 * Universal redundant core engine for one-shot HMAC evaluations.
 *
 * Computes an HMAC digest natively in software using the provided inner and
 * outer padding masks. This function serves as a Fault Injection (FI)
 * countermeasure for High security level configurations by providing an
 * implementation path that executes independently of the primary HMAC core.
 *
 * @param key The initialized HMAC key structure containing the unmasked block.
 * @param msg The input message buffer to be authenticated.
 * @param[out] tag Destination buffer for the final HMAC authentication tag.
 * @param block_words The internal block size of the underlying hash in words.
 * @param digest_words The digest output size of the underlying hash in words.
 * @param opad_mask Byte mask repeated to construct the outer padding (e.g.,
 * 0x5c).
 * @param init_fn Pointer to the mode-specific initialization function.
 * @return Result of the operation (OK or error status).
 */
static status_t hmac_redundant_core(const hmac_key_t *key,
                                    const otcrypto_const_byte_buf_t *msg,
                                    otcrypto_word32_buf_t *tag,
                                    size_t block_words, size_t digest_words,
                                    uint32_t opad_mask,
                                    void (*init_fn)(hmac_ctx_t *)) {
  size_t block_bytes = block_words * sizeof(uint32_t);
  uint32_t o_key_pad[kHmacMaxBlockWords]
      __attribute__((cleanup(key_pad_shred)));
  uint32_t i_key_pad[kHmacMaxBlockWords]
      __attribute__((cleanup(key_pad_shred)));
  memset(o_key_pad, 0, block_bytes);
  memset(i_key_pad, 0, block_bytes);

  // XOR the key K with the outer (opad) and inner (ipad) padding.
  uint32_t opad[kHmacMaxBlockWords];
  uint32_t ipad[kHmacMaxBlockWords];
  memset(opad, opad_mask & 0xFF, block_bytes);
  memset(ipad, 0x36, block_bytes);
  HARDENED_TRY(hardened_xor(key->key_block, opad, block_words, o_key_pad));
  HARDENED_TRY(hardened_xor(key->key_block, ipad, block_words, i_key_pad));

  // h_i_key_pad_msg = H(i_key_pad || m).
  hmac_ctx_t ctx __attribute__((cleanup(hmac_ctx_shred)));
  init_fn(&ctx);

  otcrypto_const_byte_buf_t i_key_pad_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, (const uint8_t *)i_key_pad, block_bytes);
  HARDENED_TRY(hmac_update(&ctx, &i_key_pad_buf));
  HARDENED_TRY(hmac_update(&ctx, msg));

  uint32_t h_i_key_pad_msg[kHmacMaxDigestWords]
      __attribute__((cleanup(digest_shred)));
  memset(h_i_key_pad_msg, 0, sizeof(h_i_key_pad_msg));
  otcrypto_word32_buf_t inner_digest =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, h_i_key_pad_msg, digest_words);
  HARDENED_TRY(hmac_final(&ctx, &inner_digest));

  // hmac = H(o_key_pad || h_i_key_pad_msg).
  init_fn(&ctx);

  otcrypto_const_byte_buf_t o_key_pad_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, (const uint8_t *)o_key_pad, block_bytes);
  HARDENED_TRY(hmac_update(&ctx, &o_key_pad_buf));

  otcrypto_const_byte_buf_t h_i_key_pad_msg_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, (const uint8_t *)h_i_key_pad_msg,
      digest_words * sizeof(uint32_t));
  HARDENED_TRY(hmac_update(&ctx, &h_i_key_pad_msg_buf));

  HARDENED_TRY(hmac_final(&ctx, tag));
  return OTCRYPTO_OK;
}

static status_t hmac_init_redundant_core(const hmac_key_t *key, hmac_ctx_t *ctx,
                                         uint16_t block_words,
                                         uint16_t digest_words,
                                         hmac_digest_length_t digest_len) {
  ctx->msg_block_wordlen = block_words;
  ctx->digest_wordlen = digest_words;
  sha2_init(digest_len, ctx);
  // Store key so hmac_hmac_sha256_final_redundant can derive o_key_pad.
  ctx->key.key_len = key->key_len;
  ctx->key.checksum = key->checksum;
  hardened_memcpy(ctx->key.key_block, key->key_block, key->key_len);
  HARDENED_CHECK_EQ(
      hardened_memeq(key->key_block, ctx->key.key_block, key->key_len),
      kHardenedBoolTrue);
  ctx->checksum = hmac_ctx_integrity_checksum(ctx);
  // Compute i_key_pad = key XOR ipad and absorb it so subsequent hmac_update
  // calls receive only message bytes.
  uint32_t i_key_pad[kHmacMaxBlockWords]
      __attribute__((cleanup(key_pad_shred)));
  uint32_t ipad[kHmacMaxBlockWords];
  memset(i_key_pad, 0, block_words * sizeof(uint32_t));
  memset(ipad, 0x36, block_words * sizeof(uint32_t));
  HARDENED_TRY(hardened_xor(key->key_block, ipad, block_words, i_key_pad));
  otcrypto_const_byte_buf_t i_key_pad_buf =
      OTCRYPTO_MAKE_BUF(otcrypto_const_byte_buf_t, (const uint8_t *)i_key_pad,
                        block_words * sizeof(uint32_t));
  HARDENED_TRY(hmac_update(ctx, &i_key_pad_buf));
  return OTCRYPTO_OK;
}

/**
 * Check that the length fields of a streaming context are within bounds.
 *
 * A caller owns the context between streaming calls, so these fields are
 * untrusted on entry. They drive the message-block, key and digest copies in
 * `hmac_update`, `hmac_final` and `hmac_final_redundant_core`; bounding them
 * here keeps those copies in bounds. A zero message block length would also
 * divide by zero in `hmac_update`.
 *
 * @param ctx HMAC context object.
 * @return OK or error.
 */
OT_WARN_UNUSED_RESULT
static status_t check_ctx_lengths(const hmac_ctx_t *ctx) {
  size_t block_bytelen = ctx->msg_block_wordlen * sizeof(uint32_t);
  if (launder32(ctx->msg_block_wordlen) == 0 ||
      launder32(ctx->msg_block_wordlen) > kHmacMaxBlockWords ||
      launder32(ctx->digest_wordlen) > kHmacMaxDigestWords ||
      launder32(ctx->key.key_len) > kHmacMaxBlockWords ||
      launder32(ctx->partial_block_bytelen) >= block_bytelen) {
    return OTCRYPTO_BAD_ARGS;
  }
  HARDENED_CHECK_NE(ctx->msg_block_wordlen, 0);
  HARDENED_CHECK_LE(ctx->msg_block_wordlen, kHmacMaxBlockWords);
  HARDENED_CHECK_LE(ctx->digest_wordlen, kHmacMaxDigestWords);
  HARDENED_CHECK_LE(ctx->key.key_len, kHmacMaxBlockWords);
  HARDENED_CHECK_LT(ctx->partial_block_bytelen, block_bytelen);
  return OTCRYPTO_OK;
}

static status_t hmac_final_redundant_core(
    hmac_ctx_t *ctx, otcrypto_word32_buf_t *tag, size_t block_words,
    size_t digest_words, uint32_t opad_mask, void (*init_fn)(hmac_ctx_t *)) {
  // The key length drives the copy below, so bound the context first.
  HARDENED_TRY(check_ctx_lengths(ctx));
  size_t block_bytes = block_words * sizeof(uint32_t);
  // Save key before hmac_final wipes the context.
  hmac_key_t saved_key __attribute__((cleanup(hmac_key_shred)));
  saved_key.key_len = ctx->key.key_len;
  saved_key.checksum = ctx->key.checksum;
  hardened_memcpy(saved_key.key_block, ctx->key.key_block, ctx->key.key_len);
  HARDENED_CHECK_EQ(
      hardened_memeq(saved_key.key_block, ctx->key.key_block, ctx->key.key_len),
      kHardenedBoolTrue);
  // Finalize inner hash: H(i_key_pad || msg).
  uint32_t inner_digest_data[kHmacMaxDigestWords]
      __attribute__((cleanup(digest_shred)));
  memset(inner_digest_data, 0, sizeof(inner_digest_data));
  otcrypto_word32_buf_t inner_digest =
      OTCRYPTO_MAKE_BUF(otcrypto_word32_buf_t, inner_digest_data, digest_words);
  HARDENED_TRY(hmac_final(ctx, &inner_digest));
  // Compute o_key_pad = key XOR opad and run the outer hash.
  uint32_t o_key_pad[kHmacMaxBlockWords]
      __attribute__((cleanup(key_pad_shred)));
  uint32_t opad[kHmacMaxBlockWords];
  memset(o_key_pad, 0, block_bytes);
  memset(opad, opad_mask & 0xFF, block_bytes);
  HARDENED_TRY(hardened_xor(saved_key.key_block, opad, block_words, o_key_pad));
  init_fn(ctx);
  otcrypto_const_byte_buf_t o_key_pad_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, (const uint8_t *)o_key_pad, block_bytes);
  HARDENED_TRY(hmac_update(ctx, &o_key_pad_buf));
  otcrypto_const_byte_buf_t inner_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, (const uint8_t *)inner_digest_data,
      digest_words * sizeof(uint32_t));
  HARDENED_TRY(hmac_update(ctx, &inner_buf));
  HARDENED_TRY(hmac_final(ctx, tag));
  return OTCRYPTO_OK;
}

// --- Specific Drivers mapping to common helper targets ---

status_t hmac_hash_sha256(const otcrypto_const_byte_buf_t *msg,
                          uint32_t *digest) {
  uint32_t cfg =
      cfg_get(/*hmac_en=*/false, kDigestLengthSha256, kKeyLengthNone);
  return oneshot(cfg, /*key=*/NULL, msg, kHmacSha256DigestWords, digest);
}

status_t hmac_hash_sha384(const otcrypto_const_byte_buf_t *msg,
                          uint32_t *digest) {
  uint32_t cfg =
      cfg_get(/*hmac_en=*/false, kDigestLengthSha384, kKeyLengthNone);
  return oneshot(cfg, /*key=*/NULL, msg, kHmacSha384DigestWords, digest);
}

status_t hmac_hash_sha512(const otcrypto_const_byte_buf_t *msg,
                          uint32_t *digest) {
  uint32_t cfg =
      cfg_get(/*hmac_en=*/false, kDigestLengthSha512, kKeyLengthNone);
  return oneshot(cfg, /*key=*/NULL, msg, kHmacSha512DigestWords, digest);
}

status_t hmac_hmac_sha256(const hmac_key_t *key,
                          const otcrypto_const_byte_buf_t *msg,
                          otcrypto_word32_buf_t *tag) {
  // Always configure the key length as the underlying message block size.
  uint32_t cfg = cfg_get(/*hmac_en=*/true, kDigestLengthSha256, kKeyLength512);
  HARDENED_CHECK_LE(tag->len, kHmacSha256DigestWords);
  return oneshot(cfg, key, msg, tag->len, tag->data);
}

status_t hmac_hmac_sha256_redundant(const hmac_key_t *key,
                                    const otcrypto_const_byte_buf_t *msg,
                                    otcrypto_word32_buf_t *tag) {
  return hmac_redundant_core(key, msg, tag, kHmacSha256BlockWords,
                             kHmacSha256DigestWords, 0x5c5c5c5c,
                             hmac_hash_sha256_init);
}

status_t hmac_hmac_sha384(const hmac_key_t *key,
                          const otcrypto_const_byte_buf_t *msg,
                          otcrypto_word32_buf_t *tag) {
  // Always configure the key length as the underlying message block size.
  uint32_t cfg = cfg_get(/*hmac_en=*/true, kDigestLengthSha384, kKeyLength1024);
  HARDENED_CHECK_LE(tag->len, kHmacSha384DigestWords);
  return oneshot(cfg, key, msg, tag->len, tag->data);
}

status_t hmac_hmac_sha384_redundant(const hmac_key_t *key,
                                    const otcrypto_const_byte_buf_t *msg,
                                    otcrypto_word32_buf_t *tag) {
  return hmac_redundant_core(key, msg, tag, kHmacSha384BlockWords,
                             kHmacSha384DigestWords, 0x5c5c5c5c,
                             hmac_hash_sha384_init);
}

status_t hmac_hmac_sha512(const hmac_key_t *key,
                          const otcrypto_const_byte_buf_t *msg,
                          otcrypto_word32_buf_t *tag) {
  // Always configure the key length as the underlying message block size.
  uint32_t cfg = cfg_get(/*hmac_en=*/true, kDigestLengthSha512, kKeyLength1024);
  HARDENED_CHECK_LE(tag->len, kHmacSha512DigestWords);
  return oneshot(cfg, key, msg, tag->len, tag->data);
}

status_t hmac_hmac_sha512_redundant(const hmac_key_t *key,
                                    const otcrypto_const_byte_buf_t *msg,
                                    otcrypto_word32_buf_t *tag) {
  return hmac_redundant_core(key, msg, tag, kHmacSha512BlockWords,
                             kHmacSha512DigestWords, 0x5c5c5c5c,
                             hmac_hash_sha512_init);
}

/**
 * Initialize the context for a hashing operation.
 *
 * The `msg_block_wordlen` and `digest_wordlen` fields of `ctx` is not set by
 * this operation.
 *
 * @param key Key data for HMAC.
 * @param key_wordlen Length of the key in words.
 * @param digest_len Digest length selector.
 * @param[out] ctx Initialized context object.
 */
static void sha2_init(hmac_digest_length_t digest_len, hmac_ctx_t *ctx) {
  ctx->cfg_reg = cfg_get(/*hmac_en=*/false, digest_len, kKeyLengthNone);
  ctx->key.key_len = 0;
  ctx->key.checksum = 0;
  memset(ctx->H, 0, sizeof(ctx->H));
  memset(ctx->partial_block, 0, sizeof(ctx->partial_block));
  ctx->lower = 0;
  ctx->upper = 0;
  ctx->partial_block_bytelen = 0;
  ctx->checksum = hmac_ctx_integrity_checksum(ctx);
}

/**
 * Initialize the context for an HMAC operation.
 *
 * The `msg_block_wordlen`, `digest_wordlen`, `key`, and `key_wordlen` fields
 * of `ctx` are not set by this operation.
 *
 * @param key_len Key length selector.
 * @param digest_len Digest length selector.
 * @param[out] ctx Initialized context object.
 */
static void hmac_init(hmac_key_length_t key_len,
                      hmac_digest_length_t digest_len, hmac_ctx_t *ctx) {
  ctx->cfg_reg = cfg_get(/*hmac_en=*/true, digest_len, key_len);
  memset(ctx->H, 0, sizeof(ctx->H));
  memset(ctx->partial_block, 0, sizeof(ctx->partial_block));
  ctx->lower = 0;
  ctx->upper = 0;
  ctx->partial_block_bytelen = 0;
  ctx->checksum = hmac_ctx_integrity_checksum(ctx);
}

void hmac_hash_sha256_init(hmac_ctx_t *ctx) {
  ctx->msg_block_wordlen = kHmacSha256BlockWords;
  ctx->digest_wordlen = kHmacSha256DigestWords;
  sha2_init(kDigestLengthSha256, ctx);
}

void hmac_hash_sha384_init(hmac_ctx_t *ctx) {
  ctx->msg_block_wordlen = kHmacSha384BlockWords;
  ctx->digest_wordlen = kHmacSha384DigestWords;
  sha2_init(kDigestLengthSha384, ctx);
}

void hmac_hash_sha512_init(hmac_ctx_t *ctx) {
  ctx->msg_block_wordlen = kHmacSha512BlockWords;
  ctx->digest_wordlen = kHmacSha512DigestWords;
  sha2_init(kDigestLengthSha512, ctx);
}

void hmac_hmac_sha256_init(const hmac_key_t *key, hmac_ctx_t *ctx) {
  ctx->msg_block_wordlen = kHmacSha256BlockWords;
  ctx->digest_wordlen = kHmacSha256DigestWords;
  ctx->key.key_len = key->key_len;
  ctx->key.checksum = key->checksum;
  hardened_memcpy(ctx->key.key_block, key->key_block, key->key_len);
  HARDENED_CHECK_EQ(
      hardened_memeq(key->key_block, ctx->key.key_block, key->key_len),
      kHardenedBoolTrue);
  hmac_init(kKeyLength512, kDigestLengthSha256, ctx);
}

void hmac_hmac_sha384_init(const hmac_key_t *key, hmac_ctx_t *ctx) {
  ctx->msg_block_wordlen = kHmacSha384BlockWords;
  ctx->digest_wordlen = kHmacSha384DigestWords;
  ctx->key.key_len = key->key_len;
  ctx->key.checksum = key->checksum;
  hardened_memcpy(ctx->key.key_block, key->key_block, key->key_len);
  HARDENED_CHECK_EQ(
      hardened_memeq(key->key_block, ctx->key.key_block, key->key_len),
      kHardenedBoolTrue);
  hmac_init(kKeyLength1024, kDigestLengthSha384, ctx);
}

void hmac_hmac_sha512_init(const hmac_key_t *key, hmac_ctx_t *ctx) {
  ctx->msg_block_wordlen = kHmacSha512BlockWords;
  ctx->digest_wordlen = kHmacSha512DigestWords;
  ctx->key.key_len = key->key_len;
  ctx->key.checksum = key->checksum;
  hardened_memcpy(ctx->key.key_block, key->key_block, key->key_len);
  HARDENED_CHECK_EQ(
      hardened_memeq(key->key_block, ctx->key.key_block, key->key_len),
      kHardenedBoolTrue);
  hmac_init(kKeyLength1024, kDigestLengthSha512, ctx);
}

status_t hmac_hmac_sha256_init_redundant(const hmac_key_t *key,
                                         hmac_ctx_t *ctx) {
  return hmac_init_redundant_core(key, ctx, kHmacSha256BlockWords,
                                  kHmacSha256DigestWords, kDigestLengthSha256);
}

status_t hmac_hmac_sha384_init_redundant(const hmac_key_t *key,
                                         hmac_ctx_t *ctx) {
  return hmac_init_redundant_core(key, ctx, kHmacSha384BlockWords,
                                  kHmacSha384DigestWords, kDigestLengthSha384);
}

status_t hmac_hmac_sha512_init_redundant(const hmac_key_t *key,
                                         hmac_ctx_t *ctx) {
  return hmac_init_redundant_core(key, ctx, kHmacSha512BlockWords,
                                  kHmacSha512DigestWords, kDigestLengthSha512);
}

status_t hmac_hmac_sha256_final_redundant(hmac_ctx_t *ctx,
                                          otcrypto_word32_buf_t *tag) {
  return hmac_final_redundant_core(ctx, tag, kHmacSha256BlockWords,
                                   kHmacSha256DigestWords, 0x5c5c5c5c,
                                   hmac_hash_sha256_init);
}

status_t hmac_hmac_sha384_final_redundant(hmac_ctx_t *ctx,
                                          otcrypto_word32_buf_t *tag) {
  return hmac_final_redundant_core(ctx, tag, kHmacSha384BlockWords,
                                   kHmacSha384DigestWords, 0x5c5c5c5c,
                                   hmac_hash_sha384_init);
}

status_t hmac_hmac_sha512_final_redundant(hmac_ctx_t *ctx,
                                          otcrypto_word32_buf_t *tag) {
  return hmac_final_redundant_core(ctx, tag, kHmacSha512BlockWords,
                                   kHmacSha512DigestWords, 0x5c5c5c5c,
                                   hmac_hash_sha512_init);
}

uint32_t hmac_key_integrity_checksum(const hmac_key_t *key) {
  uint32_t ctx;
  crc32_init(&ctx);
  crc32_add32(&ctx, key->key_len);
  crc32_add(&ctx, (unsigned char *)key->key_block,
            key->key_len * sizeof(uint32_t));
  return crc32_finish(&ctx);
}

hardened_bool_t hmac_key_integrity_checksum_check(const hmac_key_t *key) {
  if (key->checksum == launder32(hmac_key_integrity_checksum(key))) {
    return kHardenedBoolTrue;
  }
  return kHardenedBoolFalse;
}

uint32_t hmac_ctx_integrity_checksum(const hmac_ctx_t *hmac_ctx) {
  uint32_t ctx;
  crc32_init(&ctx);
  crc32_add32(&ctx, hmac_ctx->cfg_reg);
  crc32_add32(&ctx, hmac_ctx->key.key_len);
  crc32_add32(&ctx, hmac_ctx->key.checksum);
  crc32_add(
      &ctx, (const unsigned char *)&hmac_ctx->msg_block_wordlen,
      offsetof(hmac_ctx_t, checksum) - offsetof(hmac_ctx_t, msg_block_wordlen));
  return crc32_finish(&ctx);
}

hardened_bool_t hmac_ctx_integrity_checksum_check(const hmac_ctx_t *hmac_ctx) {
  if (hmac_ctx->checksum == launder32(hmac_ctx_integrity_checksum(hmac_ctx))) {
    return kHardenedBoolTrue;
  }
  return kHardenedBoolFalse;
}

/**
 * Copy `data->data[src_offset..data->len]` into `ctx->partial_block` at
 * `dst_offset` and verify the copy.
 */
static OT_ALWAYS_INLINE status_t
partial_block_copy(hmac_ctx_t *ctx, size_t dst_offset,
                   const otcrypto_const_byte_buf_t *data, size_t src_offset) {
  HARDENED_TRY(randomized_bytecopy((uint8_t *)ctx->partial_block + dst_offset,
                                   data->data + src_offset,
                                   data->len - src_offset));
  const hmac_ctx_t *ctx_check = (const hmac_ctx_t *)launderw((uintptr_t)ctx);
  HARDENED_CHECK_EQ(consttime_memeq_byte(
                        data->data + src_offset,
                        (const uint8_t *)ctx_check->partial_block + dst_offset,
                        data->len - src_offset),
                    kHardenedBoolTrue);
  return OTCRYPTO_OK;
}

status_t hmac_update(hmac_ctx_t *ctx, const otcrypto_const_byte_buf_t *data) {
  uint32_t hw_cleanup_guard __attribute__((cleanup(hmac_wipe_guard))) = 1;
  barrier32(hw_cleanup_guard);

  // Reject a context with out-of-range length fields before using them.
  HARDENED_TRY(check_ctx_lengths(ctx));
  HARDENED_CHECK_EQ(hmac_ctx_integrity_checksum_check(ctx), kHardenedBoolTrue);

  // If we don't have enough new bytes to fill a block, just update the partial
  // block and return.
  size_t block_bytelen = ctx->msg_block_wordlen * sizeof(uint32_t);
  size_t partial_bytelen = ctx->partial_block_bytelen;
  if (launderw(data->len) < block_bytelen - partial_bytelen) {
    HARDENED_CHECK_LT(data->len, block_bytelen - ctx->partial_block_bytelen);
    HARDENED_TRY(
        partial_block_copy(ctx, partial_bytelen, data, /*src_offset=*/0));
    ctx->partial_block_bytelen = partial_bytelen + data->len;
    HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(data));
    HARDENED_CHECK_EQ(ctx->partial_block_bytelen, partial_bytelen + data->len);
    ctx->checksum = hmac_ctx_integrity_checksum(ctx);
    return OTCRYPTO_OK;
  }

  // Calculate the number of bytes that will be in the next partial block.
  // Reduce `len` modulo the block length preemptively to protect against
  // integer overflow when adding to the partial length.
  size_t len_rem = data->len % block_bytelen;
  size_t leftover_len = (ctx->partial_block_bytelen + len_rem) % block_bytelen;

  uint64_t msg_len_bits =
      (((uint64_t)ctx->upper << 32) | ctx->lower) +
      ((uint64_t)(ctx->partial_block_bytelen + data->len - leftover_len) << 3);

  // Restore context will restore the context and also hit start or continue
  // button as necessary.
  HARDENED_TRY(context_restore(ctx));
  HARDENED_CHECK_GE(data->len, ctx->msg_block_wordlen * sizeof(uint32_t) -
                                   ctx->partial_block_bytelen);

  // Write the partial block, then the new bytes.
  otcrypto_const_byte_buf_t partial_block_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, (const uint8_t *)ctx->partial_block,
      ctx->partial_block_bytelen);
  HARDENED_TRY(msg_fifo_write(&partial_block_buf));
  otcrypto_const_byte_buf_t data_blocks_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, data->data, data->len - leftover_len);
  HARDENED_TRY(msg_fifo_write(&data_blocks_buf));

  // Send the STOP command.
  uint32_t cmd =
      bitfield_bit32_write(HMAC_CMD_REG_RESVAL, HMAC_CMD_HASH_STOP_BIT, 1);
  abs_mmio_write32(hmac_base() + HMAC_CMD_REG_OFFSET, cmd);

  // Wait for HMAC to be done, then store the context.
  HARDENED_TRY(hmac_idle_wait());
  context_save(ctx);

  // Verify the saved message length and HMAC state registers.
  HARDENED_CHECK_EQ(ctx->lower, (uint32_t)msg_len_bits);
  HARDENED_CHECK_EQ(ctx->upper, (uint32_t)(msg_len_bits >> 32));
  hmac_verify(ctx->cfg_reg, msg_len_bits);

  // Write leftover bytes to `partial_block`, so that future update/final call
  // can feed them to HMAC HWIP.
  HARDENED_TRY(partial_block_copy(ctx, /*dst_offset=*/0, data,
                                  data->len - leftover_len));
  ctx->partial_block_bytelen = leftover_len;

  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(data));
  ctx->checksum = hmac_ctx_integrity_checksum(ctx);

  return OTCRYPTO_OK;
}

status_t hmac_final(hmac_ctx_t *ctx, otcrypto_word32_buf_t *digest) {
  uint32_t hw_cleanup_guard __attribute__((cleanup(hmac_wipe_guard))) = 1;
  barrier32(hw_cleanup_guard);

  // Reject a context with out-of-range length fields before using them.
  HARDENED_TRY(check_ctx_lengths(ctx));
  HARDENED_CHECK_EQ(hmac_ctx_integrity_checksum_check(ctx), kHardenedBoolTrue);

  uint64_t msg_len_bits = (((uint64_t)ctx->upper << 32) | ctx->lower) +
                          ((uint64_t)ctx->partial_block_bytelen << 3);

  // Restore context will restore the context and also hit start or continue
  // button as necessary.
  HARDENED_TRY(context_restore(ctx));

  // Feed the final leftover bytes to HMAC HWIP.
  otcrypto_const_byte_buf_t partial_block_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_const_byte_buf_t, (const uint8_t *)ctx->partial_block,
      ctx->partial_block_bytelen);
  HARDENED_TRY(msg_fifo_write(&partial_block_buf));
  HARDENED_CHECK_EQ(
      (uintptr_t)partial_block_buf.data,
      (uintptr_t)((const hmac_ctx_t *)launderw((uintptr_t)ctx))->partial_block);

  // All message bytes are fed, now hit the process button.
  uint32_t cmd =
      bitfield_bit32_write(HMAC_CMD_REG_RESVAL, HMAC_CMD_HASH_PROCESS_BIT, 1);
  abs_mmio_write32(hmac_base() + HMAC_CMD_REG_OFFSET, cmd);

  // Wait for HMAC to be done, then read the digest.
  HARDENED_TRY(hmac_idle_wait());
  // Copy the digest result from HMAC HWIP to given `digest` buffer.
  size_t digest_wordlen = ctx->digest_wordlen;
  HARDENED_TRY(hardened_memcpy(
      digest->data, (const uint32_t *)(hmac_base() + HMAC_DIGEST_0_REG_OFFSET),
      digest_wordlen));

  // Verify the HMAC configuration, error code, status, and message length.
  hmac_verify(ctx->cfg_reg, msg_len_bits);

  // Destroy sensitive values in the ctx object.
  HARDENED_TRY(hmac_context_wipe(ctx));

  // Verify the copied digest against the HMAC digest registers after wiping
  // `ctx` so any aliasing between `digest` and `ctx->partial_block` is caught.
  HARDENED_CHECK_EQ(hardened_memeq(digest->data,
                                   (const uint32_t *)(launderw(hmac_base()) +
                                                      HMAC_DIGEST_0_REG_OFFSET),
                                   digest_wordlen),
                    kHardenedBoolTrue);

  HARDENED_CHECK_EQ(kHardenedBoolTrue, OTCRYPTO_CHECK_BUF(digest));

  return OTCRYPTO_OK;
}

status_t hmac_fifo_flush(void) {
  uint32_t hw_cleanup_guard __attribute__((cleanup(hmac_wipe_guard))) = 1;
  barrier32(hw_cleanup_guard);

  // Check that the block is idle.
  HARDENED_TRY(ensure_idle());

  const uint32_t kBase = hmac_base();

  // Configure the HMAC block for unkeyed SHA-512 so that all 32 words of the
  // message FIFO (`kHmacMaxBlockWords`) fit into a single message block.
  uint32_t cfg =
      cfg_get(/*hmac_en=*/false, kDigestLengthSha512, kKeyLengthNone);
  abs_mmio_write32(kBase + HMAC_CFG_REG_OFFSET, cfg);

  // Send the START command.
  uint32_t cmd =
      bitfield_bit32_write(HMAC_CMD_REG_RESVAL, HMAC_CMD_HASH_START_BIT, 1);
  abs_mmio_write32(kBase + HMAC_CMD_REG_OFFSET, cmd);

  // Overwrite all 32 words of the message FIFO with a random word.
  uint32_t wipe = ibex_rnd32_read();
  size_t i = 0;
  for (; launder32(i) < kHmacMaxBlockWords; i++) {
    abs_mmio_write32(kBase + HMAC_MSG_FIFO_REG_OFFSET, wipe);
  }
  HARDENED_CHECK_EQ(i, kHmacMaxBlockWords);

  // Send the PROCESS command and wait for completion; `hmac_wipe_guard` will
  // then clear `sha_en` and trigger `HMAC_WIPE_SECRET`.
  cmd = bitfield_bit32_write(HMAC_CMD_REG_RESVAL, HMAC_CMD_HASH_PROCESS_BIT, 1);
  abs_mmio_write32(kBase + HMAC_CMD_REG_OFFSET, cmd);
  HARDENED_TRY(hmac_idle_wait());
  hmac_verify(cfg, (uint64_t)kHmacMaxBlockBytes << 3);
  return OTCRYPTO_OK;
}
