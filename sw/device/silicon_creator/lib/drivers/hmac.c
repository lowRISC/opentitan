// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/drivers/hmac.h"

#include "hw/top/dt/hmac.h"
#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/silicon_creator/lib/error.h"

#include "hw/top/hmac_regs.h"  // Generated.

static const dt_hmac_t kHmacDt = kDtHmac;

static inline uint32_t hmac_base(void) {
  return dt_hmac_primary_reg_block(kHmacDt);
}

static void hmac_configure_digest(bool big_endian_digest, bool hmac_mode,
                                  uint32_t digest_size) {
  // Wait for HMAC to become idle before updating `CFG`; writes while busy are
  // discarded by hardware.
  uint32_t status = 0;
  do {
    status = abs_mmio_read32(hmac_base() + HMAC_STATUS_REG_OFFSET);
  } while (!bitfield_bit32_read(launder32(status), HMAC_STATUS_HMAC_IDLE_BIT));
  HARDENED_CHECK_EQ(bitfield_bit32_read(status, HMAC_STATUS_HMAC_IDLE_BIT),
                    true);

  // Clear the config, stopping the SHA engine.
  abs_mmio_write32(hmac_base() + HMAC_CFG_REG_OFFSET, 0u);

  // Disable and clear interrupts. INTR_STATE register is rw1c.
  abs_mmio_write32(hmac_base() + HMAC_INTR_ENABLE_REG_OFFSET, 0u);
  abs_mmio_write32(hmac_base() + HMAC_INTR_STATE_REG_OFFSET, UINT32_MAX);

  uint32_t reg = 0;
  reg = bitfield_bit32_write(reg, HMAC_CFG_DIGEST_SWAP_BIT, big_endian_digest);
  reg = bitfield_bit32_write(reg, HMAC_CFG_ENDIAN_SWAP_BIT, false);
  reg = bitfield_bit32_write(reg, HMAC_CFG_SHA_EN_BIT, true);
  reg = bitfield_bit32_write(reg, HMAC_CFG_HMAC_EN_BIT, hmac_mode);
  reg = bitfield_field32_write(reg, HMAC_CFG_DIGEST_SIZE_FIELD, digest_size);
  reg = bitfield_field32_write(reg, HMAC_CFG_KEY_LENGTH_FIELD,
                               HMAC_CFG_KEY_LENGTH_VALUE_KEY_256);
  abs_mmio_write32(hmac_base() + HMAC_CFG_REG_OFFSET, reg);
}

static void hmac_configure(bool big_endian_digest, bool hmac_mode) {
  hmac_configure_digest(big_endian_digest, hmac_mode,
                        HMAC_CFG_DIGEST_SIZE_VALUE_SHA2_256);
}

void sc_hmac_hmac_sha256_configure(bool big_endian_digest, hmac_key_t key) {
  hmac_configure(big_endian_digest, /*hmac_mode=*/true);
  for (size_t i = 0; i < kHmacKeyNumWords; ++i) {
    abs_mmio_write32(hmac_base() + HMAC_KEY_0_REG_OFFSET + i * sizeof(uint32_t),
                     key.key[i]);
  }
}

void hmac_sha256_configure(bool big_endian_digest) {
  hmac_configure(big_endian_digest, /*hmac_mode=*/false);
}

void hmac_sha384_configure(bool big_endian_digest) {
  hmac_configure_digest(big_endian_digest, /*hmac_mode=*/false,
                        HMAC_CFG_DIGEST_SIZE_VALUE_SHA2_384);
}

inline void hmac_sha256_start(void) {
  uint32_t cmd = bitfield_bit32_write(0, HMAC_CMD_HASH_START_BIT, true);
  abs_mmio_write32(hmac_base() + HMAC_CMD_REG_OFFSET, cmd);
}

void hmac_sha256_update(const void *data, size_t len) {
  const uint8_t *data_sent = (const uint8_t *)data;

  // Individual byte writes are needed if the buffer isn't word aligned.
  for (; len != 0 && (uintptr_t)data_sent & 3; --len) {
    abs_mmio_write8(hmac_base() + HMAC_MSG_FIFO_REG_OFFSET, *data_sent++);
  }

  for (; len >= sizeof(uint32_t); len -= sizeof(uint32_t)) {
    uint32_t data_aligned = read_32(data_sent);
    abs_mmio_write32(hmac_base() + HMAC_MSG_FIFO_REG_OFFSET, data_aligned);
    data_sent += sizeof(uint32_t);
  }

  // Handle non-32bit aligned bytes at the end of the buffer.
  for (; len != 0; --len) {
    abs_mmio_write8(hmac_base() + HMAC_MSG_FIFO_REG_OFFSET, *data_sent++);
  }
}

void hmac_sha256_update_words(const uint32_t *data, size_t len) {
  for (size_t i = 0; i < len; i++) {
    abs_mmio_write32(hmac_base() + HMAC_MSG_FIFO_REG_OFFSET, data[i]);
  }
}

inline void hmac_sha256_process(void) {
  uint32_t cmd = bitfield_bit32_write(0, HMAC_CMD_HASH_PROCESS_BIT, true);
  abs_mmio_write32(hmac_base() + HMAC_CMD_REG_OFFSET, cmd);
}

/**
 * Wait for the `hmac_done` interrupt and then clear it.
 *
 * Should only be called after a `process` or `stop` command.
 */
static void wait_for_done(void) {
  uint32_t reg = 0;
  do {
    reg = abs_mmio_read32(hmac_base() + HMAC_INTR_STATE_REG_OFFSET);
    if (launder32(bitfield_bit32_read(reg, HMAC_INTR_STATE_HMAC_ERR_BIT))) {
      HARDENED_TRAP();
    }
  } while (!bitfield_bit32_read(launder32(reg), HMAC_INTR_STATE_HMAC_DONE_BIT));
  HARDENED_CHECK_EQ(bitfield_bit32_read(reg, HMAC_INTR_STATE_HMAC_ERR_BIT),
                    false);
  HARDENED_CHECK_EQ(bitfield_bit32_read(reg, HMAC_INTR_STATE_HMAC_DONE_BIT),
                    true);
  abs_mmio_write32(hmac_base() + HMAC_INTR_STATE_REG_OFFSET, reg);
}

/**
 * Reads `len` digest words (clamped to `max_words`) from the HMAC digest
 * registers after waiting for completion.
 */
static void hmac_final_read(uint32_t *digest, size_t max_words, size_t len) {
  wait_for_done();

  uint32_t result, incr;
  uint32_t reg = abs_mmio_read32(hmac_base() + HMAC_CFG_REG_OFFSET);
  if (bitfield_bit32_read(reg, HMAC_CFG_DIGEST_SWAP_BIT)) {
    // Big-endian output.
    result = HMAC_DIGEST_0_REG_OFFSET;
    incr = sizeof(uint32_t);
  } else {
    // Little-endian output.
    // Note: we rely on 32-bit integer wraparound to cause the result register
    // index to count down from `max_words - 1` to 0.
    result = HMAC_DIGEST_0_REG_OFFSET + (max_words - 1) * sizeof(uint32_t);
    incr = (uint32_t)-sizeof(uint32_t);
  }

  // Ensure len is at most the digest length; this function should never be
  // called with a `len` that is too big, but this helps ensure it at runtime
  // just in case.
  len = len <= max_words ? len : max_words;
  size_t i = 0;
  for (; launder32(i) < len; ++i, result += incr) {
    digest[i] = abs_mmio_read32(hmac_base() + result);
  }
  HARDENED_CHECK_EQ(i, len);
}

void hmac_sha256_final_truncated(uint32_t *digest, size_t len) {
  hmac_final_read(digest, kHmacDigestNumWords, len);
}

void hmac_sha256(const void *data, size_t len, hmac_digest_t *digest) {
  hmac_sha256_init();
  hmac_sha256_update(data, len);
  hmac_sha256_process();
  hmac_sha256_final(digest);
}

void hmac_sha384_init(void) {
  hmac_sha384_configure(false);
  hmac_sha256_start();
}

void hmac_sha384_final(hmac_digest_sha384_t *digest) {
  hmac_final_read(digest->digest, kHmacDigestSha384NumWords,
                  kHmacDigestSha384NumWords);
}

void hmac_sha384(const void *data, size_t len, bool big_endian_digest,
                 hmac_digest_sha384_t *digest) {
  hmac_sha384_configure(big_endian_digest);
  hmac_sha256_start();
  hmac_sha256_update(data, len);
  hmac_sha256_process();
  hmac_sha384_final(digest);
}

void hmac_wipe(uint32_t entropy) {
  abs_mmio_write32(hmac_base() + HMAC_WIPE_SECRET_REG_OFFSET, entropy);
}

void sc_hmac_hmac_sha256(const void *data, size_t len, hmac_key_t key,
                         bool big_endian_digest, hmac_digest_t *digest) {
  sc_hmac_hmac_sha256_init(key, big_endian_digest);
  hmac_sha256_update(data, len);
  hmac_sha256_process();
  hmac_sha256_final(digest);
}

void hmac_sha256_save(hmac_context_t *ctx) {
  // Issue the STOP command to halt the operation and compute the intermediate
  // digest.
  uint32_t cmd = bitfield_bit32_write(0, HMAC_CMD_HASH_STOP_BIT, true);
  abs_mmio_write32(hmac_base() + HMAC_CMD_REG_OFFSET, cmd);
  wait_for_done();

  // Read the digest registers. Note that endianness does not matter here,
  // because we will simply restore the registers in the same order as we saved
  // them.
  for (uint32_t i = 0; i < kHmacDigestNumWords; i++) {
    ctx->digest[i] = abs_mmio_read32(hmac_base() + HMAC_DIGEST_0_REG_OFFSET +
                                     i * sizeof(uint32_t));
  }

  // Read the message length registers.
  ctx->msg_len_lower =
      abs_mmio_read32(hmac_base() + HMAC_MSG_LENGTH_LOWER_REG_OFFSET);
  ctx->msg_len_upper =
      abs_mmio_read32(hmac_base() + HMAC_MSG_LENGTH_UPPER_REG_OFFSET);

  // Momentarily clear the `sha_en` bit, which clears the digest.
  uint32_t cfg = abs_mmio_read32(hmac_base() + HMAC_CFG_REG_OFFSET);
  abs_mmio_write32(hmac_base() + HMAC_CFG_REG_OFFSET,
                   bitfield_bit32_write(cfg, HMAC_CFG_SHA_EN_BIT, false));

  // Restore the full original configuration.
  abs_mmio_write32(hmac_base() + HMAC_CFG_REG_OFFSET, cfg);
}

void hmac_sha256_restore(const hmac_context_t *ctx) {
  // Clear the `sha_en` bit to ensure the message length registers are
  // writeable. Leave the rest of the configuration unchanged.
  uint32_t cfg = abs_mmio_read32(hmac_base() + HMAC_CFG_REG_OFFSET);
  cfg = bitfield_bit32_write(cfg, HMAC_CFG_SHA_EN_BIT, false);
  abs_mmio_write32(hmac_base() + HMAC_CFG_REG_OFFSET, cfg);

  // Write the digest registers. Note that endianness does not matter here,
  // because we will simply restore the registers in the same order as we saved
  // them.
  for (uint32_t i = 0; i < kHmacDigestNumWords; i++) {
    abs_mmio_write32(
        hmac_base() + HMAC_DIGEST_0_REG_OFFSET + i * sizeof(uint32_t),
        ctx->digest[i]);
  }

  // Write the message length registers.
  abs_mmio_write32(hmac_base() + HMAC_MSG_LENGTH_LOWER_REG_OFFSET,
                   ctx->msg_len_lower);
  abs_mmio_write32(hmac_base() + HMAC_MSG_LENGTH_UPPER_REG_OFFSET,
                   ctx->msg_len_upper);

  // Re-enable the SHA engine.
  cfg = bitfield_bit32_write(cfg, HMAC_CFG_SHA_EN_BIT, true);
  abs_mmio_write32(hmac_base() + HMAC_CFG_REG_OFFSET, cfg);

  // Issue the CONTINUE command to restart the operation.
  uint32_t cmd = bitfield_bit32_write(0, HMAC_CMD_HASH_CONTINUE_BIT, true);
  abs_mmio_write32(hmac_base() + HMAC_CMD_REG_OFFSET, cmd);
}

extern void sc_hmac_hmac_sha256_init(hmac_key_t key, bool big_endian_digest);
extern void hmac_sha256_init(void);
extern void hmac_sha256_final(hmac_digest_t *digest);
