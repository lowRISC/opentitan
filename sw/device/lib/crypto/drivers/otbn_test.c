// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/crypto/drivers/otbn.h"

#include "hw/top/dt/otbn.h"
#include "sw/device/lib/base/abs_mmio.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/crypto/drivers/entropy.h"
#include "sw/device/lib/crypto/impl/state.h"
#include "sw/device/lib/crypto/impl/status.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_alerts.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"

#include "hw/top/otbn_regs.h"  // Generated.

OTBN_DECLARE_APP_SYMBOLS(randomness);

#define MODULE_ID MAKE_MODULE_ID('t', 's', 't')

#define CMD_EXECUTE 0xd8
#define CMD_SEC_WIPE_DMEM 0xc3

OTTF_DEFINE_TEST_CONFIG();

static const dt_otbn_t kOtbnDt = kDtOtbn;

static inline uint32_t otbn_base(void) {
  return dt_otbn_primary_reg_block(kOtbnDt);
}

static status_t dummy_wipe_dmem_macro_test(void) {
  HARDENED_TRY_WIPE_DMEM((status_t){.value = OTCRYPTO_BAD_ARGS.value});

  return OTCRYPTO_OK;
}

static status_t run_negative_test(void) {
  LOG_INFO("Running negative tests.");

  // Negative test HARDENED_TRY_WIPE_DMEM
  status_t wipe_res = dummy_wipe_dmem_macro_test();
  CHECK(status_err(wipe_res) == kInvalidArgument);

  // Test memory boundary check (offset + length exceeds memory)
  CHECK(otbn_dmem_read(0xFFFFFFFF, 0, NULL).value == OTCRYPTO_BAD_ARGS.value);

  // Dummy byte array for testing invalid pointers
  static const uint8_t kDummyMem[] = {0};

  // App range check (imem_compressed_end comes before imem_compressed_start)
  otbn_app_t bad_range_app = {.imem_compressed_start = kDummyMem + 1,
                              .imem_compressed_end = kDummyMem,  // Backwards!
                              .imem_uncompressed_words = 1,
                              .dmem_compressed_start = kDummyMem,
                              .dmem_compressed_end = kDummyMem,
                              .dmem_uncompressed_words = 0,
                              .dmem_data_start_addr = 0,
                              .checksum = 0};
  CHECK(otbn_load_app(bad_range_app).value == OTCRYPTO_BAD_ARGS.value);

  // App range check (imem uncompressed size is 0 - not allowed)
  otbn_app_t empty_imem_app = {.imem_compressed_start = kDummyMem,
                               .imem_compressed_end = kDummyMem + 1,
                               .imem_uncompressed_words = 0,  // Empty!
                               .dmem_compressed_start = kDummyMem,
                               .dmem_compressed_end = kDummyMem,
                               .dmem_uncompressed_words = 0,
                               .dmem_data_start_addr = 0,
                               .checksum = 0};
  CHECK(otbn_load_app(empty_imem_app).value == OTCRYPTO_BAD_ARGS.value);

  // App range check (dmem_compressed_end comes before dmem_compressed_start)
  otbn_app_t bad_dmem_range_app = {
      .imem_compressed_start = kDummyMem,
      .imem_compressed_end = kDummyMem + 1,
      .imem_uncompressed_words = 1,
      .dmem_compressed_start = kDummyMem + 1,
      .dmem_compressed_end = kDummyMem,  // Backwards!
      .dmem_uncompressed_words = 0,
      .dmem_data_start_addr = 0,
      .checksum = 0};
  CHECK(otbn_load_app(bad_dmem_range_app).value == OTCRYPTO_BAD_ARGS.value);

  // Force OTBN out of the IDLE state by manually triggering a Secure Wipe.
  abs_mmio_write32(otbn_base() + OTBN_CMD_REG_OFFSET, CMD_SEC_WIPE_DMEM);
  CHECK(otbn_execute().value == OTCRYPTO_ASYNC_INCOMPLETE.value);
  CHECK(otbn_busy_wait_for_done().value == OTCRYPTO_OK.value);

  // Test otbn_set_ctrl_software_errs_fatal()
  CHECK(otbn_set_ctrl_software_errs_fatal(false).value == OTCRYPTO_OK.value);
  CHECK(otbn_set_ctrl_software_errs_fatal(true).value == OTCRYPTO_OK.value);
  CHECK(otbn_set_ctrl_software_errs_fatal(false).value == OTCRYPTO_OK.value);

  // Test decompress_load error paths:
  // 1. Truncated chunk header (< 4 bytes).
  static const uint8_t kShortHeader[] = {0x01, 0x00};
  otbn_app_t short_header_app = {
      .imem_compressed_start = kShortHeader,
      .imem_compressed_end = kShortHeader + sizeof(kShortHeader),
      .imem_uncompressed_words = 1,
      .dmem_compressed_start = kDummyMem,
      .dmem_compressed_end = kDummyMem,
      .dmem_uncompressed_words = 0,
      .dmem_data_start_addr = 0,
      .checksum = 0};
  CHECK(otbn_load_app(short_header_app).value == OTCRYPTO_FATAL_ERR.value);

  // 2. Chunk header claims more compressed bytes than remain.
  static const uint8_t kTruncatedChunk[] = {0x10, 0x00, 0x04, 0x00, 0x40};
  otbn_app_t truncated_chunk_app = {
      .imem_compressed_start = kTruncatedChunk,
      .imem_compressed_end = kTruncatedChunk + sizeof(kTruncatedChunk),
      .imem_uncompressed_words = 1,
      .dmem_compressed_start = kDummyMem,
      .dmem_compressed_end = kDummyMem,
      .dmem_uncompressed_words = 0,
      .dmem_data_start_addr = 0,
      .checksum = 0};
  CHECK(otbn_load_app(truncated_chunk_app).value == OTCRYPTO_FATAL_ERR.value);

  // 3. Chunk uncompressed length is not word-aligned.
  static const uint8_t kMisalignedChunk[] = {0x04, 0x00, 0x03, 0x00,
                                             0x30, 0x00, 0x00, 0x00};
  otbn_app_t misaligned_chunk_app = {
      .imem_compressed_start = kMisalignedChunk,
      .imem_compressed_end = kMisalignedChunk + sizeof(kMisalignedChunk),
      .imem_uncompressed_words = 1,
      .dmem_compressed_start = kDummyMem,
      .dmem_compressed_end = kDummyMem,
      .dmem_uncompressed_words = 0,
      .dmem_data_start_addr = 0,
      .checksum = 0};
  CHECK(otbn_load_app(misaligned_chunk_app).value == OTCRYPTO_FATAL_ERR.value);

  // 4. Corrupted LZ4 payload (zero match offset causes decompression failure).
  static const uint8_t kBadLz4Chunk[] = {0x03, 0x00, 0x04, 0x00,
                                         0x00, 0x00, 0x00};
  otbn_app_t bad_lz4_app = {
      .imem_compressed_start = kBadLz4Chunk,
      .imem_compressed_end = kBadLz4Chunk + sizeof(kBadLz4Chunk),
      .imem_uncompressed_words = 1,
      .dmem_compressed_start = kDummyMem,
      .dmem_compressed_end = kDummyMem,
      .dmem_uncompressed_words = 0,
      .dmem_data_start_addr = 0,
      .checksum = 0};
  CHECK(otbn_load_app(bad_lz4_app).value == OTCRYPTO_FATAL_ERR.value);

  // Valid 1-word chunk (header: comp_len=5, uncomp_len=4; LZ4: 4 zero bytes).
  static const uint8_t kValidOneWordChunk[] = {0x05, 0x00, 0x04, 0x00, 0x40,
                                               0x00, 0x00, 0x00, 0x00};

  // Valid 2-word chunk (header: comp_len=9, uncomp_len=8; LZ4: 8 zero bytes).
  static const uint8_t kValidTwoWordChunk[] = {0x09, 0x00, 0x08, 0x00, 0x80,
                                               0x00, 0x00, 0x00, 0x00, 0x00,
                                               0x00, 0x00, 0x00};

  // 5. Decompressed chunk exceeds expected_words.
  otbn_app_t overflow_words_app = {
      .imem_compressed_start = kValidTwoWordChunk,
      .imem_compressed_end = kValidTwoWordChunk + sizeof(kValidTwoWordChunk),
      .imem_uncompressed_words = 1,
      .dmem_compressed_start = kDummyMem,
      .dmem_compressed_end = kDummyMem,
      .dmem_uncompressed_words = 0,
      .dmem_data_start_addr = 0,
      .checksum = 0};
  CHECK(otbn_load_app(overflow_words_app).value == OTCRYPTO_FATAL_ERR.value);

  // 6. Total decompressed words falls short of expected_words.
  otbn_app_t short_words_app = {
      .imem_compressed_start = kValidOneWordChunk,
      .imem_compressed_end = kValidOneWordChunk + sizeof(kValidOneWordChunk),
      .imem_uncompressed_words = 2,
      .dmem_compressed_start = kDummyMem,
      .dmem_compressed_end = kDummyMem,
      .dmem_uncompressed_words = 0,
      .dmem_data_start_addr = 0,
      .checksum = 0};
  CHECK(otbn_load_app(short_words_app).value == OTCRYPTO_FATAL_ERR.value);

  // 7. Valid chunked LZ4 payload with mismatched checksum.
  otbn_app_t bad_checksum_app = {
      .imem_compressed_start = kValidOneWordChunk,
      .imem_compressed_end = kValidOneWordChunk + sizeof(kValidOneWordChunk),
      .imem_uncompressed_words = 1,
      .dmem_compressed_start = kDummyMem,
      .dmem_compressed_end = kDummyMem,
      .dmem_uncompressed_words = 0,
      .dmem_data_start_addr = 0,
      .checksum = 0xDEADBEEF};
  CHECK(otbn_load_app(bad_checksum_app).value == OTCRYPTO_FATAL_ERR.value);

  return OTCRYPTO_OK;
}

static status_t run_cache_test(void) {
  LOG_INFO("Running cache tests.");

  const otbn_app_t app = OTBN_APP_T_INIT(randomness);
  crypto_state_t state;
  CHECK(otbn_load_app(app).value == OTCRYPTO_OK.value);
  CHECK_STATUS_OK(read_state(&state));
  CHECK(state.imem_cache == (uint32_t)(uintptr_t)app.imem_compressed_start);

  CHECK(otbn_load_app(app).value == OTCRYPTO_OK.value);
  CHECK_STATUS_OK(read_state(&state));
  CHECK(state.imem_cache == (uint32_t)(uintptr_t)app.imem_compressed_start);

  return OTCRYPTO_OK;
}

static status_t run_irq_state_test(void) {
  LOG_INFO("Running IRQ state tests.");

  const uint32_t kBase = otbn_base();
  const uint32_t kDoneBit = 1u << OTBN_INTR_STATE_DONE_BIT;

  // Enable OTBN done interrupt in OTBN_INTR_ENABLE (PLIC remains disabled so no
  // CPU trap is taken, allowing us to inspect INTR_ENABLE and INTR_STATE).
  abs_mmio_write32(kBase + OTBN_INTR_ENABLE_REG_OFFSET, kDoneBit);
  abs_mmio_write32(kBase + OTBN_INTR_STATE_REG_OFFSET, kDoneBit);

  // Loading an app (which runs synchronous secure wipes) and running
  // otbn_execute_sync() must preserve INTR_ENABLE and leave INTR_STATE.done ==
  // 0.
  const otbn_app_t app = OTBN_APP_T_INIT(randomness);
  CHECK(otbn_imem_sec_wipe().value == OTCRYPTO_OK.value);
  CHECK(abs_mmio_read32(kBase + OTBN_INTR_ENABLE_REG_OFFSET) == kDoneBit);
  CHECK(abs_mmio_read32(kBase + OTBN_INTR_STATE_REG_OFFSET) == 0);

  CHECK(otbn_load_app(app).value == OTCRYPTO_OK.value);
  CHECK(abs_mmio_read32(kBase + OTBN_INTR_ENABLE_REG_OFFSET) == kDoneBit);
  CHECK(abs_mmio_read32(kBase + OTBN_INTR_STATE_REG_OFFSET) == 0);

  CHECK(otbn_execute_sync().value == OTCRYPTO_OK.value);
  CHECK(abs_mmio_read32(kBase + OTBN_INTR_ENABLE_REG_OFFSET) == kDoneBit);
  CHECK(abs_mmio_read32(kBase + OTBN_INTR_STATE_REG_OFFSET) == 0);

  // Asynchronous otbn_execute() must allow INTR_STATE.done to assert when the
  // program finishes, and otbn_busy_wait_for_done() must clear it afterwards.
  CHECK(otbn_load_app(app).value == OTCRYPTO_OK.value);
  CHECK(otbn_execute().value == OTCRYPTO_OK.value);
  while ((abs_mmio_read32(kBase + OTBN_INTR_STATE_REG_OFFSET) & kDoneBit) ==
         0) {
  }
  CHECK(otbn_busy_wait_for_done().value == OTCRYPTO_OK.value);
  CHECK(abs_mmio_read32(kBase + OTBN_INTR_STATE_REG_OFFSET) == 0);

  abs_mmio_write32(kBase + OTBN_INTR_ENABLE_REG_OFFSET, 0);
  return OTCRYPTO_OK;
}

bool test_main(void) {
  status_t result = OK_STATUS();

  CHECK_STATUS_OK(otcrypto_init(kOtcryptoKeySecurityLevelLow));

  EXECUTE_TEST(result, run_negative_test);
  EXECUTE_TEST(result, run_cache_test);
  EXECUTE_TEST(result, run_irq_state_test);

  return status_ok(result);
}
