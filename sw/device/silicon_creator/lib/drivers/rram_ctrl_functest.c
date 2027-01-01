// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

#include "sw/device/lib/arch/device.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/rand_testutils.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/drivers/rram_ctrl.h"
#include "sw/device/silicon_creator/lib/error.h"

#include "hw/top/rram_ctrl_regs.h"
#include "hw/top_earlgrey/sw/autogen/top_earlgrey.h"

OTTF_DEFINE_TEST_CONFIG();

enum {
  kPageBytes = RRAM_CTRL_PARAM_BYTES_PER_PAGE,
  kGranuleWords = RRAM_CTRL_PARAM_BYTES_PER_WORD / sizeof(uint32_t),
  kMaxTransactionWords = RRAM_CTRL_CONTROL_NUM_MASK + 1,
  // Needs two transactions.
  kLongWords = kMaxTransactionWords + 3 * kGranuleWords,

  // The test runs from slot A and writes to pages in the middle of slot B.
  kSlotBPage = RRAM_CTRL_PARAM_NUM_DATA_PAGES / 2,
  kReadWritePage = RRAM_CTRL_PARAM_NUM_DATA_PAGES * 3 / 4,
  kReadWritePageCount = 10,
  // The pages are split into two memory protection regions of the same size.
  kRegionPageCount = kReadWritePageCount / 2,

  kReadWriteAddr = kReadWritePage * kPageBytes,
  kReadWriteWords = kReadWritePageCount * kPageBytes / sizeof(uint32_t),

  // Number of random transfers for each page configuration.
  kRandomIterations = 6,
  // Simulations use fewer and shorter random transfers, since they are slow.
  kSimRandomIterations = 2,
  kSimRandomWords = 16 * kGranuleWords,
  // Largest size of the short random transfers.
  kRandomShortWords = 8 * kGranuleWords,
};
static_assert(kLongWords <= kReadWriteWords,
              "The test data must fit into the test pages.");
static_assert(kReadWritePage >= kSlotBPage &&
                  kReadWritePage + kReadWritePageCount <=
                      kRramCtrlEmulPageBaseB,
              "The test must only write to unreserved pages of slot B.");

static uint32_t write_buf[kReadWriteWords];
static uint32_t read_buf[kReadWriteWords];
// Expected content of the words that the current test writes to.
static uint32_t expected_buf[kReadWriteWords];

// Range of the random transfers, set in `random_size_test()`.
// It is centered on the border between the two regions.
static uint32_t random_addr;
static uint32_t random_words;
// Number of random transfers for each page configuration.
static uint32_t random_iterations;

/**
 * Returns a different value for each combination of `seed` and `index`.
 */
static uint32_t pattern(uint32_t seed, uint32_t index) {
  return (seed << 24) | (index << 8) | (~index & 0xff);
}

/**
 * Makes the test pages readable and writable.
 *
 * @param cfg_0 Configuration of the first half of the pages.
 * @param cfg_1 Configuration of the second half of the pages.
 */
static void regions_setup(rram_ctrl_cfg_t cfg_0, rram_ctrl_cfg_t cfg_1) {
  const rram_ctrl_perms_t perms = {
      .read = kMultiBitBool4True,
      .write = kMultiBitBool4True,
  };
  rram_ctrl_data_region_protect(/*region=*/0, kReadWritePage, kRegionPageCount,
                                perms, cfg_0, kHardenedBoolFalse);
  rram_ctrl_data_region_protect(/*region=*/1, kReadWritePage + kRegionPageCount,
                                kRegionPageCount, perms, cfg_1,
                                kHardenedBoolFalse);
}

/**
 * Compares `word_count` words of `read_buf` to the pattern of `seed`, starting
 * at `index`.
 */
static rom_error_t check_pattern(uint32_t seed, uint32_t index,
                                 uint32_t word_count) {
  for (uint32_t i = 0; i < word_count; ++i) {
    if (read_buf[i] != pattern(seed, index + i)) {
      LOG_ERROR("Word %u: got 0x%08x, expected 0x%08x", i, read_buf[i],
                pattern(seed, index + i));
      return kErrorUnknown;
    }
  }
  return kErrorOk;
}

/**
 * Writes and reads more words than fit into a single transaction.
 */
static rom_error_t long_transfer_test(void) {
  for (uint32_t i = 0; i < kLongWords; ++i) {
    write_buf[i] = pattern(1, i);
  }
  RETURN_IF_ERROR(rram_ctrl_data_write(kReadWriteAddr, kLongWords, write_buf));

  memset(read_buf, 0, sizeof(read_buf));
  RETURN_IF_ERROR(rram_ctrl_data_read(kReadWriteAddr, kLongWords, read_buf));
  RETURN_IF_ERROR(check_pattern(1, 0, kLongWords));

  // Start in the middle of a granule and read one word more than fits into a
  // single transaction.
  memset(read_buf, 0, sizeof(read_buf));
  RETURN_IF_ERROR(rram_ctrl_data_read(kReadWriteAddr + sizeof(uint32_t),
                                      kMaxTransactionWords + 1, read_buf));
  return check_pattern(1, 1, kMaxTransactionWords + 1);
}

/**
 * Writes with all alignments of the start and the end.
 *
 * The words around the written words must keep their value.
 * The first granule is the last one of a page, so most writes cross a page
 * border.
 */
static rom_error_t write_alignment_test(void) {
  enum {
    kWindowWords = 4 * kGranuleWords,
    kMaxWords = 2 * kGranuleWords + 1,
    kWindowAddr =
        kReadWriteAddr + kPageBytes - kGranuleWords * sizeof(uint32_t),
  };
  for (uint32_t i = 0; i < kWindowWords; ++i) {
    expected_buf[i] = pattern(2, i);
  }
  RETURN_IF_ERROR(
      rram_ctrl_data_write(kWindowAddr, kWindowWords, expected_buf));

  // Each write uses a new pattern, so that all written words change.
  uint32_t seed = 3;
  for (uint32_t start = 0; start < kGranuleWords; ++start) {
    for (uint32_t count = 1; count <= kMaxWords; ++count, ++seed) {
      for (uint32_t i = 0; i < count; ++i) {
        write_buf[i] = pattern(seed, start + i);
        expected_buf[start + i] = write_buf[i];
      }
      RETURN_IF_ERROR(rram_ctrl_data_write(
          kWindowAddr + start * sizeof(uint32_t), count, write_buf));

      RETURN_IF_ERROR(rram_ctrl_data_read(kWindowAddr, kWindowWords, read_buf));
      for (uint32_t i = 0; i < kWindowWords; ++i) {
        if (read_buf[i] != expected_buf[i]) {
          LOG_ERROR("Start %u, count %u, word %u: got 0x%08x, expected 0x%08x",
                    start, count, i, read_buf[i], expected_buf[i]);
          return kErrorUnknown;
        }
      }
    }
  }
  return kErrorOk;
}

/**
 * Picks a random start and number of words within `random_words`.
 *
 * Every other range is short, since most uniformly distributed sizes are long.
 */
static void random_range(uint32_t iteration, uint32_t *start, uint32_t *count) {
  const uint32_t max_count =
      iteration % 2 == 0 ? kRandomShortWords : random_words;
  *count = rand_testutils_gen32_range(1, max_count);
  *start = rand_testutils_gen32_range(0, random_words - *count);
}

/**
 * Reads a word, counted from `random_addr`, through the host interface.
 *
 * The host interface maps the data partition into the address space of Ibex.
 */
static uint32_t host_read(uint32_t index) {
  return *(const volatile uint32_t *)(TOP_EARLGREY_RRAM_CTRL_HOST_BASE_ADDR +
                                      random_addr + index * sizeof(uint32_t));
}

/**
 * Compares `count` words of `read_buf` to `expected_buf`.
 */
static rom_error_t check_expected(const char *interface, uint32_t start,
                                  uint32_t count) {
  for (uint32_t i = 0; i < count; ++i) {
    if (read_buf[i] != expected_buf[start + i]) {
      LOG_ERROR(
          "%s read, start %u, count %u, word %u: got 0x%08x, "
          "expected 0x%08x",
          interface, start, count, i, read_buf[i], expected_buf[start + i]);
      return kErrorUnknown;
    }
  }
  return kErrorOk;
}

/**
 * Reads a range of words through the controller and the host interface and
 * compares both results to `expected_buf`.
 */
static rom_error_t read_and_check(uint32_t start, uint32_t count) {
  memset(read_buf, 0, count * sizeof(uint32_t));
  RETURN_IF_ERROR(rram_ctrl_data_read(random_addr + start * sizeof(uint32_t),
                                      count, read_buf));
  RETURN_IF_ERROR(check_expected("Controller", start, count));

  memset(read_buf, 0, count * sizeof(uint32_t));
  for (uint32_t i = 0; i < count; ++i) {
    read_buf[i] = host_read(start + i);
  }
  return check_expected("Host", start, count);
}

/**
 * Writes and reads random data with random sizes at random word offsets.
 *
 * The data is read through both the controller and the host interface.
 */
static rom_error_t random_transfers(void) {
  // Write all words, since the content is not valid after a change of the page
  // configuration.
  for (uint32_t i = 0; i < random_words; ++i) {
    expected_buf[i] = rand_testutils_gen32();
  }
  RETURN_IF_ERROR(
      rram_ctrl_data_write(random_addr, random_words, expected_buf));

  for (uint32_t i = 0; i < random_iterations; ++i) {
    uint32_t start;
    uint32_t count;
    random_range(i, &start, &count);
    for (uint32_t j = 0; j < count; ++j) {
      write_buf[j] = rand_testutils_gen32();
      expected_buf[start + j] = write_buf[j];
    }
    // The ranges are random, so print them to be able to reproduce a failure.
    LOG_INFO("Write start %u, count %u", start, count);
    // Read the old value of the first word through the host interface.
    // The host read after the write must not return this old value.
    (void)host_read(start);
    RETURN_IF_ERROR(rram_ctrl_data_write(random_addr + start * sizeof(uint32_t),
                                         count, write_buf));

    // Read the written words, and an unrelated range.
    RETURN_IF_ERROR(read_and_check(start, count));
    random_range(i, &start, &count);
    RETURN_IF_ERROR(read_and_check(start, count));
  }

  // Check that no write changed any other word.
  return read_and_check(0, random_words);
}

/**
 * Runs the random transfers with all scrambling and ECC configurations.
 *
 * The two regions have opposite configurations, so that long transfers use
 * both.
 */
static rom_error_t random_size_test(void) {
  const bool is_sim =
      kDeviceType == kDeviceSimDV || kDeviceType == kDeviceSimVerilator;
  random_iterations = is_sim ? kSimRandomIterations : kRandomIterations;
  random_words = is_sim ? kSimRandomWords : kReadWriteWords;
  random_addr =
      kReadWriteAddr + (kReadWriteWords - random_words) / 2 * sizeof(uint32_t);

  for (uint32_t round = 0; round < 4; ++round) {
    const bool scrambling = (round & 1) != 0;
    const bool ecc = (round & 2) != 0;
    LOG_INFO("First region: scrambling %u, ECC %u", scrambling, ecc);
    regions_setup(
        (rram_ctrl_cfg_t){
            .scrambling = scrambling ? kMultiBitBool4True : kMultiBitBool4False,
            .ecc = ecc ? kMultiBitBool4True : kMultiBitBool4False,
        },
        (rram_ctrl_cfg_t){
            .scrambling = scrambling ? kMultiBitBool4False : kMultiBitBool4True,
            .ecc = ecc ? kMultiBitBool4False : kMultiBitBool4True,
        });
    RETURN_IF_ERROR(random_transfers());
  }
  return kErrorOk;
}

/**
 * Checks that the test runs from slot A.
 *
 * Otherwise, the test could overwrite its own code.
 * The linker script ensures that the whole binary fits into the slot.
 */
static void check_slot(void) {
  const uint32_t code_offset =
      (uint32_t)&check_slot - TOP_EARLGREY_RRAM_CTRL_HOST_BASE_ADDR;
  CHECK(code_offset < kSlotBPage * kPageBytes,
        "The test must run from slot A, code offset: 0x%x", code_offset);
}

bool test_main(void) {
  status_t result = OK_STATUS();

  check_slot();

  // The test has its own sec_mmio table, separate from the one of the test ROM.
  sec_mmio_init();
  const rram_ctrl_cfg_t default_cfg = rram_ctrl_data_default_cfg_get();
  regions_setup(default_cfg, default_cfg);

  EXECUTE_TEST(result, long_transfer_test);
  EXECUTE_TEST(result, write_alignment_test);
  EXECUTE_TEST(result, random_size_test);

  return status_ok(result);
}
