// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_FIRMWARE_MEASURE_CYCLES_H_
#define OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_FIRMWARE_MEASURE_CYCLES_H_

#include <stdbool.h>
#include <stdint.h>

#include "sw/device/lib/base/stdasm.h"
#include "sw/device/lib/runtime/ibex.h"

/**
 * Status words serialized in timed cryptotest uJSON responses.
 */
#define kCryptotestStatusOk UINT32_C(0xAA55AA55)
#define kCryptotestStatusFail UINT32_C(0x55AA55AA)

/**
 * Measures the Ibex `mcycle` count elapsed while executing `__VA_ARGS__` and
 * writes the delta to `cycles_out_`.
 *
 * Compiler memory barriers surround both `ibex_mcycle_read()` reads so the
 * compiler cannot hoist or sink work across the measurement window.
 *
 * @param cycles_out_ Lvalue (`uint64_t`) receiving the elapsed cycle count.
 * @param ... Statement or compound `{ ... }` block to execute and time.
 */
#define CRYPTOTEST_MEASURE_CYCLES(cycles_out_, ...)                \
  do {                                                             \
    asm volatile("" ::: "memory");                                 \
    uint64_t cryptotest_mcycle_t0_ = ibex_mcycle_read();           \
    asm volatile("" ::: "memory");                                 \
    __VA_ARGS__;                                                   \
    asm volatile("" ::: "memory");                                 \
    uint64_t cryptotest_mcycle_t1_ = ibex_mcycle_read();           \
    asm volatile("" ::: "memory");                                 \
    (cycles_out_) = cryptotest_mcycle_t1_ - cryptotest_mcycle_t0_; \
  } while (false)

#endif  // OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CRYPTOTEST_FIRMWARE_MEASURE_CYCLES_H_
