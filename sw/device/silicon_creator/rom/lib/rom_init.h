// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_LIB_ROM_INIT_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_LIB_ROM_INIT_H_

#include <stdint.h>

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/rom/lib/rom.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

/**
 * A RAM copy of the OTP word controlling how to handle NVM ECC errors.
 *
 * Shared with the assembly NVM exception handler
 * (`sw/device/silicon_creator/lib/flash_exc_handler.S` or
 * `sw/device/silicon_creator/lib/rram_exc_handler.S`, depending on the top).
 */
extern uint32_t nvm_ecc_exc_handler_en;

/**
 * Performs once-per-boot initialization of ROM modules and peripherals.
 *
 * Initializes the sec_mmio context, discarding any sec_mmio state registered
 * before this call: `sec_mmio_init()` resets the global
 * `sec_mmio_ctx.check_count` (sw/device/silicon_creator/lib/base/sec_mmio.c)
 * to 0 regardless of its value on entry. On success, leaves
 * `check_count == 2` (one internal `sec_mmio_check_values()` +
 * `sec_mmio_check_counters()` pair).
 *
 * @param ctx[in,out] The ROM context.
 * @return Result of the operation.
 */
OT_WARN_UNUSED_RESULT rom_error_t rom_init(rom_ctx_t *ctx);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_LIB_ROM_INIT_H_
