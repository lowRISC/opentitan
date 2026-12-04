// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_RND_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_RND_H_

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/drivers/lifecycle.h"
#include "sw/device/silicon_creator/lib/error.h"

#ifdef __cplusplus
extern "C" {
#endif

/**
 * Compares the CRC32 of the ENTROPY_SRC configuration registers with the
 * boot-time / bypass mode or FIPS / CC compliant value in OTP if the OTP value
 * is programmed, i.e., non zero. In addition, unconditionally verifies the
 * BOOT_INS_CMD register of EDN0 when the CREATOR_SW_CFG_RNG_EN OTP value is set
 * to `kHardenedBoolTrue`.
 *
 * This function does not check the CRC32 in TEST_UNLOCKED* life cycle states to
 * allow a test program to configure the ENTROPY_SRC block before transitioning
 * to other life cycle states.
 *
 * @param lc_state Life cycle state of the device.
 * @param boot_mode Whether the configuration should be checked against the
 * boot-time / bypass mode digest.
 * @return result of the operation.
 */
OT_WARN_UNUSED_RESULT
rom_error_t rnd_health_config_check(lifecycle_state_t lc_state,
                                    hardened_bool_t boot_mode);

/**
 * Returns a random word from the RISC-V Ibex core wrapper.
 *
 * Requires EDN0 and CSRNG to be enabled and running. Requires the
 * CREATOR_SW_CFG_RNG_EN OTP value set to `kHardenedBoolTrue` in order to enable
 * the use of entropy, otherwise it only returns the sum of a value from a
 * deterministic random number stream and the current value of the MCYCLE CSR
 * register.
 *
 * @returns MCYCLE CSR + entropy value.
 */
OT_WARN_UNUSED_RESULT
uint32_t rnd_uint32(void);

#ifdef __cplusplus
}
#endif

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_RND_H_
