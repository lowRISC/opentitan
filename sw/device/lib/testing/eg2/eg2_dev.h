// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_DEV_H_
#define OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_DEV_H_

/**
 * @file
 * @brief The register windows of Earl Grey 2, reached the same way in both
 * execution modes.
 *
 * A device is named by its DT instance ID (`kDtInstanceIdUart0`). `eg2_dev()`
 * returns a pointer to the device's primary register window: in RISC-V mode the
 * address made into a pointer, in CHERIoT mode a capability derived from the
 * memory root with exact bounds on the window. Bases and sizes come from
 * `hw/top/top_earlgrey.h`.
 */

#include <stddef.h>
#include <stdint.h>

#include "hw/top/dt/api.h"

#ifdef __cplusplus
extern "C" {
#endif

/** The device's register window: base pointer, valid for the window's size. */
volatile uint32_t *eg2_dev(dt_instance_id_t id);

/** The window's base address; 0 for a device without a window here. */
uint32_t eg2_dev_base(dt_instance_id_t id);

/** The window's size in bytes; 0 for a device without a window here. */
uint32_t eg2_dev_size(dt_instance_id_t id);

/**
 * The window's name in the top description, e.g. "uart0" or "otp_ctrl.core".
 */
const char *eg2_dev_name(dt_instance_id_t id);

/** Reads the 32-bit register at `offset` bytes into the device's window. */
uint32_t eg2_dev_read32(dt_instance_id_t id, uint32_t offset);

/** Writes the 32-bit register at `offset` bytes into the device's window. */
void eg2_dev_write32(dt_instance_id_t id, uint32_t offset, uint32_t value);

/**
 * Writes a shadowed register: the same value twice, as its update protocol
 * requires.
 */
void eg2_dev_write32_shadowed(dt_instance_id_t id, uint32_t offset,
                              uint32_t value);

#ifdef __cplusplus
}  // extern "C"
#endif

#endif  // OPENTITAN_SW_DEVICE_LIB_TESTING_EG2_EG2_DEV_H_
