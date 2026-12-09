// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_CRT_CHERIOT_CRT_H_
#define OPENTITAN_SW_DEVICE_LIB_CRT_CHERIOT_CRT_H_

#if !defined(__CHERIOT__)
#error "crt.h must only be included in CHERIoT mode"
#endif  // !defined(__CHERIOT__)

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

/**
 * A copy of the infinite/root memory capability,
 * for deriving MMIO capabilities at runtime.
 * This is written by the CHERIoT `crt.S`.
 */
extern void *_infinite_memory_cap;

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_LIB_CRT_CHERIOT_CRT_H_
