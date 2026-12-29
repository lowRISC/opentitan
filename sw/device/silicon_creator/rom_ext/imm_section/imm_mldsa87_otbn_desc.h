// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_EXT_IMM_SECTION_IMM_MLDSA87_OTBN_DESC_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_EXT_IMM_SECTION_IMM_MLDSA87_OTBN_DESC_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa_verify_otbn_app.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

/**
 * Validates an immutable-section `mldsa87_otbn_desc_t` descriptor located
 * within `[imm_start, imm_end)` of expected length `imm_size`.
 *
 * Performs Checks 1-5 across the immutable section footer
 * (`imm_section_version_t`), descriptor header/base address, embedded IMEM/DMEM
 * spans, and all 10 OTBN DMEM symbol addresses. Exposed for host unit testing;
 * on RV32, `mldsa_otbn_app_resolve()` delegates directly to this function using
 * the linker-provided `_rom_ext_immutable_{start,end,size}` symbols.
 *
 * @param imm_start Base address of the immutable section.
 * @param imm_end Exclusive end address of the immutable section.
 * @param imm_size Expected immutable section size in bytes.
 * @param[out] desc Receives the validated descriptor pointer on success, or
 *                  NULL on error.
 * @return `kErrorOk` on success, or `kErrorSigverifyBadMldsaOtbnDesc`.
 */
OT_WARN_UNUSED_RESULT
rom_error_t imm_mldsa87_otbn_desc_validate(uintptr_t imm_start,
                                           uintptr_t imm_end, size_t imm_size,
                                           const mldsa87_otbn_desc_t **desc);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_ROM_EXT_IMM_SECTION_IMM_MLDSA87_OTBN_DESC_H_
