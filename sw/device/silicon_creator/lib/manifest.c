// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/manifest.h"

#include "hw/top/slot_spec.h"
#include "sw/device/silicon_creator/lib/base/chip.h"

#if defined(OPENTITAN_IS_EARLGREY) || defined(OPENTITAN_IS_ENGLISHBREAKFAST)
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"
#define NVM_SIZE_BYTES NVM_DATA_SIZE_BYTES
#elif defined(OPENTITAN_IS_DARJEELING)
#include "hw/top_darjeeling/sw/autogen/top_darjeeling.h"
#define NVM_SIZE_BYTES TOP_DARJEELING_SRAM_CTRL_MAIN_RAM_SIZE_BYTES
#else
#error unsupported top
#endif

static_assert(CHIP_ROM_EXT_SIZE_MIN >= CHIP_MANIFEST_SIZE,
              "`CHIP_ROM_EXT_SIZE_MIN` is too small");
static_assert(CHIP_ROM_EXT_SIZE_MAX >= CHIP_ROM_EXT_SIZE_MIN,
              "`CHIP_ROM_EXT_SIZE_MAX` is too small");
static_assert(CHIP_ROM_EXT_RESIZABLE_SIZE_MAX >= CHIP_ROM_EXT_SIZE_MAX,
              "`CHIP_ROM_EXT_RESIZABLE_SIZE_MAX` is too small");
static_assert(CHIP_BL0_SIZE_MIN >= CHIP_MANIFEST_SIZE,
              "`CHIP_BL0_SIZE_MIN` is too small");
static_assert(CHIP_BL0_SIZE_MAX >= CHIP_BL0_SIZE_MIN,
              "`CHIP_BL0_SIZE_MAX` is too small");
static_assert(CHIP_BL0_SIZE_MAX <=
                  ((NVM_SIZE_BYTES / 2) - CHIP_ROM_EXT_SIZE_MAX),
              "`CHIP_BL0_SIZE_MAX` is too large");

#if defined(OT_SLOT_SPEC_NVM_SLOT_SIZE) && \
    (defined(OPENTITAN_IS_EARLGREY) || defined(OPENTITAN_IS_ENGLISHBREAKFAST))
// The Bazel slot spec must describe the same slots as the NVM driver.
static_assert(OT_SLOT_SPEC_NVM_PAGE_SIZE == NVM_BYTES_PER_PAGE,
              "slot_spec `nvm_page_size` does not match NVM_BYTES_PER_PAGE");
static_assert(OT_SLOT_SPEC_NVM_SLOT_SIZE == NVM_BYTES_PER_SLOT,
              "slot_spec `nvm_slot_size` does not match NVM_BYTES_PER_SLOT");
static_assert(OT_SLOT_SPEC_NVM_SLOT_RESERVED_SIZE < OT_SLOT_SPEC_NVM_SLOT_SIZE,
              "slot_spec `nvm_slot_reserved_size` must be smaller than a slot");
static_assert(OT_SLOT_SPEC_NVM_SLOT_RESERVED_SIZE % NVM_BYTES_PER_PAGE == 0,
              "slot_spec `nvm_slot_reserved_size` must be page-aligned");
static_assert(CHIP_ROM_EXT_SIZE_MAX % NVM_BYTES_PER_PAGE == 0,
              "slot_spec `rom_ext_size` must be page-aligned");
static_assert(OT_SLOT_SPEC_NVM_SLOT_SIZE -
                      OT_SLOT_SPEC_NVM_SLOT_RESERVED_SIZE ==
                  NVM_SLOT_USABLE_SIZE_BYTES,
              "slot_spec `nvm_slot_reserved_size` does not match the NVM "
              "driver's reserved slot tail");
static_assert(
    OT_SLOT_SPEC_ROM_EXT_SLOT_A == NVM_SLOT_A_START_BYTES,
    "slot_spec `rom_ext_slot_a` does not match NVM_SLOT_A_START_BYTES");
static_assert(OT_SLOT_SPEC_OWNER_SLOT_A ==
                  OT_SLOT_SPEC_ROM_EXT_SLOT_A + OT_SLOT_SPEC_ROM_EXT_SIZE,
              "slot_spec `owner_slot_a` must follow the ROM_EXT");
static_assert(
    OT_SLOT_SPEC_ROM_EXT_SLOT_B == NVM_SLOT_B_START_BYTES,
    "slot_spec `rom_ext_slot_b` does not match NVM_SLOT_B_START_BYTES");
static_assert(OT_SLOT_SPEC_OWNER_SLOT_B ==
                  OT_SLOT_SPEC_ROM_EXT_SLOT_B + OT_SLOT_SPEC_ROM_EXT_SIZE,
              "slot_spec `owner_slot_b` must follow slot B's ROM_EXT");
static_assert(CHIP_ROM_EXT_SIZE_MAX + CHIP_BL0_SIZE_MAX <=
                  NVM_SLOT_USABLE_SIZE_BYTES,
              "ROM_EXT and BL0 overlap the reserved slot tail");
#if defined(USE_RRAM)
static_assert(OT_SLOT_SPEC_NVM_SIZE ==
                  NVM_DATA_SIZE_BYTES -
                      kRramCtrlOtpPageCount * NVM_BYTES_PER_PAGE,
              "slot_spec `nvm_size` does not match RRAM data minus OTP tail");
#endif
#endif

// Extern declarations for the inline functions in the manifest header.
extern rom_error_t manifest_check(const manifest_t *manifest);
extern manifest_digest_region_t manifest_digest_region_get(
    const manifest_t *manifest);
extern epmp_region_t manifest_code_region_get(const manifest_t *manifest);
extern uintptr_t manifest_entry_point_get(const manifest_t *manifest);
extern rom_error_t manifest_ext_get_spx_key(
    const manifest_t *manifest, const manifest_ext_spx_key_t **spx_key);
extern rom_error_t manifest_ext_get_spx_signature(
    const manifest_t *manifest,
    const manifest_ext_spx_signature_t **spx_signature);
extern rom_error_t manifest_ext_get_isfb(const manifest_t *manifest,
                                         const manifest_ext_isfb_t **isfb);
extern rom_error_t manifest_ext_get_isfb_erase(
    const manifest_t *manifest, const manifest_ext_isfb_erase_t **isfb_erase);
extern rom_error_t manifest_ext_get_secver_write(
    const manifest_t *manifest,
    const manifest_ext_secver_write_t **secver_write);
extern rom_error_t manifest_ext_get_mldsa87_key(
    const manifest_t *manifest, const manifest_ext_mldsa87_key_t **mldsa87_key);
extern rom_error_t manifest_ext_get_mldsa87_signature(
    const manifest_t *manifest,
    const manifest_ext_mldsa87_signature_t **mldsa87_signature);
