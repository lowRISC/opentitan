// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// The backend-independent half of the NVM API.
//
// Everything here compiles identically whatever the NVM technology is. The
// technology-specific half lives in one file per backend -- nvm_ctrl_rram.c,
// nvm_ctrl_flash.c -- of which the `nvm_ctrl` build rule compiles exactly
// one, chosen per top alongside the matching USE_* define.

#include "sw/device/silicon_creator/lib/nvm_ctrl.h"

#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl_internal.h"

// ---------------------------------------------------------------------------
// Named constants
// ---------------------------------------------------------------------------

const nvm_page_perms_t kNvmPagePermsReadWrite = {.read = kMultiBitBool4True,
                                                 .write = kMultiBitBool4True,
                                                 .erase = kMultiBitBool4True};
const nvm_page_perms_t kNvmPagePermsReadOnly = {.read = kMultiBitBool4True,
                                                .write = kMultiBitBool4False,
                                                .erase = kMultiBitBool4False};
const nvm_page_perms_t kNvmPagePermsNone = {.read = kMultiBitBool4False,
                                            .write = kMultiBitBool4False,
                                            .erase = kMultiBitBool4False};
const nvm_page_perms_t kNvmPagePermsErase = {.read = kMultiBitBool4False,
                                             .write = kMultiBitBool4False,
                                             .erase = kMultiBitBool4True};

const nvm_page_cfg_t kNvmPageCfgScrambled = {.scrambling = kMultiBitBool4True,
                                             .ecc = kMultiBitBool4True,
                                             .he = kMultiBitBool4False};
const nvm_page_cfg_t kNvmPageCfgPlain = {.scrambling = kMultiBitBool4False,
                                         .ecc = kMultiBitBool4True,
                                         .he = kMultiBitBool4False};
const nvm_page_cfg_t kNvmPageCfgRaw = {.scrambling = kMultiBitBool4False,
                                       .ecc = kMultiBitBool4False,
                                       .he = kMultiBitBool4False};

const nvm_page_cfg_t kNvmCertInfoPageCfg = {.scrambling = kMultiBitBool4True,
                                            .ecc = kMultiBitBool4True,
                                            .he = kMultiBitBool4False};
const nvm_page_perms_t kNvmCertInfoPageCreatorAccess = {
    .read = kMultiBitBool4True,
    .write = kMultiBitBool4True,
    .erase = kMultiBitBool4True};
const nvm_page_perms_t kNvmCertInfoPageOwnerAccess = {
    .read = kMultiBitBool4True,
    .write = kMultiBitBool4False,
    .erase = kMultiBitBool4False};

// ---------------------------------------------------------------------------
// Wire-format bridge
// ---------------------------------------------------------------------------

rom_error_t nvm_ctrl_info_page_lookup(uint8_t bank, uint8_t page,
                                      nvm_info_page_t *out) {
  if ((uint32_t)bank >= (uint32_t)kNvmWireFormatBankCount ||
      (uint32_t)page >= (uint32_t)kNvmInfoPagesPerBank) {
    return kErrorNvmCtrlInvalidInfoPage;
  }
  *out = (nvm_info_page_t)(bank * kNvmInfoPagesPerBank + page);
  return kErrorOk;
}

const nvm_info_page_t kNvmPagesNoOwnerAccess[] = {
    kNvmInfoPageFactoryId,        kNvmInfoPageCreatorSecret,
    kNvmInfoPageOwnerSecret,      kNvmInfoPageWaferAuthSecret,
    kNvmInfoPageBootData0,        kNvmInfoPageBootData1,
    kNvmInfoPageCreatorReserved0,
};

// `kNvmPagesNoOwnerAccessCount` is spelled out in nvm_ctrl_internal.h, since
// the backends see only the declaration above and `ARRAYSIZE` needs the
// definition. Keep the two in step.
static_assert(ARRAYSIZE(kNvmPagesNoOwnerAccess) == kNvmPagesNoOwnerAccessCount,
              "kNvmPagesNoOwnerAccessCount must match the table above");

void nvm_ctrl_cert_info_page_creator_cfg(nvm_info_page_t page) {
  nvm_ctrl_info_cfg_set(page, kNvmCertInfoPageCfg);
  nvm_ctrl_info_perms_set(page, kNvmCertInfoPageCreatorAccess);
}

void nvm_ctrl_cert_info_page_owner_restrict(nvm_info_page_t page) {
  nvm_ctrl_info_perms_set(page, kNvmCertInfoPageOwnerAccess);
  nvm_ctrl_info_cfg_lock(page);
}
