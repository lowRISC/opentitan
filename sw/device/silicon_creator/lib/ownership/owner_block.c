// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/ownership/owner_block.h"

#include <stddef.h>

#include "sw/device/lib/base/bitfield.h"
#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/lib/base/multibits.h"
#include "sw/device/silicon_creator/lib/base/chip.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/boot_data.h"
#include "sw/device/silicon_creator/lib/drivers/pinmux.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"

// RAM copy of the owner INFO pages from NVM.
owner_block_t owner_page[2];
owner_page_status_t owner_page_valid[2];

enum {
  // Page count of one firmware slot (A or B). Each NVM bank holds
  // `NVM_NUM_BANKS == 1 ? 2 : 1` slot(s); see `NVM_PAGES_PER_SLOT`.
  kNvmSlotSize = NVM_PAGES_PER_SLOT,
  kNvmPageSize = NVM_BYTES_PER_PAGE,
  kNvmTotalSize = 2 * kNvmSlotSize,

  // SlotA/B start/end (excluding the reserved region)
  kNvmSlotAStart = 0,
  kNvmSlotAEnd = NVM_SLOT_A_END_BYTES / kNvmPageSize,
  kNvmSlotBStart = kNvmSlotSize,
  kNvmSlotBEnd = NVM_SLOT_B_END_BYTES / kNvmPageSize,

  kRomExtSizeInPages = CHIP_ROM_EXT_SIZE_MAX / kNvmPageSize,
  kRomExtAStart = 0 / kNvmPageSize,
  kRomExtAEnd = kRomExtAStart + kRomExtSizeInPages,
  kRomExtBStart = kNvmSlotSize + kRomExtAStart,
  kRomExtBEnd = kRomExtBStart + kRomExtSizeInPages,

  kRomExtRegions = 2,
  kProtectSlots = 8,
};

hardened_bool_t owner_block_owner_key_equal(void) {
  if (launder32(owner_page[0].ownership_key_alg) !=
      launder32(owner_page[1].ownership_key_alg)) {
    return kHardenedBoolFalse;
  }
  HARDENED_CHECK_EQ(owner_page[0].ownership_key_alg,
                    owner_page[1].ownership_key_alg);
  return hardened_memeq(owner_page[0].owner_key.raw,
                        owner_page[1].owner_key.raw,
                        ARRAYSIZE(owner_page[0].owner_key.raw));
}

hardened_bool_t owner_block_newversion_mode(void) {
  if (owner_page_valid[0] == kOwnerPageStatusSealed &&
      (owner_page[0].update_mode == kOwnershipUpdateModeNewVersion ||
       owner_page[0].update_mode == kOwnershipUpdateModeSelfVersion ||
       owner_page[0].update_mode == kOwnershipUpdateModeAnyVersion)) {
    return kHardenedBoolTrue;
  }
  return kHardenedBoolFalse;
}

hardened_bool_t owner_block_page1_valid_for_transfer(boot_data_t *bootdata) {
  if (bootdata->ownership_state == kOwnershipStateLockedOwner &&
      owner_page_valid[1] == kOwnerPageStatusSealed) {
    return kHardenedBoolTrue;
  }
  if (owner_page_valid[1] == kOwnerPageStatusSigned) {
    hmac_digest_t digest;
    switch (bootdata->ownership_state) {
      case kOwnershipStateUnlockedAny:
        // In UnlockedAny, any valid (signed) Owner Page 1 is acceptable.
        return kHardenedBoolTrue;
      case kOwnershipStateUnlockedSelf:
        // In UnlockedSelf, the owner key must be the same.  If not,
        // skip parsing of Owner Page 1.
        if (owner_block_owner_key_equal() == kHardenedBoolTrue) {
          return kHardenedBoolTrue;
        }
        break;
      case kOwnershipStateUnlockedEndorsed:
        // In UnlockedEndorsed, the owner key must match the key endorsed by the
        // next_owner field in bootdata.  If not, skip parsing owner page 1.
        hmac_sha256_init();
        hmac_sha256_update(&owner_page[1].ownership_key_alg,
                           sizeof(owner_page[1].ownership_key_alg));
        hmac_sha256_update(owner_page[1].owner_key.raw,
                           sizeof(owner_page[1].owner_key.raw));
        hmac_sha256_process();
        hmac_sha256_final(&digest);
        if (hardened_memeq(bootdata->next_owner, digest.digest,
                           ARRAYSIZE(digest.digest)) == kHardenedBoolTrue) {
          return kHardenedBoolTrue;
        }
        break;
      default:
          /* nothing */;
    }
  }
  return kHardenedBoolFalse;
}

static inline hardened_bool_t is_owner_page(const uint8_t bank,
                                            const uint8_t page) {
  // On earlgrey_a1, in banks 0 and 1, pages 5-8 (inclusive) are reserved
  // for the owner.
  if (page >= 5 && page <= 8) {
    return kHardenedBoolTrue;
  }
  return kHardenedBoolFalse;
}

// These checking functions aren't defined in owner_block.h because they aren't
// meant to be public APIs.  They aren't static so we can access the symbols in
// the unit test program.

// Checks if the half-open range [start..end) overlaps with the ROM_EXT region.
// The RomExt_Start/End constants are also expressed as half-open ranges.
hardened_bool_t rom_ext_nvm_overlap(uint32_t start, uint32_t end) {
  return (start < kRomExtAEnd && end > kRomExtAStart) ||
                 (start < kRomExtBEnd && end > kRomExtBStart)
             ? kHardenedBoolTrue
             : kHardenedBoolFalse;
}

// Checks if the half-open range [start..end) is exclusively within the ROM_EXT
// region. The RomExt_Start/End constants are also expressed as half-open
// ranges.
hardened_bool_t rom_ext_nvm_exclusive(uint32_t start, uint32_t end) {
  return (kRomExtAStart <= start && start < kRomExtAEnd &&
          kRomExtAStart < end && end <= kRomExtAEnd) ||
                 (kRomExtBStart <= start && start < kRomExtBEnd &&
                  kRomExtBStart < end && end <= kRomExtBEnd)
             ? kHardenedBoolTrue
             : kHardenedBoolFalse;
}

rom_error_t owner_block_application_key_check(
    const owner_application_key_t *key) {
  if (key->header.length < offsetof(owner_application_key_t, data)) {
    return kErrorOwnershipInvalidTagLength;
  }
  size_t expected_len = 0;
  switch (key->key_alg) {
    case kOwnershipKeyAlgEcdsaP256:
      expected_len = kTlvLenApplicationKeyEcdsa;
      break;
    case kOwnershipKeyAlgHybridSpxPure:
    case kOwnershipKeyAlgHybridSpxPrehash:
      expected_len = kTlvLenApplicationKeyHybrid;
      break;
    case kOwnershipKeyAlgMldsa87Only:
    case kOwnershipKeyAlgMldsa87Hybrid:
      expected_len = kTlvLenApplicationKeyMldsa87;
      break;
    default:
      return kErrorOwnershipInvalidAlgorithm;
  }
  if (key->header.length != expected_len) {
    return kErrorOwnershipInvalidTagLength;
  }
  return kErrorOk;
}

rom_error_t owner_block_nvm_info_check(const owner_nvm_info_config_t *info) {
  if (info->header.length < sizeof(owner_nvm_info_config_t)) {
    return kErrorOwnershipInvalidTagLength;
  }
  size_t len = (info->header.length - sizeof(owner_nvm_info_config_t));
  // Determine if the non-header length is an even multiple of the per-page
  // configuration item size.
  if (len % sizeof(owner_info_page_t) != 0) {
    return kErrorOwnershipInvalidTagLength;
  }
  len /= sizeof(owner_info_page_t);
  const owner_info_page_t *config = info->config;
  for (size_t i = 0; i < len; ++i, ++config) {
    if (is_owner_page(config->bank, config->page) != kHardenedBoolTrue) {
      return kErrorOwnershipBadInfoPage;
    }
  }
  return kErrorOk;
}

rom_error_t owner_block_rescue_check(const owner_rescue_config_t *rescue) {
  if (rescue->header.length < sizeof(owner_rescue_config_t)) {
    return kErrorOwnershipInvalidTagLength;
  }
  uint32_t end = rescue->start + rescue->size;
  if (rescue->start < kRomExtSizeInPages || end > kNvmSlotSize) {
    return kErrorOwnershipInvalidRescueBounds;
  }
  return kErrorOk;
}

// This weak function allows downstream ROM_EXT builds to provide
// sku-specific default config.
OT_WEAK
void owner_config_default(owner_config_t *config) {
  // Use a bogus pointer value to avoid the all-zeros pattern of NULL.
  config->nvm = (const owner_nvm_config_t *)kHardenedBoolFalse;
  config->info = (const owner_nvm_info_config_t *)kHardenedBoolFalse;
  config->rescue = (const owner_rescue_config_t *)kHardenedBoolFalse;
  config->isfb = (const owner_isfb_config_t *)kHardenedBoolFalse;
  config->sram_exec = kOwnerSramExecModeDisabledLocked;
  config->boot_svc_after_wakeup = kHardenedBoolFalse;
}

rom_error_t owner_block_parse(const owner_block_t *block,
                              hardened_bool_t check_only,
                              owner_config_t *config,
                              owner_application_keyring_t *keyring) {
  if (block->header.tag != kTlvTagOwner)
    return kErrorOwnershipInvalidTag;
  if (block->header.length != sizeof(owner_block_t))
    return kErrorOwnershipInvalidTagLength;
  if (block->header.version.major != 0)
    return kErrorOwnershipOWNRVersion;

  if (check_only == kHardenedBoolFalse) {
    owner_config_default(config);
    config->sram_exec = block->sram_exec_mode;
    config->boot_svc_after_wakeup = block->boot_svc_after_wakeup;
  }

  uint32_t remain = sizeof(block->data);
  uint32_t offset = 0;
  while (remain >= sizeof(tlv_header_t)) {
    const tlv_header_t *item = (const tlv_header_t *)(block->data + offset);
    if (item->tag == kTlvTagNotPresent) {
      break;
    }
    if (item->length < 8 || item->length > remain || item->length % 4 != 0) {
      return kErrorOwnershipInvalidTagLength;
    }
    remain -= item->length;
    offset += item->length;
    uint32_t tag = item->tag;
    switch (launder32(item->tag)) {
      case kTlvTagApplicationKey:
        HARDENED_CHECK_EQ(tag, kTlvTagApplicationKey);
        if (item->version.major != 0)
          return kErrorOwnershipAPPKVersion;

        HARDENED_RETURN_IF_ERROR(owner_block_application_key_check(
            (const owner_application_key_t *)item));
        if (check_only == kHardenedBoolFalse) {
          if (keyring->length >= ARRAYSIZE(keyring->key)) {
            return kErrorOwnershipInvalidTagLength;
          }
          keyring->key[keyring->length++] =
              (const owner_application_key_t *)item;
        }
        break;
      case kTlvTagNvmConfig:
        HARDENED_CHECK_EQ(tag, kTlvTagNvmConfig);
        if (item->version.major != 0)
          return kErrorOwnershipFLSHVersion;
        if (check_only == kHardenedBoolFalse) {
          if ((hardened_bool_t)config->nvm != kHardenedBoolFalse)
            return kErrorOwnershipDuplicateItem;
          config->nvm = (const owner_nvm_config_t *)item;
        } else {
          HARDENED_RETURN_IF_ERROR(
              owner_block_nvm_check((const owner_nvm_config_t *)item));
        }
        break;
      case kTlvTagInfoConfig:
        HARDENED_CHECK_EQ(tag, kTlvTagInfoConfig);
        if (item->version.major != 0)
          return kErrorOwnershipINFOVersion;
        if (check_only == kHardenedBoolFalse) {
          if ((hardened_bool_t)config->info != kHardenedBoolFalse)
            return kErrorOwnershipDuplicateItem;
          config->info = (const owner_nvm_info_config_t *)item;
        } else {
          HARDENED_RETURN_IF_ERROR(owner_block_nvm_info_check(
              (const owner_nvm_info_config_t *)item));
        }
        break;
      case kTlvTagRescueConfig:
        HARDENED_CHECK_EQ(tag, kTlvTagRescueConfig);
        if (item->version.major != 0)
          return kErrorOwnershipRESQVersion;
        if (check_only == kHardenedBoolFalse) {
          if ((hardened_bool_t)config->rescue != kHardenedBoolFalse)
            return kErrorOwnershipDuplicateItem;
          config->rescue = (const owner_rescue_config_t *)item;
          owner_block_rescue_apply(config->rescue);
        } else {
          HARDENED_RETURN_IF_ERROR(
              owner_block_rescue_check((const owner_rescue_config_t *)item));
        }
        break;
      case kTlvTagIntegrationSpecificFirmwareBinding:
        HARDENED_CHECK_EQ(tag, kTlvTagIntegrationSpecificFirmwareBinding);
        if (item->version.major != 0)
          return kErrorOwnershipISFBVersion;
        if (check_only == kHardenedBoolFalse) {
          if ((hardened_bool_t)config->isfb != kHardenedBoolFalse)
            return kErrorOwnershipDuplicateItem;
          config->isfb = (const owner_isfb_config_t *)item;
        } else {
          HARDENED_RETURN_IF_ERROR(
              owner_isfb_config_check((const owner_isfb_config_t *)item));
        }
        break;
      default:
        return kErrorOwnershipInvalidTag;
    }
  }
  return kErrorOk;
}

// `slot_end` is the exclusive upper bound a region is allowed to reach within
// the slot.
static hardened_bool_t in_nvm_slot(uint32_t slot_start, uint32_t slot_end,
                                   uint32_t start, uint32_t end) {
  return (slot_start <= start && start < slot_end && slot_start < end &&
          end <= slot_end)
             ? kHardenedBoolTrue
             : kHardenedBoolFalse;
}

rom_error_t owner_block_nvm_check(const owner_nvm_config_t *nvm) {
  if (nvm->header.length < sizeof(owner_nvm_config_t)) {
    return kErrorOwnershipInvalidTagLength;
  }
  size_t len = (nvm->header.length - sizeof(owner_nvm_config_t));
  // Determine if the non-header length is an even multiple of the per-region
  // configuration item size.
  if (len % sizeof(owner_nvm_region_t) != 0) {
    return kErrorOwnershipInvalidTagLength;
  }
  len /= sizeof(owner_nvm_region_t);
  if (len > kProtectSlots - kRomExtRegions) {
    return kErrorOwnershipNvmConfigLength;
  }

  uint32_t num_slot_a = 0;
  uint32_t num_slot_b = 0;
  const owner_nvm_region_t *config = nvm->config;
  uint32_t crypt = 0;
  for (size_t i = 0; i < len; ++i, ++config, crypt += 0x11111111) {
    // A region must contain at least one page.
    if (config->size == 0) {
      return kErrorOwnershipNvmConfigBounds;
    }
    uint32_t start = config->start;
    uint32_t end = start + config->size;
    // When checking the NVM configuration, a region is a ROM_EXT region if
    // it overlaps the ROM_EXT bounds.  It is an error to accept a new config
    // with a NVM region that overlaps the ROM_EXT.
    if (rom_ext_nvm_overlap(start, end) == kHardenedBoolTrue) {
      return kErrorOwnershipNvmConfigRomExt;
    } else if (in_nvm_slot(kNvmSlotAStart, kNvmSlotAEnd, start, end) ==
               kHardenedBoolTrue) {
      num_slot_a += 1;
      if (num_slot_a > NVM_CONFIG_REGIONS_PER_SLOT) {
        return kErrorOwnershipNvmConfigSlots;
      }
    } else if (in_nvm_slot(kNvmSlotBStart, kNvmSlotBEnd, start, end) ==
               kHardenedBoolTrue) {
      num_slot_b += 1;
      if (num_slot_b > NVM_CONFIG_REGIONS_PER_SLOT) {
        return kErrorOwnershipNvmConfigSlots;
      }
    } else {
      // NVM regions are not allowed to span between slots or extend beyond
      // the end of NVM.
      return kErrorOwnershipNvmConfigBounds;
    }
  }
  return kErrorOk;
}

rom_error_t owner_isfb_config_check(const owner_isfb_config_t *isfb) {
  if (isfb->header.length < sizeof(owner_isfb_config_t)) {
    return kErrorOwnershipInvalidTagLength;
  }
  if (is_owner_page(isfb->bank, isfb->page) == kHardenedBoolFalse) {
    return kErrorOwnershipISFBPage;
  }
  if (isfb->product_words > 256) {
    return kErrorOwnershipISFBSize;
  }
  return kErrorOk;
}

rom_error_t owner_block_nvm_apply(const owner_nvm_config_t *nvm,
                                  uint32_t config_side, uint32_t owner_lockdown,
                                  uint32_t *mp_index) {
  if ((hardened_bool_t)nvm == kHardenedBoolFalse) {
    // If there is no NVM configuration, there is nothing to do in this
    // function.
    return kErrorOk;
  }
  // We don't check `mp_index` for null because:
  // - it is a programming error to pass null for that parameter.
  // - if we were to return an error, we'd either skip NVM configuration or
  //   bail out of the boot flow, resulting in a boot fault.
  // - if an attacker were to fault the value to null, we don't want an error
  //   case to cause skipping NVM configuration.  By allowing a read to null,
  //   a fault will occur and reboot the chip.

  // TODO: Hardening: lockdown should be one of kBootSlotA, kBootSlotB or
  // kHardenedBoolFalse.
  uint32_t start = config_side == kBootSlotA   ? kNvmSlotAStart
                   : config_side == kBootSlotB ? kNvmSlotBStart
                                               : 0xFFFFFFFF;
  uint32_t end = config_side == kBootSlotA   ? kNvmSlotAEnd
                 : config_side == kBootSlotB ? kNvmSlotBEnd
                                             : 0;
  size_t len = (nvm->header.length - sizeof(owner_nvm_config_t)) /
               sizeof(owner_nvm_region_t);
  if (len > kProtectSlots - kRomExtRegions) {
    return kErrorOwnershipNvmConfigLength;
  }

  const owner_nvm_region_t *config = nvm->config;
  uint32_t crypt = 0;
  for (size_t i = 0; i < len; ++i, ++config, crypt += 0x11111111) {
    if (config->start >= start && config->start + config->size <= end) {
      uint32_t val = config->properties ^ crypt;
      nvm_page_cfg_t cfg = {
          .scrambling = bitfield_field32_read(val, OWNER_NVM_CONFIG_SCRAMBLE),
          .ecc = bitfield_field32_read(val, OWNER_NVM_CONFIG_ECC),
          .he = bitfield_field32_read(val, OWNER_NVM_CONFIG_HIGH_ENDURANCE),
      };
      val = config->access ^ crypt;
      nvm_page_perms_t perm = {
          .read = bitfield_field32_read(val, OWNER_NVM_CONFIG_READ),
          .write = bitfield_field32_read(val, OWNER_NVM_CONFIG_PROGRAM),
          .erase = bitfield_field32_read(val, OWNER_NVM_CONFIG_ERASE),
      };

      uint32_t pwp =
          bitfield_field32_read(val, OWNER_NVM_CONFIG_PROTECT_WHEN_PRIMARY);
      hardened_bool_t lock =
          bitfield_field32_read(val, OWNER_NVM_CONFIG_LOCK) !=
                  kMultiBitBool4False
              ? kHardenedBoolTrue
              : kHardenedBoolFalse;

      // Flash region is an owner region.
      // If the config_side is the same as the owner lockdown side, and
      // protect_when_primary is requested, deny write/erase to the region.
      if (config_side == owner_lockdown && pwp != kMultiBitBool4False) {
        perm.write = kMultiBitBool4False;
        perm.erase = kMultiBitBool4False;
      }

      // If we aren't in a lockdown state, then do not lock the region
      // configuration via the nvm_ctrl regwen bits.
      if (owner_lockdown == kHardenedBoolFalse) {
        lock = kHardenedBoolFalse;
      }

      if (*mp_index < 2 * NVM_CONFIG_REGIONS_PER_SLOT) {
        // We can only apply the region protection of mp_index is
        // within its acceptable bounds.
        nvm_ctrl_data_region_protect(kRomExtRegions + *mp_index, config->start,
                                     config->size, perm, cfg, lock);
        SEC_MMIO_WRITE_INCREMENT(kNvmCtrlSecMmioDataRegionProtect +
                                 (lock == kHardenedBoolTrue
                                      ? kNvmCtrlSecMmioDataRegionProtectLock
                                      : 0));
      }
      *mp_index += 1;
    }
  }
  return kErrorOk;
}

rom_error_t owner_block_info_apply(const owner_nvm_info_config_t *info) {
  if ((hardened_bool_t)info == kHardenedBoolFalse)
    return kErrorOk;
  size_t len = (info->header.length - sizeof(owner_nvm_info_config_t)) /
               sizeof(owner_info_page_t);
  const owner_info_page_t *config = info->config;
  uint32_t crypt = 0;
  for (size_t i = 0; i < len; ++i, ++config, crypt += 0x11111111) {
    if (is_owner_page(config->bank, config->page) == kHardenedBoolTrue) {
      nvm_info_page_t page;
      HARDENED_RETURN_IF_ERROR(
          nvm_ctrl_info_page_lookup(config->bank, config->page, &page));
      uint32_t val = config->properties ^ crypt;
      nvm_page_cfg_t cfg = {
          .scrambling = bitfield_field32_read(val, OWNER_NVM_CONFIG_SCRAMBLE),
          .ecc = bitfield_field32_read(val, OWNER_NVM_CONFIG_ECC),
          .he = bitfield_field32_read(val, OWNER_NVM_CONFIG_HIGH_ENDURANCE),
      };
      nvm_ctrl_info_cfg_set(page, cfg);

      val = config->access ^ crypt;
      nvm_page_perms_t perm = {
          .read = bitfield_field32_read(val, OWNER_NVM_CONFIG_READ),
          .write = bitfield_field32_read(val, OWNER_NVM_CONFIG_PROGRAM),
          .erase = bitfield_field32_read(val, OWNER_NVM_CONFIG_ERASE),
      };
      nvm_ctrl_info_perms_set(page, perm);
    }
  }
  return kErrorOk;
}

rom_error_t owner_block_info_lockdown(const owner_nvm_info_config_t *info) {
  if ((hardened_bool_t)info == kHardenedBoolFalse)
    return kErrorOk;
  size_t len = (info->header.length - sizeof(owner_nvm_info_config_t)) /
               sizeof(owner_info_page_t);
  const owner_info_page_t *config = info->config;
  uint32_t crypt = 0;
  for (size_t i = 0; i < len; ++i, ++config, crypt += 0x11111111) {
    if (is_owner_page(config->bank, config->page) == kHardenedBoolTrue) {
      nvm_info_page_t page;
      HARDENED_RETURN_IF_ERROR(
          nvm_ctrl_info_page_lookup(config->bank, config->page, &page));
      uint32_t val = config->access ^ crypt;
      if (bitfield_field32_read(val, OWNER_NVM_CONFIG_LOCK) !=
          kMultiBitBool4False) {
        nvm_ctrl_info_cfg_lock(page);
        SEC_MMIO_WRITE_INCREMENT(kNvmCtrlSecMmioInfoCfgLock);
      }
    }
  }
  return kErrorOk;
}

rom_error_t owner_block_info_isfb_erase_enable(
    boot_data_t *bootdata, const owner_config_t *owner_config) {
  if (bootdata->ownership_state != kOwnershipStateLockedOwner)
    return kErrorOk;
  // Check whether the ISFB configuration exists.
  if ((hardened_bool_t)owner_config->isfb == kHardenedBoolFalse)
    return kErrorOk;
  // Check whether the FLASH INFO configuration exists.
  if ((hardened_bool_t)owner_config->info == kHardenedBoolFalse)
    return kErrorOk;

  const owner_nvm_info_config_t *info = owner_config->info;
  size_t len = (info->header.length - sizeof(owner_nvm_info_config_t)) /
               sizeof(owner_info_page_t);

  const owner_info_page_t *config = info->config;
  uint32_t crypt = 0;
  for (size_t i = 0; i < len; ++i, ++config, crypt += 0x11111111) {
    if (is_owner_page(config->bank, config->page) == kHardenedBoolTrue &&
        config->bank == owner_config->isfb->bank &&
        config->page == owner_config->isfb->page) {
      nvm_info_page_t page;
      HARDENED_RETURN_IF_ERROR(
          nvm_ctrl_info_page_lookup(config->bank, config->page, &page));

      uint32_t val = config->access ^ crypt;
      nvm_page_perms_t perm = {
          .read = bitfield_field32_read(val, OWNER_NVM_CONFIG_READ),
          .write = bitfield_field32_read(val, OWNER_NVM_CONFIG_PROGRAM),
          .erase = kMultiBitBool4True,
      };
      nvm_ctrl_info_perms_set(page, perm);
    }
  }
  return kErrorOk;
}

rom_error_t owner_block_rescue_apply(const owner_rescue_config_t *rescue) {
  rescue_detect_t detect = bitfield_field32_read(rescue->detect, RESCUE_DETECT);
  uint32_t index = bitfield_field32_read(rescue->detect, RESCUE_DETECT_INDEX);
  bool pull_en =
      bitfield_bit32_read(rescue->gpio, RESCUE_MISC_GPIO_PULL_EN_BIT);
  bool gpio_value =
      bitfield_bit32_read(rescue->gpio, RESCUE_MISC_GPIO_VALUE_BIT);
  switch (detect) {
    case kRescueDetectGpio:
      if (index <= kTopEarlgreyMuxedPadsLast) {
        // Read the rescue pad with the GPIO pin that can be muxed to it.
        // For EG gpio0 pin i owns MIO pad i, gpio1 pin i owns MIO pad 32 + i.
        // The pad index is two less than the peripheral input select due to
        // the static options.
        uint32_t bank = index / 32;
        uint32_t pin = index % 32;
        uint32_t periph = kTopEarlgreyPinmuxPeripheralInGpio0Gpio0 +
                          bank * (kTopEarlgreyPinmuxPeripheralInGpio1Gpio0 -
                                  kTopEarlgreyPinmuxPeripheralInGpio0Gpio0) +
                          pin;
        pinmux_configure_input(periph, index + 2);
        // If configured, enable the pull resistor in the opposite direction of
        // the detection value.
        pinmux_enable_pull(index, pull_en, !gpio_value);
      }
      break;
    default:
        /* nothing to do */;
  }
  return kErrorOk;
}

rom_error_t owner_keyring_find_key(const owner_application_keyring_t *keyring,
                                   uint32_t key_id, size_t *index) {
  for (size_t i = 0; i < keyring->length && i < ARRAYSIZE(keyring->key); ++i) {
    uint32_t id = keyring->key[i]->data.id;
    switch (keyring->key[i]->key_alg) {
      case kOwnershipKeyAlgEcdsaP256:
      case kOwnershipKeyAlgSpxPure:
      case kOwnershipKeyAlgSpxPrehash:
        break;
      case kOwnershipKeyAlgHybridSpxPure:
      case kOwnershipKeyAlgHybridSpxPrehash:
        // The ID of a hybrid key is the xor of the IDs of each key.
        id ^= keyring->key[i]->data.hybrid.spx.data[0];
        break;
      default:
        continue;
    }
    if (id == key_id) {
      *index = i;
      return kErrorOk;
    }
  }
  return kErrorOwnershipKeyNotFound;
}

rom_error_t owner_keyring_find_mldsa_key(
    const owner_application_keyring_t *keyring, uint32_t key_alg,
    const hmac_sha384_digest_t *commitment, size_t *index) {
  if (keyring == NULL || commitment == NULL || index == NULL) {
    return kErrorOwnershipKeyNotFound;
  }
  switch (launder32(key_alg)) {
    case kOwnershipKeyAlgMldsa87Only:
      HARDENED_CHECK_EQ(key_alg, kOwnershipKeyAlgMldsa87Only);
      break;
    case kOwnershipKeyAlgMldsa87Hybrid:
      HARDENED_CHECK_EQ(key_alg, kOwnershipKeyAlgMldsa87Hybrid);
      break;
    default:
      return kErrorOwnershipInvalidAlgorithm;
  }

  static_assert(sizeof(keyring->key[0]->data.commitment.digest) ==
                    sizeof(commitment->digest),
                "APPK commitment size must match SHA-384 digest size");

  size_t limit = keyring->length < ARRAYSIZE(keyring->key)
                     ? keyring->length
                     : ARRAYSIZE(keyring->key);
  for (size_t i = 0; launder32(i) < limit; ++i) {
    const owner_application_key_t *cand = keyring->key[i];
    if (launder32(cand->key_alg) != key_alg) {
      continue;
    }
    if (launder32(
            hardened_memeq(cand->data.commitment.digest, commitment->digest,
                           kHmacSha384DigestNumWords)) == kHardenedBoolTrue) {
      HARDENED_CHECK_EQ(cand->key_alg, key_alg);
      HARDENED_CHECK_EQ(
          hardened_memeq(cand->data.commitment.digest, commitment->digest,
                         kHmacSha384DigestNumWords),
          kHardenedBoolTrue);
      *index = i;
      return kErrorOk;
    }
  }
  return kErrorOwnershipKeyNotFound;
}

size_t owner_block_key_page(const owner_application_key_t *key) {
  // The key pointer must point to a memory address on one of the two owner
  // pages.
  HARDENED_CHECK_GT((uintptr_t)key, (uintptr_t)&owner_page[0]);
  HARDENED_CHECK_LT((uintptr_t)key,
                    (uintptr_t)&owner_page[ARRAYSIZE(owner_page)]);
  return (uintptr_t)key < (uintptr_t)&owner_page[1] ? 0 : 1;
}

hardened_bool_t owner_rescue_command_allowed(
    const owner_rescue_config_t *rescue, uint32_t command) {
  // If no rescue configuration is supplied in the owner config, then all rescue
  // commands are allowed.
  if (launder32((hardened_bool_t)rescue) == kHardenedBoolFalse) {
    HARDENED_CHECK_EQ((hardened_bool_t)rescue, kHardenedBoolFalse);
    return kHardenedBoolTrue;
  }

  hardened_bool_t allowed = kHardenedBoolFalse;
  size_t length = (rescue->header.length - sizeof(*rescue)) / sizeof(uint32_t);
  for (size_t i = 0; i < length; ++i) {
    if (launder32(command) == rescue->command_allow[i]) {
      HARDENED_CHECK_EQ(command, rescue->command_allow[i]);
      allowed = kHardenedBoolTrue;
    }
  }
  return allowed;
}

void owner_block_measurement(size_t page, hmac_digest_t *measurement) {
  HARDENED_CHECK_LT(page, ARRAYSIZE(owner_page));
  // Digest of the contents of the owner page, not including the signature or
  // the seal.
  size_t len = offsetof(owner_block_t, signature);
  hmac_sha256(&owner_page[page], len, measurement);
}
