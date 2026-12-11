// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_HW_IP_CHERIOT_MEM_SYS_DV_CMODEL_CMS_MAP_H_
#define OPENTITAN_HW_IP_CHERIOT_MEM_SYS_DV_CMODEL_CMS_MAP_H_

#include <cstdint>

namespace cms {
// Meta SRAM holds the revocation bitmap, followed by the NVM tags and the main
// SRAM tags. Each bit describes eight bytes, so one 32-bit word describes 256
// bytes.
struct Map {
  uint32_t sram_base, sram_top, nvm_base, nvm_top, meta_base;
  // Earl Grey addresses and sizes: hw/top_earlgrey/sw/autogen/top_memory.h.
  // 192 KiB main SRAM (main and secondary, contiguous), 2 MiB NVM, meta SRAM at
  // 0x1100_0000. Gives bitmap 0x0000 (3 KiB), NVM tags 0x0C00 (32 KiB), SRAM
  // tags 0x8C00 (3 KiB).
  static Map earlgrey() {
    return {0x10000000, 0x10030000, 0x30000000, 0x30200000, 0x11000000};
  }
  // The cms bench's default small map: 16 KiB SRAM, 8 KiB NVM.
  static Map cms_small() {
    return {0x10000000, 0x10004000, 0x30000000, 0x30002000, 0x11000000};
  }
  uint32_t sram_bytes() const { return sram_top - sram_base; }
  uint32_t nvm_bytes() const { return nvm_top - nvm_base; }
  uint32_t revbm_bytes() const { return sram_bytes() / 64; }
  uint32_t nvm_tag_off() const { return revbm_bytes(); }
  uint32_t sram_tag_off() const { return nvm_tag_off() + nvm_bytes() / 64; }
  uint32_t meta_top_off() const { return sram_tag_off() + sram_bytes() / 64; }
  bool in_sram(uint32_t a) const { return a >= sram_base && a < sram_top; }
  bool in_nvm(uint32_t a) const { return a >= nvm_base && a < nvm_top; }
  bool tagged(uint32_t a) const { return in_sram(a) || in_nvm(a); }
  uint32_t sram_caps() const { return sram_bytes() / 8; }
  // Granule: the 8-byte capability slot, numbered over the SRAM, then the NVM.
  uint32_t granule(uint32_t a) const {
    return in_sram(a) ? (a - sram_base) / 8 : sram_caps() + (a - nvm_base) / 8;
  }
  uint32_t granule_addr(uint32_t g) const {
    return g < sram_caps() ? sram_base + g * 8
                           : nvm_base + (g - sram_caps()) * 8;
  }
  // The word offset and bit within meta SRAM holding a granule's tag.
  uint32_t tag_word_off(uint32_t g) const {
    return g < sram_caps() ? sram_tag_off() + (g / 32) * 4
                           : nvm_tag_off() + ((g - sram_caps()) / 32) * 4;
  }
  unsigned tag_bit(uint32_t g) const {
    return g < sram_caps() ? g % 32 : (g - sram_caps()) % 32;
  }
};

}  // namespace cms
#endif  // OPENTITAN_HW_IP_CHERIOT_MEM_SYS_DV_CMODEL_CMS_MAP_H_
