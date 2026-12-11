// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "cms_map.h"

#include <cstdio>

namespace {
bool check_tag(const cms::Map &map, uint32_t address, uint32_t offset,
               unsigned bit) {
  const uint32_t slot = map.granule(address);
  if (map.tagged(address) && map.granule_addr(slot) == (address & ~7u) &&
      map.tag_word_off(slot) == offset && map.tag_bit(slot) == bit) {
    return true;
  }
  std::fprintf(stderr, "Unexpected tag location for address 0x%08x\n", address);
  return false;
}
}  // namespace

int main() {
  const auto eg = cms::Map::earlgrey();
  const auto small = cms::Map::cms_small();
  // The bitmap comes first, followed by NVM tags and then SRAM tags.
  // Check the last byte of a tag word and the first byte of the following word.
  return !(check_tag(eg, 0x30000000, 0x0c00, 0) &&
           check_tag(eg, 0x301fffff, 0x8bfc, 31) &&
           check_tag(eg, 0x100000ff, 0x8c00, 31) &&
           check_tag(eg, 0x10000100, 0x8c04, 0) &&
           check_tag(small, 0x30000000, 0x100, 0) &&
           check_tag(small, 0x10000000, 0x180, 0) && !eg.tagged(0x10030000) &&
           !eg.tagged(0x30200000) && !small.tagged(0x10004000) &&
           !small.tagged(0x30002000));
}
