// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/manifest.h"

#include "gtest/gtest.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

namespace manifest_unittest {
namespace {

class ManifestTest : public rom_test::RomTest {
 protected:
  ManifestTest() {
    manifest_.manifest_version.major = kManifestVersionMajor2;
    manifest_.length = sizeof(manifest_t) + 0x1000;
    manifest_.signed_region_end = sizeof(manifest_t) + 0x900;
    manifest_.code_start = sizeof(manifest_t);
    manifest_.code_end = sizeof(manifest_t) + 0x800;
    manifest_.entry_point = 0x500;
  }

  manifest_t manifest_{};
};

TEST_F(ManifestTest, DigestRegionGet) {
  manifest_digest_region_t digest_region =
      manifest_digest_region_get(&manifest_);

  // Digest region starts immediately after `usage_constraints` and ends at
  // `signed_region_end`.
  size_t digest_region_offset = offsetof(manifest_t, usage_constraints) +
                                sizeof(manifest_t::usage_constraints);
  EXPECT_EQ(digest_region.start,
            reinterpret_cast<const char *>(&manifest_) + digest_region_offset);
  EXPECT_EQ(digest_region.length,
            manifest_.signed_region_end - digest_region_offset);
}

TEST_F(ManifestTest, BadMajorVersion) {
  manifest_.manifest_version.major = kManifestVersionMajor2 + 1;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadVersionMajor);
}

TEST_F(ManifestTest, SignedRegionOutsideImage) {
  manifest_.length = 0;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadSignedRegion);
}

TEST_F(ManifestTest, CodeRegionGet) {
  epmp_region_t code_region = manifest_code_region_get(&manifest_);

  EXPECT_EQ(code_region.start,
            reinterpret_cast<uintptr_t>(&manifest_) + manifest_.code_start);
  EXPECT_EQ(code_region.end,
            reinterpret_cast<uintptr_t>(&manifest_) + manifest_.code_end);
}

TEST_F(ManifestTest, EntryPointGet) {
  uintptr_t entry_point = manifest_entry_point_get(&manifest_);

  EXPECT_EQ(entry_point,
            reinterpret_cast<uintptr_t>(&manifest_) + manifest_.entry_point);
}

TEST_F(ManifestTest, CodeRegionEmpty) {
  manifest_.code_start = manifest_.code_end;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadCodeRegion);
}

TEST_F(ManifestTest, CodeRegionInsideManifest) {
  manifest_.code_start = sizeof(manifest_) - 1;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadCodeRegion);
}

TEST_F(ManifestTest, CodeRegionOutsideImage) {
  manifest_.code_end = manifest_.length + 1;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadCodeRegion);
}

TEST_F(ManifestTest, CodeRegionUnalignedStart) {
  ++manifest_.code_start;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadCodeRegion);
}

TEST_F(ManifestTest, CodeRegionUnalignedEnd) {
  ++manifest_.code_end;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadCodeRegion);
}

TEST_F(ManifestTest, ExtensionOffsetUnaligned) {
  manifest_.extensions.entries[1].offset = 1;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadExtension);
}

TEST_F(ManifestTest, ExtensionOffsetInsideManifest) {
  manifest_.extensions.entries[1].offset = sizeof(manifest_t) - 4;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadExtension);
}

TEST_F(ManifestTest, ExtensionOffsetPastImageEnd) {
  manifest_.extensions.entries[1].offset = manifest_.length;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadExtension);
}

TEST_F(ManifestTest, ExtensionOffsetTooCloseToImageEnd) {
  manifest_.extensions.entries[1].offset =
      manifest_.length - sizeof(manifest_ext_header_t) + 4;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadExtension);
}

TEST_F(ManifestTest, SignedExtensionPastSignedRegionEnd) {
  manifest_.length = sizeof(manifest_t) + 0x2000;
  manifest_.signed_region_end = sizeof(manifest_t) + 0x1000;

  // Entry 6 (`mldsa87_key`) is signed and must fit within `signed_region_end`
  // when its identifier matches `kManifestExtIdMldsa87Key`.
  manifest_.extensions.entries[6].identifier = kManifestExtIdMldsa87Key;
  manifest_.extensions.entries[6].offset = manifest_.signed_region_end;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadExtension);

  manifest_.extensions.entries[6].offset =
      manifest_.signed_region_end - sizeof(manifest_ext_mldsa87_key_t) + 4;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadExtension);

  manifest_.extensions.entries[6].offset =
      manifest_.signed_region_end - sizeof(manifest_ext_mldsa87_key_t);
  EXPECT_EQ(manifest_check(&manifest_), kErrorOk);

  // Underflow guard: `signed_region_end < sizeof(manifest_ext_mldsa87_key_t)`.
  manifest_.code_start = sizeof(manifest_t);
  manifest_.code_end = sizeof(manifest_t) + 0x100;
  manifest_.entry_point = sizeof(manifest_t);
  manifest_.signed_region_end = sizeof(manifest_t) + 0x100;
  manifest_.extensions.entries[6].offset = sizeof(manifest_t);
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadExtension);
}

TEST_F(ManifestTest, NonMatchingIdentifierInSignedSlotAllowedPastSignedRegion) {
  manifest_.length = sizeof(manifest_t) + 0x2000;
  manifest_.signed_region_end = sizeof(manifest_t) + 0x1000;

  // Custom/raw identifier in slot 6 is not rejected as `mldsa87_key`.
  manifest_.extensions.entries[6].identifier = 0x12345678;
  manifest_.extensions.entries[6].offset = manifest_.signed_region_end;
  EXPECT_EQ(manifest_check(&manifest_), kErrorOk);
}

TEST_F(ManifestTest, UnsignedExtensionAllowedPastSignedRegionEnd) {
  // Entry 7 (`mldsa87_signature`) is unsigned and may sit after
  // `signed_region_end` as long as its header is within `length`.
  manifest_.extensions.entries[7].identifier = kManifestExtIdMldsa87Signature;
  manifest_.extensions.entries[7].offset = manifest_.signed_region_end;
  EXPECT_EQ(manifest_check(&manifest_), kErrorOk);
}

TEST_F(ManifestTest, EntryPointBeforeCodeStart) {
  manifest_.entry_point = manifest_.code_start - 1;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadEntryPoint);
}

TEST_F(ManifestTest, EntryPointAfterCodeEnd) {
  manifest_.entry_point = manifest_.code_end;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadEntryPoint);
}

TEST_F(ManifestTest, EntryPointOutsideImage) {
  manifest_.entry_point = manifest_.length;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadEntryPoint);
}

TEST_F(ManifestTest, EntryPointUnaligned) {
  ++manifest_.entry_point;
  EXPECT_EQ(manifest_check(&manifest_), kErrorManifestBadEntryPoint);
}

TEST_F(ManifestTest, ExtSpxKeyGet) {
  char flash[CHIP_ROM_EXT_RESIZABLE_SIZE_MAX];
  memset(flash, 0, sizeof(flash));
  size_t ext_offset = CHIP_ROM_EXT_SIZE_MAX;

  manifest_t *manifest = reinterpret_cast<manifest_t *>(&flash[0]);
  memcpy(manifest, &manifest_, sizeof(manifest_));
  manifest->length = ext_offset + sizeof(manifest_ext_spx_key_t);
  manifest->signed_region_end = manifest->length;

  manifest_ext_table_entry_t *entry = &manifest->extensions.entries[0];
  entry->identifier = kManifestExtIdSpxKey;
  entry->offset = ext_offset;

  manifest_ext_header_t *header =
      reinterpret_cast<manifest_ext_header_t *>(&flash[ext_offset]);
  header->identifier = kManifestExtIdSpxKey;
  header->name = kManifestExtNameSpxKey;

  const manifest_ext_spx_key_t *result = nullptr;
  EXPECT_EQ(manifest_ext_get_spx_key(manifest, &result), kErrorOk);
  EXPECT_EQ(&result->header, header);
}

TEST_F(ManifestTest, ExtSpxKeyGetBeyondSignedRegionEnd) {
  char flash[CHIP_ROM_EXT_RESIZABLE_SIZE_MAX];
  memset(flash, 0, sizeof(flash));
  size_t ext_offset = CHIP_ROM_EXT_SIZE_MAX;

  manifest_t *manifest = reinterpret_cast<manifest_t *>(&flash[0]);
  memcpy(manifest, &manifest_, sizeof(manifest_));
  manifest->length = ext_offset + sizeof(manifest_ext_spx_key_t);
  manifest->signed_region_end = ext_offset + sizeof(manifest_ext_spx_key_t) - 4;

  manifest_ext_table_entry_t *entry = &manifest->extensions.entries[0];
  entry->identifier = kManifestExtIdSpxKey;
  entry->offset = ext_offset;

  manifest_ext_header_t *header =
      reinterpret_cast<manifest_ext_header_t *>(&flash[ext_offset]);
  header->identifier = kManifestExtIdSpxKey;
  header->name = kManifestExtNameSpxKey;

  const manifest_ext_spx_key_t *result = nullptr;
  EXPECT_EQ(manifest_ext_get_spx_key(manifest, &result),
            kErrorManifestBadExtension);
  EXPECT_EQ(result, nullptr);

  // Also reject when `signed_region_end > length`.
  manifest->signed_region_end = manifest->length + 4;
  EXPECT_EQ(manifest_ext_get_spx_key(manifest, &result),
            kErrorManifestBadExtension);
  EXPECT_EQ(result, nullptr);
}

TEST_F(ManifestTest, ExtIsfbGetProductExprBounds) {
  char flash[CHIP_ROM_EXT_RESIZABLE_SIZE_MAX];
  memset(flash, 0, sizeof(flash));
  size_t ext_offset = sizeof(manifest_t) + 0x100;

  manifest_t *manifest = reinterpret_cast<manifest_t *>(&flash[0]);
  memcpy(manifest, &manifest_, sizeof(manifest_));
  manifest->length = ext_offset + sizeof(manifest_ext_isfb_t) +
                     2 * sizeof(manifest_ext_product_expr_t) + 0x100;
  manifest->signed_region_end = ext_offset + sizeof(manifest_ext_isfb_t) +
                                2 * sizeof(manifest_ext_product_expr_t);

  manifest_ext_table_entry_t *entry = &manifest->extensions.entries[3];
  entry->identifier = kManifestExtIdIsfb;
  entry->offset = ext_offset;

  auto *isfb = reinterpret_cast<manifest_ext_isfb_t *>(&flash[ext_offset]);
  isfb->header.identifier = kManifestExtIdIsfb;
  isfb->header.name = kManifestExtIdIsfb;
  isfb->product_expr_count = 2;

  const manifest_ext_isfb_t *result = nullptr;
  EXPECT_EQ(manifest_ext_get_isfb(manifest, &result), kErrorOk);
  EXPECT_EQ(result, isfb);

  // One expression past `signed_region_end` must be rejected.
  isfb->product_expr_count = 3;
  result = nullptr;
  EXPECT_EQ(manifest_ext_get_isfb(manifest, &result),
            kErrorManifestBadExtension);
  EXPECT_EQ(result, nullptr);
}

TEST_F(ManifestTest, ExtSpxKeyGetBeyondImageLength) {
  char flash[CHIP_ROM_EXT_RESIZABLE_SIZE_MAX];
  memset(flash, 0, sizeof(flash));
  size_t ext_offset = CHIP_ROM_EXT_SIZE_MAX;

  manifest_t *manifest = reinterpret_cast<manifest_t *>(&flash[0]);
  memcpy(manifest, &manifest_, sizeof(manifest_));
  // Image length is smaller than the extension offset.
  manifest->length = ext_offset - 4;
  manifest->signed_region_end = manifest->length;

  manifest_ext_table_entry_t *entry = &manifest->extensions.entries[0];
  entry->identifier = kManifestExtIdSpxKey;
  entry->offset = ext_offset;

  manifest_ext_header_t *header =
      reinterpret_cast<manifest_ext_header_t *>(&flash[ext_offset]);
  header->identifier = kManifestExtIdSpxKey;
  header->name = kManifestExtNameSpxKey;

  const manifest_ext_spx_key_t *result = nullptr;
  EXPECT_EQ(manifest_ext_get_spx_key(manifest, &result),
            kErrorManifestBadExtension);
  EXPECT_EQ(result, nullptr);
}

TEST_F(ManifestTest, ExtSpxKeyGetBeyondSlotEnd) {
  char flash[CHIP_ROM_EXT_RESIZABLE_SIZE_MAX];
  memset(flash, 0, sizeof(flash));
  // Set offset beyond BL0 slot size.
  size_t ext_offset = CHIP_BL0_SIZE_MAX + 4;

  manifest_t *manifest = reinterpret_cast<manifest_t *>(&flash[0]);
  memcpy(manifest, &manifest_, sizeof(manifest_));
  manifest->length = CHIP_BL0_SIZE_MAX;
  manifest->signed_region_end = manifest->length;

  manifest_ext_table_entry_t *entry = &manifest->extensions.entries[0];
  entry->identifier = kManifestExtIdSpxKey;
  entry->offset = ext_offset;

  const manifest_ext_spx_key_t *result = nullptr;
  EXPECT_EQ(manifest_ext_get_spx_key(manifest, &result),
            kErrorManifestBadExtension);
  EXPECT_EQ(result, nullptr);
}

TEST_F(ManifestTest, ExtMldsaSigGetUnsignedAfterSignedRegionEnd) {
  alignas(uint32_t) char flash[CHIP_MANIFEST_SIZE + 0x2000];
  memset(flash, 0, sizeof(flash));
  size_t ext_offset = sizeof(manifest_t) + 0x100;

  manifest_t *manifest = reinterpret_cast<manifest_t *>(&flash[0]);
  memcpy(manifest, &manifest_, sizeof(manifest_));
  manifest->signed_region_end = ext_offset;
  manifest->length = ext_offset + sizeof(manifest_ext_mldsa87_signature_t);

  manifest_ext_table_entry_t *entry = &manifest->extensions.entries[7];
  entry->identifier = kManifestExtIdMldsa87Signature;
  entry->offset = ext_offset;

  manifest_ext_header_t *header =
      reinterpret_cast<manifest_ext_header_t *>(&flash[ext_offset]);
  header->identifier = kManifestExtIdMldsa87Signature;
  header->name = kManifestExtNameMldsa87Signature;

  const manifest_ext_mldsa87_signature_t *result = nullptr;
  EXPECT_EQ(manifest_ext_get_mldsa87_signature(manifest, &result), kErrorOk);
  EXPECT_EQ(reinterpret_cast<const void *>(result),
            reinterpret_cast<const void *>(header));

  // Truncating image length inside the unsigned extension must be rejected.
  manifest->length -= 4;
  result = nullptr;
  EXPECT_EQ(manifest_ext_get_mldsa87_signature(manifest, &result),
            kErrorManifestBadExtension);
  EXPECT_EQ(result, nullptr);
}

}  // namespace
}  // namespace manifest_unittest
