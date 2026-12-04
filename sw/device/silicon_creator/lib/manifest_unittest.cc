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

TEST_F(ManifestTest, ExtSpxKeyGetBeyondImageLength) {
  char flash[CHIP_ROM_EXT_RESIZABLE_SIZE_MAX];
  memset(flash, 0, sizeof(flash));
  size_t ext_offset = CHIP_ROM_EXT_SIZE_MAX;

  manifest_t *manifest = reinterpret_cast<manifest_t *>(&flash[0]);
  memcpy(manifest, &manifest_, sizeof(manifest_));
  // Image length is smaller than the extension offset.
  manifest->length = ext_offset - 4;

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

  manifest_ext_table_entry_t *entry = &manifest->extensions.entries[0];
  entry->identifier = kManifestExtIdSpxKey;
  entry->offset = ext_offset;

  const manifest_ext_spx_key_t *result = nullptr;
  EXPECT_EQ(manifest_ext_get_spx_key(manifest, &result),
            kErrorManifestBadExtension);
  EXPECT_EQ(result, nullptr);
}

// C1-M1: Delegation struct layouts, offsets, and sparse ID Hamming distances.
TEST_F(ManifestTest, DelegationStructLayoutAndSparseIds) {
  EXPECT_EQ(sizeof(delegation_constraints_t), 108u);
  EXPECT_EQ(sizeof(manifest_ext_delegation_cert_t), 252u);
  EXPECT_EQ(kManifestExtDelegationCertSignedAreaSize, 188u);
  EXPECT_EQ(sizeof(manifest_ext_delegation_chain_t), 12u);
  EXPECT_EQ(sizeof(manifest_ext_delegation_spx_entry_t), 7888u);
  EXPECT_EQ(sizeof(manifest_ext_delegation_chain_spx_t), 12u);

  EXPECT_EQ(offsetof(manifest_ext_delegation_cert_t, cert_type), 0u);
  EXPECT_EQ(offsetof(manifest_ext_delegation_cert_t, version), 4u);
  EXPECT_EQ(offsetof(manifest_ext_delegation_cert_t, issuer_key_id), 8u);
  EXPECT_EQ(offsetof(manifest_ext_delegation_cert_t, delegate_key_alg), 12u);
  EXPECT_EQ(offsetof(manifest_ext_delegation_cert_t, delegate_public_key), 16u);
  EXPECT_EQ(offsetof(manifest_ext_delegation_cert_t, constraints), 80u);
  EXPECT_EQ(offsetof(manifest_ext_delegation_cert_t, issuer_signature), 188u);

  auto hd = [](uint32_t a, uint32_t b) { return __builtin_popcount(a ^ b); };
  EXPECT_GE(hd(kManifestExtIdDelegationCert, kManifestExtIdDelegationCertSpx),
            16);
  EXPECT_GE(hd(kManifestExtIdDelegationCert, kManifestExtIdDelegationCertMldsa),
            16);
  EXPECT_GE(
      hd(kManifestExtIdDelegationCertSpx, kManifestExtIdDelegationCertMldsa),
      16);
  EXPECT_EQ(hd(kCertTypeIntermediate, kCertTypeLeaf), 19);
}

// C1-M2: manifest_check enforces selector_bits[11..31] == 0.
TEST_F(ManifestTest, ManifestCheckSelectorBitsUpperZero) {
  manifest_.usage_constraints.selector_bits = 0x000007FFu;
  EXPECT_EQ(manifest_check(&manifest_), kErrorOk);

  manifest_.usage_constraints.selector_bits = 0x00000800u;
  EXPECT_EQ(manifest_check(&manifest_), kErrorDelegationBadConstraint);

  manifest_.usage_constraints.selector_bits = 0x00010000u;
  EXPECT_EQ(manifest_check(&manifest_), kErrorDelegationBadConstraint);

  manifest_.usage_constraints.selector_bits = 0x80000000u;
  EXPECT_EQ(manifest_check(&manifest_), kErrorDelegationBadConstraint);
}

// Helper fixture for testing packed DLGC/DLGS containers in synthetic image
// buffers.
class ManifestDelegationTest : public ManifestTest {
 protected:
  static constexpr size_t kBufSize = 32 * 1024;

  ManifestDelegationTest() {
    memset(buf_, 0, sizeof(buf_));
    manifest_ptr_ = reinterpret_cast<manifest_t *>(buf_);
    memcpy(manifest_ptr_, &manifest_, sizeof(manifest_));
  }

  manifest_ext_delegation_chain_t *PlaceDlgc(uint32_t offset,
                                             uint32_t cert_count) {
    manifest_ptr_->extensions.entries[8].identifier =
        kManifestExtIdDelegationCert;
    manifest_ptr_->extensions.entries[8].offset = offset;
    auto *dlgc =
        reinterpret_cast<manifest_ext_delegation_chain_t *>(buf_ + offset);
    dlgc->header.identifier = kManifestExtIdDelegationCert;
    dlgc->header.name = kManifestExtNameDelegationCert;
    dlgc->cert_count = cert_count;
    return dlgc;
  }

  manifest_ext_delegation_chain_spx_t *PlaceDlgs(uint32_t offset,
                                                 uint32_t cert_count) {
    manifest_ptr_->extensions.entries[9].identifier =
        kManifestExtIdDelegationCertSpx;
    manifest_ptr_->extensions.entries[9].offset = offset;
    auto *dlgs =
        reinterpret_cast<manifest_ext_delegation_chain_spx_t *>(buf_ + offset);
    dlgs->header.identifier = kManifestExtIdDelegationCertSpx;
    dlgs->header.name = kManifestExtNameDelegationCertSpx;
    dlgs->cert_count = cert_count;
    return dlgs;
  }

  alignas(uint32_t) char buf_[kBufSize];
  manifest_t *manifest_ptr_;
};

// C1-M3: Direct Boot when entries[8] and entries[9] are absent.
TEST_F(ManifestDelegationTest, DelegationChainDirectBootAbsent) {
  const manifest_ext_delegation_chain_t *chain =
      reinterpret_cast<const manifest_ext_delegation_chain_t *>(0x1);
  const manifest_ext_delegation_chain_spx_t *chain_spx =
      reinterpret_cast<const manifest_ext_delegation_chain_spx_t *>(0x1);
  EXPECT_EQ(
      manifest_ext_get_delegation_chain(manifest_ptr_, &chain, &chain_spx),
      kErrorOk);
  EXPECT_EQ(chain, nullptr);
  EXPECT_EQ(chain_spx, nullptr);
}

// C1-M4: Valid depth 1 (264 B) and depth 2 (516 B) ECDSA-only DLGC containers.
TEST_F(ManifestDelegationTest, DelegationChainValidDepth1AndDepth2Ecdsa) {
  // Depth 1: exact boundary offset + 264 == signed_region_end.
  uint32_t offset = sizeof(manifest_t) + 0x800;
  manifest_ptr_->signed_region_end = offset + 12 + 252;
  manifest_ptr_->length = manifest_ptr_->signed_region_end;
  auto *dlgc = PlaceDlgc(offset, 1);

  const manifest_ext_delegation_chain_t *chain = nullptr;
  const manifest_ext_delegation_chain_spx_t *chain_spx = nullptr;
  EXPECT_EQ(
      manifest_ext_get_delegation_chain(manifest_ptr_, &chain, &chain_spx),
      kErrorOk);
  EXPECT_EQ(chain, dlgc);
  EXPECT_EQ(chain->cert_count, 1u);
  EXPECT_EQ(chain_spx, nullptr);

  // Depth 2: exact boundary offset + 516 == signed_region_end.
  manifest_ptr_->signed_region_end = offset + 12 + 2 * 252;
  manifest_ptr_->length = manifest_ptr_->signed_region_end;
  dlgc = PlaceDlgc(offset, 2);

  chain = nullptr;
  EXPECT_EQ(
      manifest_ext_get_delegation_chain(manifest_ptr_, &chain, &chain_spx),
      kErrorOk);
  EXPECT_EQ(chain, dlgc);
  EXPECT_EQ(chain->cert_count, 2u);
  EXPECT_EQ(chain_spx, nullptr);
}

// C1-M5: Valid depth 1 (7900 B) and depth 2 (15788 B) Hybrid SPX DLGC + DLGS.
TEST_F(ManifestDelegationTest, DelegationChainValidDepth1AndDepth2HybridSpx) {
  uint32_t dlgc_off = sizeof(manifest_t) + 0x800;
  // Depth 1.
  manifest_ptr_->signed_region_end = dlgc_off + 264;
  uint32_t dlgs_off = manifest_ptr_->signed_region_end;
  manifest_ptr_->length = dlgs_off + 7900;
  auto *dlgc = PlaceDlgc(dlgc_off, 1);
  auto *dlgs = PlaceDlgs(dlgs_off, 1);

  const manifest_ext_delegation_chain_t *chain = nullptr;
  const manifest_ext_delegation_chain_spx_t *chain_spx = nullptr;
  EXPECT_EQ(
      manifest_ext_get_delegation_chain(manifest_ptr_, &chain, &chain_spx),
      kErrorOk);
  EXPECT_EQ(chain, dlgc);
  EXPECT_EQ(chain_spx, dlgs);
  EXPECT_EQ(chain_spx->cert_count, 1u);

  // Depth 2.
  manifest_ptr_->signed_region_end = dlgc_off + 516;
  dlgs_off = manifest_ptr_->signed_region_end;
  manifest_ptr_->length = dlgs_off + 15788;
  dlgc = PlaceDlgc(dlgc_off, 2);
  dlgs = PlaceDlgs(dlgs_off, 2);

  chain = nullptr;
  chain_spx = nullptr;
  EXPECT_EQ(
      manifest_ext_get_delegation_chain(manifest_ptr_, &chain, &chain_spx),
      kErrorOk);
  EXPECT_EQ(chain, dlgc);
  EXPECT_EQ(chain_spx, dlgs);
  EXPECT_EQ(chain_spx->cert_count, 2u);
}

// C1-M6: cert_count == 0, 3, or UINT32_MAX rejected with BadDepth (no overflow
// and no fallback to Direct Boot).
TEST_F(ManifestDelegationTest, DelegationChainBadDepthZeroAndOverflow) {
  uint32_t dlgc_off = sizeof(manifest_t) + 0x800;
  manifest_ptr_->signed_region_end = dlgc_off + 1024;
  manifest_ptr_->length = manifest_ptr_->signed_region_end;

  for (uint32_t bad_count : {0u, 3u, UINT32_MAX}) {
    PlaceDlgc(dlgc_off, bad_count);
    const manifest_ext_delegation_chain_t *chain = nullptr;
    EXPECT_EQ(manifest_ext_get_delegation_chain(manifest_ptr_, &chain, nullptr),
              kErrorDelegationBadDepth);
    EXPECT_EQ(chain, nullptr);
  }
}

// C1-M7: DLGC straddling or past signed_region_end rejected.
TEST_F(ManifestDelegationTest, DelegationChainDlgcOutsideSignedRegion) {
  uint32_t dlgc_off = sizeof(manifest_t) + 0x800;
  manifest_ptr_->length = dlgc_off + 2048;

  // Depth 1 straddling signed_region_end by 4 bytes.
  manifest_ptr_->signed_region_end = dlgc_off + 260;
  PlaceDlgc(dlgc_off, 1);
  const manifest_ext_delegation_chain_t *chain = nullptr;
  EXPECT_EQ(manifest_ext_get_delegation_chain(manifest_ptr_, &chain, nullptr),
            kErrorManifestBadExtension);

  // Depth 2 straddling signed_region_end (fits depth 1, not depth 2).
  manifest_ptr_->signed_region_end = dlgc_off + 512;
  PlaceDlgc(dlgc_off, 2);
  EXPECT_EQ(manifest_ext_get_delegation_chain(manifest_ptr_, &chain, nullptr),
            kErrorManifestBadExtension);

  // Entire DLGC past signed_region_end.
  manifest_ptr_->signed_region_end = dlgc_off;
  PlaceDlgc(dlgc_off, 1);
  EXPECT_EQ(manifest_ext_get_delegation_chain(manifest_ptr_, &chain, nullptr),
            kErrorManifestBadExtension);
}

// C1-M8: Malformed headers, alignment, offsets, and half-populated entries.
TEST_F(ManifestDelegationTest, DelegationChainMalformedHeadersAndOffsets) {
  uint32_t dlgc_off = sizeof(manifest_t) + 0x800;
  manifest_ptr_->signed_region_end = dlgc_off + 1024;
  manifest_ptr_->length = manifest_ptr_->signed_region_end;
  const manifest_ext_delegation_chain_t *chain = nullptr;

  // Unaligned offset.
  PlaceDlgc(dlgc_off, 1);
  manifest_ptr_->extensions.entries[8].offset = dlgc_off + 2;
  EXPECT_EQ(manifest_ext_get_delegation_chain(manifest_ptr_, &chain, nullptr),
            kErrorManifestBadExtension);

  // Offset inside manifest header (< CHIP_MANIFEST_SIZE).
  manifest_ptr_->extensions.entries[8].offset = sizeof(manifest_t) - 4;
  EXPECT_EQ(manifest_ext_get_delegation_chain(manifest_ptr_, &chain, nullptr),
            kErrorManifestBadExtension);

  // Half-populated entry: id != 0, offset == 0.
  manifest_ptr_->extensions.entries[8].identifier =
      kManifestExtIdDelegationCert;
  manifest_ptr_->extensions.entries[8].offset = 0;
  EXPECT_EQ(manifest_ext_get_delegation_chain(manifest_ptr_, &chain, nullptr),
            kErrorManifestBadExtension);

  // Half-populated entry: id == 0, offset != 0.
  manifest_ptr_->extensions.entries[8].identifier = 0;
  manifest_ptr_->extensions.entries[8].offset = dlgc_off;
  EXPECT_EQ(manifest_ext_get_delegation_chain(manifest_ptr_, &chain, nullptr),
            kErrorManifestBadExtension);

  // Wrong table identifier at slot 8.
  manifest_ptr_->extensions.entries[8].identifier = 0x12345678u;
  manifest_ptr_->extensions.entries[8].offset = dlgc_off;
  EXPECT_EQ(manifest_ext_get_delegation_chain(manifest_ptr_, &chain, nullptr),
            kErrorManifestBadExtension);

  // Header identifier mismatch.
  auto *dlgc = PlaceDlgc(dlgc_off, 1);
  dlgc->header.identifier = 0xdeadbeefu;
  EXPECT_EQ(manifest_ext_get_delegation_chain(manifest_ptr_, &chain, nullptr),
            kErrorManifestBadExtension);

  // Header name mismatch.
  dlgc = PlaceDlgc(dlgc_off, 1);
  dlgc->header.name = 0x44414258u;
  EXPECT_EQ(manifest_ext_get_delegation_chain(manifest_ptr_, &chain, nullptr),
            kErrorManifestBadExtension);
}

// C1-M9: Orphaned, mismatched, overlapping, OOB DLGS and reserved DLGM.
TEST_F(ManifestDelegationTest, DelegationChainOrphanedOrMismatchedEntries9) {
  uint32_t dlgc_off = sizeof(manifest_t) + 0x800;
  uint32_t dlgs_off = dlgc_off + 516;
  manifest_ptr_->signed_region_end = dlgs_off;
  manifest_ptr_->length = dlgs_off + 15788;
  const manifest_ext_delegation_chain_t *chain = nullptr;
  const manifest_ext_delegation_chain_spx_t *chain_spx = nullptr;

  // Orphaned DLGS in entries[9] with empty entries[8].
  PlaceDlgs(dlgs_off, 1);
  EXPECT_EQ(
      manifest_ext_get_delegation_chain(manifest_ptr_, &chain, &chain_spx),
      kErrorManifestBadExtension);

  // Mismatched DLGS cert_count != DLGC cert_count.
  PlaceDlgc(dlgc_off, 2);
  PlaceDlgs(dlgs_off, 1);
  EXPECT_EQ(
      manifest_ext_get_delegation_chain(manifest_ptr_, &chain, &chain_spx),
      kErrorDelegationBadDepth);

  // DLGS overlapping signed_region_end (offset < signed_region_end).
  PlaceDlgc(dlgc_off, 1);
  PlaceDlgs(dlgs_off - 4, 1);
  EXPECT_EQ(
      manifest_ext_get_delegation_chain(manifest_ptr_, &chain, &chain_spx),
      kErrorManifestBadExtension);

  // DLGS extending past manifest->length.
  manifest_ptr_->length = dlgs_off + 7896;
  PlaceDlgc(dlgc_off, 1);
  PlaceDlgs(dlgs_off, 1);
  EXPECT_EQ(
      manifest_ext_get_delegation_chain(manifest_ptr_, &chain, &chain_spx),
      kErrorManifestBadExtension);

  // DLGS bad header name.
  manifest_ptr_->length = dlgs_off + 7900;
  auto *dlgs = PlaceDlgs(dlgs_off, 1);
  dlgs->header.name = kManifestExtNameDelegationCert;
  EXPECT_EQ(
      manifest_ext_get_delegation_chain(manifest_ptr_, &chain, &chain_spx),
      kErrorManifestBadExtension);

  // Reserved DLGM in entries[9] rejected with kErrorDelegationBadAlgorithm.
  PlaceDlgc(dlgc_off, 1);
  manifest_ptr_->extensions.entries[9].identifier =
      kManifestExtIdDelegationCertMldsa;
  manifest_ptr_->extensions.entries[9].offset = dlgs_off;
  EXPECT_EQ(
      manifest_ext_get_delegation_chain(manifest_ptr_, &chain, &chain_spx),
      kErrorDelegationBadAlgorithm);
}

// C1-M10: Delegation IDs placed in any wrong extension table slot rejected.
TEST_F(ManifestDelegationTest, DelegationIdsInWrongTableSlotRejected) {
  const manifest_ext_delegation_chain_t *chain = nullptr;

  // DLGC in any slot other than 8 (0, 5, 6, 9, 14).
  for (size_t bad_slot : {0u, 5u, 6u, 9u, 14u}) {
    memset(manifest_ptr_->extensions.entries, 0,
           sizeof(manifest_ptr_->extensions.entries));
    manifest_ptr_->extensions.entries[bad_slot].identifier =
        kManifestExtIdDelegationCert;
    manifest_ptr_->extensions.entries[bad_slot].offset =
        sizeof(manifest_t) + 0x800;
    EXPECT_EQ(manifest_ext_get_delegation_chain(manifest_ptr_, &chain, nullptr),
              kErrorManifestBadExtension)
        << "Failed for DLGC at slot " << bad_slot;
  }

  // DLGS and DLGM in any slot other than 9 (0, 5, 6, 8, 14).
  for (uint32_t pq_id :
       {kManifestExtIdDelegationCertSpx, kManifestExtIdDelegationCertMldsa}) {
    for (size_t bad_slot : {0u, 5u, 6u, 8u, 14u}) {
      memset(manifest_ptr_->extensions.entries, 0,
             sizeof(manifest_ptr_->extensions.entries));
      manifest_ptr_->extensions.entries[bad_slot].identifier = pq_id;
      manifest_ptr_->extensions.entries[bad_slot].offset =
          sizeof(manifest_t) + 0x800;
      EXPECT_EQ(
          manifest_ext_get_delegation_chain(manifest_ptr_, &chain, nullptr),
          kErrorManifestBadExtension)
          << "Failed for PQ id " << std::hex << pq_id << " at slot "
          << bad_slot;
    }
  }
}

// C1-H1: Passing chain_spx == nullptr fails closed with
// kErrorDelegationBadAlgorithm whenever entries[9] is non-empty (e.g. valid
// DLGS).
TEST_F(ManifestDelegationTest, DelegationChainNullChainSpxRejectsDlgs) {
  uint32_t dlgc_off = sizeof(manifest_t) + 0x800;
  uint32_t dlgs_off = dlgc_off + 264;
  manifest_ptr_->signed_region_end = dlgs_off;
  manifest_ptr_->length = dlgs_off + 7900;
  PlaceDlgc(dlgc_off, 1);
  PlaceDlgs(dlgs_off, 1);

  const manifest_ext_delegation_chain_t *chain = nullptr;
  EXPECT_EQ(manifest_ext_get_delegation_chain(manifest_ptr_, &chain, nullptr),
            kErrorDelegationBadAlgorithm);
  EXPECT_EQ(chain, nullptr);
}

// C1-H2: manifest->length > CHIP_ROM_EXT_RESIZABLE_SIZE_MAX fails closed.
TEST_F(ManifestDelegationTest,
       DelegationChainLengthExceedsResizableMaxRejected) {
  const manifest_ext_delegation_chain_t *chain = nullptr;
  const manifest_ext_delegation_chain_spx_t *chain_spx = nullptr;

  // Direct boot manifest with oversized length rejected.
  manifest_ptr_->length = CHIP_ROM_EXT_RESIZABLE_SIZE_MAX + 4;
  EXPECT_EQ(
      manifest_ext_get_delegation_chain(manifest_ptr_, &chain, &chain_spx),
      kErrorManifestBadExtension);
  EXPECT_EQ(chain, nullptr);

  // Delegated manifest with oversized length rejected.
  uint32_t dlgc_off = sizeof(manifest_t) + 0x800;
  manifest_ptr_->signed_region_end = dlgc_off + 264;
  PlaceDlgc(dlgc_off, 1);
  EXPECT_EQ(
      manifest_ext_get_delegation_chain(manifest_ptr_, &chain, &chain_spx),
      kErrorManifestBadExtension);
  EXPECT_EQ(chain, nullptr);
}

}  // namespace
}  // namespace manifest_unittest
