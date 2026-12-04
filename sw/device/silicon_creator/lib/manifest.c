// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/manifest.h"

#include "sw/device/lib/base/hardened.h"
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

rom_error_t manifest_ext_get_delegation_chain(
    const manifest_t *manifest, const manifest_ext_delegation_chain_t **chain,
    const manifest_ext_delegation_chain_spx_t **chain_spx) {
  if (manifest == NULL || chain == NULL) {
    return kErrorManifestBadExtension;
  }
  *chain = NULL;
  if (chain_spx != NULL) {
    *chain_spx = NULL;
  }

  // Cache manifest size fields once into locals and enforce upper bounds before
  // any pointer arithmetic (prevents TOCTOU and 32-bit overflow/underflow).
  uint32_t length = manifest->length;
  uint32_t signed_end = manifest->signed_region_end;
  if (launder32(length) > CHIP_ROM_EXT_RESIZABLE_SIZE_MAX ||
      launder32(signed_end) > length) {
    return kErrorManifestBadExtension;
  }
  HARDENED_CHECK_LE(length, CHIP_ROM_EXT_RESIZABLE_SIZE_MAX);
  HARDENED_CHECK_LE(signed_end, length);

  // Fail closed if any delegation extension ID appears outside its reserved
  // table slot (entries[8] for DLGC; entries[9] for DLGS/DLGM).
  size_t i = 0;
  for (; launder32((uint32_t)i) < CHIP_MANIFEST_EXT_TABLE_ENTRY_COUNT; ++i) {
    uint32_t id = manifest->extensions.entries[i].identifier;
    if (i != kManifestExtTableIndexDelegationCert &&
        launder32(id) == kManifestExtIdDelegationCert) {
      return kErrorManifestBadExtension;
    }
    if (i != kManifestExtTableIndexDelegationCertPq &&
        (launder32(id) == kManifestExtIdDelegationCertSpx ||
         launder32(id) == kManifestExtIdDelegationCertMldsa)) {
      return kErrorManifestBadExtension;
    }
  }
  HARDENED_CHECK_EQ(i, CHIP_MANIFEST_EXT_TABLE_ENTRY_COUNT);

  const manifest_ext_table_entry_t *entry8 =
      &manifest->extensions.entries[kManifestExtTableIndexDelegationCert];
  const manifest_ext_table_entry_t *entry9 =
      &manifest->extensions.entries[kManifestExtTableIndexDelegationCertPq];
  uint32_t id8 = entry8->identifier;
  uint32_t offset8 = entry8->offset;
  uint32_t id9 = entry9->identifier;
  uint32_t offset9 = entry9->offset;

  // Direct Boot: both entries[8] and entries[9] must be completely absent.
  if (launder32(id8) == 0 && launder32(offset8) == 0) {
    HARDENED_CHECK_EQ(id8, 0);
    HARDENED_CHECK_EQ(offset8, 0);
    if (launder32(id9) != 0 || launder32(offset9) != 0) {
      return kErrorManifestBadExtension;
    }
    HARDENED_CHECK_EQ(id9, 0);
    HARDENED_CHECK_EQ(offset9, 0);
    return kErrorOk;
  }

  // Validate entries[8] (DLGC) table entry and header bounds strictly inside
  // the signed region. Because `signed_end <= CHIP_ROM_EXT_RESIZABLE_SIZE_MAX`,
  // `offset8 <= signed_end` guarantees `offset8 + size` cannot wrap uint32_t.
  if (launder32(id8) != kManifestExtIdDelegationCert ||
      launder32(offset8) < CHIP_MANIFEST_SIZE ||
      launder32(offset8) > signed_end || launder32(offset8 & 0x3u) != 0 ||
      launder32(offset8 + (uint32_t)sizeof(manifest_ext_delegation_chain_t)) >
          signed_end) {
    return kErrorManifestBadExtension;
  }
  HARDENED_CHECK_EQ(id8, kManifestExtIdDelegationCert);
  HARDENED_CHECK_GE(offset8, CHIP_MANIFEST_SIZE);
  HARDENED_CHECK_EQ(offset8 & 0x3u, 0);
  HARDENED_CHECK_LE(offset8 + (uint32_t)sizeof(manifest_ext_delegation_chain_t),
                    signed_end);

  const manifest_ext_delegation_chain_t *cand_chain =
      (const manifest_ext_delegation_chain_t *)((const char *)manifest +
                                                offset8);
  if (launder32(cand_chain->header.identifier) !=
          kManifestExtIdDelegationCert ||
      launder32(cand_chain->header.name) != kManifestExtNameDelegationCert) {
    return kErrorManifestBadExtension;
  }
  HARDENED_CHECK_EQ(cand_chain->header.identifier,
                    kManifestExtIdDelegationCert);
  HARDENED_CHECK_EQ(cand_chain->header.name, kManifestExtNameDelegationCert);

  // Check cert_count before computing total byte length to prevent overflow.
  uint32_t cert_count = cand_chain->cert_count;
  if (launder32(cert_count) == 0 ||
      launder32(cert_count) > kDelegationMaxDepth) {
    return kErrorDelegationBadDepth;
  }
  HARDENED_CHECK_GE(cert_count, 1);
  HARDENED_CHECK_LE(cert_count, kDelegationMaxDepth);

  uint32_t chain_total_size =
      (uint32_t)(sizeof(manifest_ext_delegation_chain_t) +
                 cert_count * sizeof(manifest_ext_delegation_cert_t));
  if (launder32(offset8 + chain_total_size) > signed_end) {
    return kErrorManifestBadExtension;
  }
  HARDENED_CHECK_LE(offset8 + chain_total_size, signed_end);

  // Check optional entries[9] PQC companion container.
  if (launder32(id9) == 0 && launder32(offset9) == 0) {
    HARDENED_CHECK_EQ(id9, 0);
    HARDENED_CHECK_EQ(offset9, 0);
    *chain = cand_chain;
    return kErrorOk;
  }

  // Fail closed if caller does not accept a PQC companion container (`chain_spx
  // == NULL`) whenever entries[9] is non-empty.
  if (chain_spx == NULL) {
    return kErrorDelegationBadAlgorithm;
  }

  // ML-DSA-87 delegation container is reserved and explicitly rejected until
  // the ML-DSA stage.
  if (launder32(id9) == kManifestExtIdDelegationCertMldsa) {
    HARDENED_CHECK_EQ(id9, kManifestExtIdDelegationCertMldsa);
    return kErrorDelegationBadAlgorithm;
  }

  if (launder32(id9) != kManifestExtIdDelegationCertSpx ||
      launder32(offset9) < signed_end || launder32(offset9) > length ||
      launder32(offset9 & 0x3u) != 0 ||
      launder32(offset9 + (uint32_t)sizeof(
                              manifest_ext_delegation_chain_spx_t)) > length) {
    return kErrorManifestBadExtension;
  }
  HARDENED_CHECK_EQ(id9, kManifestExtIdDelegationCertSpx);
  HARDENED_CHECK_GE(offset9, signed_end);
  HARDENED_CHECK_EQ(offset9 & 0x3u, 0);
  HARDENED_CHECK_LE(
      offset9 + (uint32_t)sizeof(manifest_ext_delegation_chain_spx_t), length);

  const manifest_ext_delegation_chain_spx_t *cand_spx =
      (const manifest_ext_delegation_chain_spx_t *)((const char *)manifest +
                                                    offset9);
  if (launder32(cand_spx->header.identifier) !=
          kManifestExtIdDelegationCertSpx ||
      launder32(cand_spx->header.name) != kManifestExtNameDelegationCertSpx) {
    return kErrorManifestBadExtension;
  }
  HARDENED_CHECK_EQ(cand_spx->header.identifier,
                    kManifestExtIdDelegationCertSpx);
  HARDENED_CHECK_EQ(cand_spx->header.name, kManifestExtNameDelegationCertSpx);

  if (launder32(cand_spx->cert_count) != cert_count) {
    return kErrorDelegationBadDepth;
  }
  HARDENED_CHECK_EQ(cand_spx->cert_count, cert_count);

  uint32_t spx_total_size =
      (uint32_t)(sizeof(manifest_ext_delegation_chain_spx_t) +
                 cert_count * sizeof(manifest_ext_delegation_spx_entry_t));
  if (launder32(offset9 + spx_total_size) > length) {
    return kErrorManifestBadExtension;
  }
  HARDENED_CHECK_LE(offset9 + spx_total_size, length);

  *chain = cand_chain;
  *chain_spx = cand_spx;
  return kErrorOk;
}
