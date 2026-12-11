// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/cert/dice_storage_rram.h"

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/hardened_memory.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/memory.h"
#include "sw/device/silicon_creator/lib/cert/cert.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"

static_assert(sizeof(dice_stage_meta_t) % sizeof(uint32_t) == 0,
              "dice_stage_meta_t must be word-aligned");
static_assert(offsetof(dice_stage_meta_t, meta_sha384) == 96,
              "Unexpected dice_stage_meta_t digest offset");

/**
 * Resolves the metadata and raw-DER certificate info pages for `stage`.
 */
OT_WARN_UNUSED_RESULT
static rom_error_t resolve_stage_pages(dice_storage_stage_t stage,
                                       nvm_info_page_t *meta_page,
                                       nvm_info_page_t *cert_page) {
  switch (stage) {
    case kDiceStorageStageCdi0:
      *meta_page = kNvmInfoPageDiceMetaCdi0;
      *cert_page = kNvmInfoPageDiceMldsaCdi0;
      return kErrorOk;
    case kDiceStorageStageCdi1:
      *meta_page = kNvmInfoPageDiceMetaCdi1;
      *cert_page = kNvmInfoPageDiceMldsaCdi1;
      return kErrorOk;
    default:
      return kErrorDiceInternal;
  }
}

/**
 * Rounds `byte_len` up to the next `kDiceStorageRramGranuleBytes` (16 B)
 * multiple.
 */
static size_t round_up_granule(size_t byte_len) {
  return (byte_len + kDiceStorageRramGranuleBytes - 1) &
         ~(size_t)(kDiceStorageRramGranuleBytes - 1);
}

/**
 * Fills `dst` with the bitwise inverse of `peer` using volatile writes so
 * dead-store elimination cannot remove poisoning prior to `void hmac_sha384()`.
 */
static void poison_inverted_words(uint32_t *dst, const uint32_t *peer,
                                  size_t num_words) {
  volatile uint32_t *vdst = dst;
  size_t i = 0;
  for (; launderw(i) < num_words; ++i) {
    vdst[i] = launder32(~peer[i]);
  }
  HARDENED_CHECK_EQ(i, num_words);
}

rom_error_t dice_storage_rram_check(dice_storage_stage_t stage,
                                    uint8_t *cert_scratch,
                                    size_t cert_scratch_cap,
                                    cert_key_id_t *cached_key_id,
                                    hardened_bool_t *valid) {
  if (valid == NULL) {
    return kErrorDiceInternal;
  }
  *valid = kHardenedBoolFalse;
  if (cached_key_id != NULL) {
    memset(cached_key_id, 0, sizeof(*cached_key_id));
  }
  if (cert_scratch == NULL || cached_key_id == NULL ||
      cert_scratch_cap < kDiceStorageMaxCertBytes ||
      ((uintptr_t)cert_scratch % sizeof(uint32_t)) != 0) {
    return kErrorDiceInternal;
  }

  nvm_info_page_t meta_page;
  nvm_info_page_t cert_page;
  HARDENED_RETURN_IF_ERROR(resolve_stage_pages(stage, &meta_page, &cert_page));

  // Read isolated stage metadata page; blank/ECC-faulting pages return zeros.
  dice_stage_meta_t meta;
  HARDENED_RETURN_IF_ERROR(nvm_ctrl_info_read_zeros_on_read_error(
      meta_page, /*offset=*/0,
      /*word_count=*/sizeof(meta) / sizeof(uint32_t), &meta));

  if (launder32(meta.magic) != kDiceStageMetaMagic ||
      launder32(meta.version) != kDiceStageMetaVersion1 ||
      launder32(meta.reserved) != 0 || launder32(meta.cert_len) < 4 ||
      launder32(meta.cert_len) > kDiceStorageMaxCertBytes ||
      launder32(meta.cert_len) > cert_scratch_cap) {
    return kErrorOk;
  }
  HARDENED_CHECK_EQ(meta.magic, kDiceStageMetaMagic);
  HARDENED_CHECK_EQ(meta.version, kDiceStageMetaVersion1);
  HARDENED_CHECK_EQ(meta.reserved, 0);
  HARDENED_CHECK_GE(meta.cert_len, 4);
  HARDENED_CHECK_LE(meta.cert_len, kDiceStorageMaxCertBytes);
  HARDENED_CHECK_LE(meta.cert_len, cert_scratch_cap);

  // Enforce zeroed padding bytes before verifying the metadata digest.
  uint8_t pad_or = 0;
  size_t i = 0;
  for (; launderw(i) < sizeof(meta.pad); ++i) {
    pad_or |= meta.pad[i];
  }
  HARDENED_CHECK_EQ(i, sizeof(meta.pad));
  if (launder32(pad_or) != 0) {
    return kErrorOk;
  }
  HARDENED_CHECK_EQ(pad_or, 0);

  hmac_sha384_digest_t expected_meta_sha384;
  poison_inverted_words(expected_meta_sha384.digest, meta.meta_sha384.digest,
                        ARRAYSIZE(expected_meta_sha384.digest));
  hmac_sha384(&meta, offsetof(dice_stage_meta_t, meta_sha384),
              &expected_meta_sha384);
  hardened_bool_t meta_eq =
      hardened_memeq(meta.meta_sha384.digest, expected_meta_sha384.digest,
                     ARRAYSIZE(expected_meta_sha384.digest));
  hardened_memshred(expected_meta_sha384.digest,
                    ARRAYSIZE(expected_meta_sha384.digest));
  if (launder32(meta_eq) != kHardenedBoolTrue) {
    return kErrorOk;
  }
  HARDENED_CHECK_EQ(meta_eq, kHardenedBoolTrue);

  // Read only ceil(cert_len / 4) words so unwritten trailing pages in the
  // 8 KiB slot cannot trigger blank-page ECC errors.
  uint32_t cert_words =
      (meta.cert_len + (uint32_t)sizeof(uint32_t) - 1) / sizeof(uint32_t);
  HARDENED_CHECK_LE(cert_words, kDiceStorageMaxCertBytes / sizeof(uint32_t));
  HARDENED_RETURN_IF_ERROR(nvm_ctrl_info_read_zeros_on_read_error(
      cert_page, /*offset=*/0, cert_words, cert_scratch));

  uint32_t asn1_len = cert_x509_asn1_decode_size_header(cert_scratch);
  if (launder32(asn1_len) != meta.cert_len) {
    return kErrorOk;
  }
  HARDENED_CHECK_EQ(asn1_len, meta.cert_len);

  hmac_sha384_digest_t expected_cert_sha384;
  poison_inverted_words(expected_cert_sha384.digest, meta.cert_sha384.digest,
                        ARRAYSIZE(expected_cert_sha384.digest));
  hmac_sha384(cert_scratch, meta.cert_len, &expected_cert_sha384);
  hardened_bool_t cert_eq =
      hardened_memeq(meta.cert_sha384.digest, expected_cert_sha384.digest,
                     ARRAYSIZE(expected_cert_sha384.digest));
  hardened_memshred(expected_cert_sha384.digest,
                    ARRAYSIZE(expected_cert_sha384.digest));
  if (launder32(cert_eq) != kHardenedBoolTrue) {
    return kErrorOk;
  }
  HARDENED_CHECK_EQ(cert_eq, kHardenedBoolTrue);

  memcpy(cached_key_id, &meta.key_id, sizeof(*cached_key_id));
  *valid = kHardenedBoolTrue;
  return kErrorOk;
}

rom_error_t dice_storage_rram_write(dice_storage_stage_t stage,
                                    const cert_key_id_t *key_id,
                                    uint8_t *cert_buf, size_t cert_buf_cap,
                                    size_t cert_len) {
  if (key_id == NULL || cert_buf == NULL || cert_len < 4 ||
      cert_len > kDiceStorageMaxCertBytes ||
      ((uintptr_t)cert_buf % sizeof(uint32_t)) != 0) {
    return kErrorDiceInternal;
  }
  size_t padded_len = round_up_granule(cert_len);
  if (padded_len > cert_buf_cap || padded_len > kDiceStorageMaxCertBytes) {
    return kErrorDiceInternal;
  }
  if (cert_x509_asn1_decode_size_header(cert_buf) != cert_len) {
    return kErrorDiceCertSlotCorrupted;
  }

  nvm_info_page_t meta_page;
  nvm_info_page_t cert_page;
  HARDENED_RETURN_IF_ERROR(resolve_stage_pages(stage, &meta_page, &cert_page));

  // Build metadata digest inputs before modifying/reusing `cert_buf`.
  dice_stage_meta_t meta;
  memset(&meta, 0, sizeof(meta));
  meta.magic = kDiceStageMetaMagic;
  meta.version = kDiceStageMetaVersion1;
  meta.cert_len = (uint32_t)cert_len;
  memcpy(&meta.key_id, key_id, sizeof(meta.key_id));
  hmac_sha384(cert_buf, cert_len, &meta.cert_sha384);
  hmac_sha384(&meta, offsetof(dice_stage_meta_t, meta_sha384),
              &meta.meta_sha384);

  // Zero-pad tail to a 16-byte RRAM granule boundary so `rram_ctrl_data_write`
  // hits `write_aligned()` directly without reading blank RRAM granules.
  if (padded_len > cert_len) {
    memset(cert_buf + cert_len, 0, padded_len - cert_len);
  }

  // Write raw DER certificate payload BEFORE stage metadata so a torn write
  // never leaves fresh metadata pointing at unprogrammed certificate bytes.
  uint32_t padded_words = (uint32_t)(padded_len / sizeof(uint32_t));
  HARDENED_RETURN_IF_ERROR(
      nvm_ctrl_info_write(cert_page, /*offset=*/0, padded_words, cert_buf));

  // Read back written certificate words and verify `cert_sha384`.
  memset(cert_buf, 0, padded_len);
  HARDENED_RETURN_IF_ERROR(
      nvm_ctrl_info_read(cert_page, /*offset=*/0, padded_words, cert_buf));

  hmac_sha384_digest_t rb_cert_sha384;
  poison_inverted_words(rb_cert_sha384.digest, meta.cert_sha384.digest,
                        ARRAYSIZE(rb_cert_sha384.digest));
  hmac_sha384(cert_buf, cert_len, &rb_cert_sha384);
  hardened_bool_t rb_cert_eq =
      hardened_memeq(meta.cert_sha384.digest, rb_cert_sha384.digest,
                     ARRAYSIZE(rb_cert_sha384.digest));
  hardened_memshred(rb_cert_sha384.digest, ARRAYSIZE(rb_cert_sha384.digest));
  if (launder32(rb_cert_eq) != kHardenedBoolTrue) {
    return kErrorDiceCertSlotCorrupted;
  }
  HARDENED_CHECK_EQ(rb_cert_eq, kHardenedBoolTrue);

  // Commit isolated stage metadata page (`sizeof(meta) == 144`, 16 B aligned)
  // and verify read-back.
  const uint32_t kMetaWords = sizeof(meta) / sizeof(uint32_t);
  HARDENED_RETURN_IF_ERROR(
      nvm_ctrl_info_write(meta_page, /*offset=*/0, kMetaWords, &meta));

  dice_stage_meta_t rb_meta;
  memset(&rb_meta, 0, sizeof(rb_meta));
  HARDENED_RETURN_IF_ERROR(
      nvm_ctrl_info_read(meta_page, /*offset=*/0, kMetaWords, &rb_meta));
  hardened_bool_t rb_meta_eq = hardened_memeq(
      (const uint32_t *)&meta, (const uint32_t *)&rb_meta, kMetaWords);
  if (launder32(rb_meta_eq) != kHardenedBoolTrue) {
    return kErrorDiceMetaCorrupted;
  }
  HARDENED_CHECK_EQ(rb_meta_eq, kHardenedBoolTrue);

  return kErrorOk;
}
