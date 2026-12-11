// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_DICE_STORAGE_RRAM_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_DICE_STORAGE_RRAM_H_

#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/silicon_creator/lib/cert/cert.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/error.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"

#ifdef __cplusplus
extern "C" {
#endif  // __cplusplus

enum {
  /** Magic value ("DICM") identifying a valid `dice_stage_meta_t`. */
  kDiceStageMetaMagic = 0x4d434944,
  /** Metadata schema version 1. */
  kDiceStageMetaVersion1 = 1,
  /** Maximum raw DER certificate size stored in CDI_0/CDI_1 slots (8 KiB). */
  kDiceStorageMaxCertBytes = 8192,
  /** RRAM write granule alignment in bytes (direct `write_aligned()` path). */
  kDiceStorageRramGranuleBytes = 16,
};

/**
 * Independent single-copy per-stage metadata stored on `EmulRegionA` Page 4
 * (`CDI_0`) and Page 5 (`CDI_1`).
 *
 * Total size is 144 bytes (9 x 16-byte RRAM granules), keeping both SHA-384
 * digests 16-byte aligned and bypassing `rram_ctrl`'s `granule_rmw()` path.
 */
typedef struct dice_stage_meta {
  /** `kDiceStageMetaMagic` when valid. */
  uint32_t magic;
  /** `kDiceStageMetaVersion1`. */
  uint32_t version;
  /** Exact raw DER byte length (`<= kDiceStorageMaxCertBytes`). */
  uint32_t cert_len;
  /** Zeroed; preserves 16-byte alignment. */
  uint32_t reserved;
  /** 20-byte big-endian `SHA-384(pk_raw)[0..20)`. */
  cert_key_id_t key_id;
  /** Zeroed; aligns `cert_sha384` to 16 bytes. */
  uint8_t pad[12];
  /** 48-byte big-endian SHA-384 over raw DER bytes `[0..cert_len)`. */
  hmac_sha384_digest_t cert_sha384;
  /** 48-byte big-endian SHA-384 over metadata bytes `[0..96)`. */
  hmac_sha384_digest_t meta_sha384;
} dice_stage_meta_t;

OT_ASSERT_MEMBER_OFFSET(dice_stage_meta_t, magic, 0);
OT_ASSERT_MEMBER_OFFSET(dice_stage_meta_t, version, 4);
OT_ASSERT_MEMBER_OFFSET(dice_stage_meta_t, cert_len, 8);
OT_ASSERT_MEMBER_OFFSET(dice_stage_meta_t, reserved, 12);
OT_ASSERT_MEMBER_OFFSET(dice_stage_meta_t, key_id, 16);
OT_ASSERT_MEMBER_OFFSET(dice_stage_meta_t, pad, 36);
OT_ASSERT_MEMBER_OFFSET(dice_stage_meta_t, cert_sha384, 48);
OT_ASSERT_MEMBER_OFFSET(dice_stage_meta_t, meta_sha384, 96);
OT_ASSERT_SIZE(dice_stage_meta_t, 144);

static_assert(sizeof(dice_stage_meta_t) % kDiceStorageRramGranuleBytes == 0,
              "dice_stage_meta_t must be a multiple of the RRAM write granule");
static_assert(sizeof(dice_stage_meta_t) <= NVM_BYTES_PER_PAGE,
              "dice_stage_meta_t must fit inside a single RRAM page");
static_assert((uint32_t)kNvmInfoPageDiceMldsaCdi0Size ==
                  (uint32_t)kDiceStorageMaxCertBytes,
              "CDI_0 RRAM slot size mismatch");
static_assert((uint32_t)kNvmInfoPageDiceMldsaCdi1Size ==
                  (uint32_t)kDiceStorageMaxCertBytes,
              "CDI_1 RRAM slot size mismatch");

/**
 * DICE attestation stage stored in `EmulRegionA` by `ROM_EXT`.
 */
typedef enum dice_storage_stage {
  kDiceStorageStageCdi0 = 0,
  kDiceStorageStageCdi1 = 1,
} dice_storage_stage_t;

/**
 * Performs a read-only integrity check of the cached stage metadata and raw DER
 * certificate in `EmulRegionA`.
 *
 * Blank or reliability-faulting RRAM pages (`ERR_CODE` containing solely
 * `RD_ERR` and `FAULT_STATUS` containing solely `PHY_RELBL_ERR`, cleared via
 * `rram_ctrl_data_read_zeros_on_read_error()`) are treated as cache misses
 * (`*valid = kHardenedBoolFalse`, returning `kErrorOk`) so the caller can
 * regenerate and persist the stage certificate.
 *
 * @param stage DICE stage (`CDI_0` or `CDI_1`).
 * @param[out] cert_scratch Caller-supplied word-aligned scratch buffer
 *                          receiving the raw DER certificate bytes.
 * @param cert_scratch_cap Capacity of `cert_scratch` in bytes (must be
 *                         `>= kDiceStorageMaxCertBytes`).
 * @param[out] cached_key_id Receives `meta.key_id` when `*valid` is true
 *                           (zeroed otherwise).
 * @param[out] valid Set to `kHardenedBoolTrue` iff metadata, ASN.1 DER length,
 *                   and both SHA-384 digests verify.
 * @return `kErrorOk` on completed check (hit or miss), or a fatal error.
 */
OT_WARN_UNUSED_RESULT
rom_error_t dice_storage_rram_check(dice_storage_stage_t stage,
                                    uint8_t *cert_scratch,
                                    size_t cert_scratch_cap,
                                    cert_key_id_t *cached_key_id,
                                    hardened_bool_t *valid);

/**
 * Persists a raw DER certificate and its isolated stage metadata page to
 * `EmulRegionA` with 16-byte zero-padding and read-back verification.
 *
 * Writes the raw DER certificate bytes to offset `0` of the stage's dedicated
 * slot first (zero-padding `cert_buf[cert_len..padded_len)` in place so
 * `rram_ctrl` takes its direct `write_aligned()` path), reads back and verifies
 * `cert_sha384` (using `cert_buf` as the read-back buffer), writes the stage
 * metadata page second, and reads back and verifies the metadata bytes.
 *
 * @param stage DICE stage (`CDI_0` or `CDI_1`).
 * @param key_id 20-byte big-endian `SHA-384(pk_raw)[0..20)`.
 * @param[in,out] cert_buf Word-aligned buffer holding raw DER bytes on entry;
 *                         zero-padded up to a 16-byte multiple and reused for
 *                         read-back verification.
 * @param cert_buf_cap Capacity of `cert_buf` in bytes (must be at least
 *                     `cert_len` rounded up to 16 bytes).
 * @param cert_len Exact raw DER certificate length in bytes.
 * @return `kErrorOk` on verified write, `kErrorDiceCertSlotCorrupted` or
 *         `kErrorDiceMetaCorrupted` on read-back mismatch, or an NVM/argument
 *         error.
 */
OT_WARN_UNUSED_RESULT
rom_error_t dice_storage_rram_write(dice_storage_stage_t stage,
                                    const cert_key_id_t *key_id,
                                    uint8_t *cert_buf, size_t cert_buf_cap,
                                    size_t cert_len);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_CERT_DICE_STORAGE_RRAM_H_
