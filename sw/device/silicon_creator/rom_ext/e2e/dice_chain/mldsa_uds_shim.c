// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "sw/device/lib/base/hardened.h"
#include "sw/device/lib/base/macros.h"
#include "sw/device/lib/base/status.h"
#include "sw/device/lib/crypto/drivers/entropy.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/runtime/print.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_console.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/silicon_creator/lib/attestation.h"
#include "sw/device/silicon_creator/lib/base/sec_mmio.h"
#include "sw/device/silicon_creator/lib/cert/cert.h"
#include "sw/device/silicon_creator/lib/cert/dice_keys.h"
#include "sw/device/silicon_creator/lib/cert/otbn_mldsa_attest.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/lib/drivers/keymgr_dpe.h"
#include "sw/device/silicon_creator/lib/drivers/watchdog.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"
#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"
#include "sw/device/silicon_creator/manuf/lib/nvm_info_field.h"

// Blank EmulRegionA reads latch IsFatal=1 rram_ctrl fatal_err alerts
// (FAULT_STATUS.PHY_RELBL_ERR) that persist until reset before test_main().
OTTF_DEFINE_TEST_CONFIG(.ignore_alerts = true);

enum {
  kKeymgrDpeAttestSlot = 1,
  kSeedBlockWords = 32,
  kRramGranuleBytes = 16,
  kHexLineBufCap = 128,
};

static_assert(3 * kAttestationSeedWords <= kSeedBlockWords,
              "Seed block must hold UDS, CDI_0, and CDI_1 seeds");
static_assert((kSeedBlockWords * sizeof(uint32_t)) % kRramGranuleBytes == 0,
              "Seed block must be 16-byte RRAM granule aligned");

static const char kBase64[] =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

// Deterministic test seeds for UDS (idx 0), CDI_0 (idx 1), and CDI_1 (idx 2).
static const uint32_t kSeedValues[3][kAttestationSeedWords] = {
    {0x70717273, 0x74757677, 0x78797a7b, 0x7c7d7e7f, 0x80818283, 0x84858687,
     0x88898a8b, 0x8c8d8e8f, 0x90b1b2b3, 0x94959697},
    {0xa0a1a2a3, 0xa4a5a6a7, 0xa8a9aaab, 0xacadaeaf, 0xb0b1b2b3, 0xb4b5b6b7,
     0xb8b9babb, 0xbcbdbebf, 0xc0b1b2b3, 0xc4c5c6c7},
    {0xd0d1d2d3, 0xd4d5d6d7, 0xd8d9dadb, 0xdcdddedf, 0xe0e1e2e3, 0xe4e5e6e7,
     0xe8e9eaeb, 0xecedeeef, 0xf0b1b2b3, 0xf4f5f6f7},
};

// Keep large ML-DSA-87 public key and raw DER UDS certificate off the stack.
static sigverify_mldsa87_key_t g_uds_pk;
static alignas(16) uint8_t g_uds_cert[kNvmInfoPageDiceMldsaUdsSize];

static void base64_encode(char *dest, const uint8_t *data, int32_t len) {
  for (int32_t i = 0; len > 0; i += 3, len -= 3) {
    // clang-format off
    uint32_t val = (uint32_t)(data[i] << 16 |
                              (len > 1 ? data[i + 1] << 8 : 0) |
                              (len > 2 ? data[i + 2] : 0));
    // clang-format on
    *dest++ = kBase64[(val >> 18) & 0x3f];
    *dest++ = kBase64[(val >> 12) & 0x3f];
    *dest++ = len > 1 ? kBase64[(val >> 6) & 0x3f] : '=';
    *dest++ = len > 2 ? kBase64[(val >> 0) & 0x3f] : '=';
  }
  *dest = '\0';
}

static void print_base64_line(const char *label, const uint8_t *data,
                              size_t len) {
  base_printf("%s: ", label);
  char chunk[65];
  size_t offset = 0;
  while (offset < len) {
    size_t n = len - offset;
    if (n > 48) {
      n = 48;
    }
    base64_encode(chunk, data + offset, (int32_t)n);
    base_printf("%s", chunk);
    offset += n;
  }
  base_printf("\r\n");
}

static int32_t hex_nibble(char c) {
  if (c >= '0' && c <= '9') {
    return c - '0';
  }
  if (c >= 'a' && c <= 'f') {
    return 10 + (c - 'a');
  }
  if (c >= 'A' && c <= 'F') {
    return 10 + (c - 'A');
  }
  return -1;
}

static status_t read_line(ottf_console_t *console, char *buf, size_t cap,
                          size_t *out_len) {
  size_t len = 0;
  while (true) {
    int32_t ch = TRY(ottf_console_getc(console));
    if (ch == '\r') {
      continue;
    }
    if (ch == '\n') {
      buf[len] = '\0';
      *out_len = len;
      return OK_STATUS();
    }
    if (len + 1 >= cap) {
      return RESOURCE_EXHAUSTED();
    }
    buf[len++] = (char)ch;
  }
}

static status_t decode_hex_bytes(const char *hex, size_t hex_len, uint8_t *out,
                                 size_t out_cap, size_t *out_bytes) {
  if (hex_len == 0 || (hex_len & 1u) != 0) {
    return INVALID_ARGUMENT();
  }
  size_t nbytes = hex_len / 2;
  if (nbytes > out_cap) {
    return RESOURCE_EXHAUSTED();
  }
  for (size_t i = 0; i < nbytes; ++i) {
    int32_t hi = hex_nibble(hex[2 * i]);
    int32_t lo = hex_nibble(hex[2 * i + 1]);
    if (hi < 0 || lo < 0) {
      return INVALID_ARGUMENT();
    }
    out[i] = (uint8_t)((hi << 4) | lo);
  }
  *out_bytes = nbytes;
  return OK_STATUS();
}

static status_t provision_test_seeds(void) {
  uint32_t seed_block[kSeedBlockWords];
  memset(seed_block, 0, sizeof(seed_block));
  memcpy(&seed_block[kNvmInfoFieldUdsKeySeedIdx * kAttestationSeedWords],
         kSeedValues[0], sizeof(kSeedValues[0]));
  memcpy(&seed_block[kNvmInfoFieldCdi0KeySeedIdx * kAttestationSeedWords],
         kSeedValues[1], sizeof(kSeedValues[1]));
  memcpy(&seed_block[kNvmInfoFieldCdi1KeySeedIdx * kAttestationSeedWords],
         kSeedValues[2], sizeof(kSeedValues[2]));

  nvm_ctrl_cert_info_page_creator_cfg(kNvmInfoPageAttestationKeySeeds);
  TRY(nvm_ctrl_info_erase(kNvmInfoPageAttestationKeySeeds));
  TRY(nvm_ctrl_info_write(kNvmInfoPageAttestationKeySeeds, /*offset=*/0,
                          ARRAYSIZE(seed_block), seed_block));

  uint32_t seed_rb[kSeedBlockWords];
  memset(seed_rb, 0, sizeof(seed_rb));
  TRY(nvm_ctrl_info_read(kNvmInfoPageAttestationKeySeeds, /*offset=*/0,
                         ARRAYSIZE(seed_rb), seed_rb));
  CHECK_ARRAYS_EQ(seed_block, seed_rb, ARRAYSIZE(seed_block));
  return OK_STATUS();
}

static status_t receive_and_store_uds_cert(void) {
  ottf_console_t *console = ottf_console_get();
  char line[kHexLineBufCap];
  size_t line_len = 0;

  // Receive 4-byte big-endian hex certificate length line.
  TRY(read_line(console, line, sizeof(line), &line_len));
  uint8_t len_bytes[4];
  size_t decoded_len = 0;
  TRY(decode_hex_bytes(line, line_len, len_bytes, sizeof(len_bytes),
                       &decoded_len));
  if (decoded_len != sizeof(len_bytes)) {
    return INVALID_ARGUMENT();
  }
  uint32_t cert_len = ((uint32_t)len_bytes[0] << 24) |
                      ((uint32_t)len_bytes[1] << 16) |
                      ((uint32_t)len_bytes[2] << 8) | (uint32_t)len_bytes[3];
  if (cert_len < 4 || cert_len > sizeof(g_uds_cert)) {
    return INVALID_ARGUMENT();
  }
  base_printf("ACK_LEN\r\n");

  // Receive raw DER certificate bytes in stop-and-wait hex chunks.
  size_t received = 0;
  while (received < cert_len) {
    TRY(read_line(console, line, sizeof(line), &line_len));
    size_t chunk_len = 0;
    TRY(decode_hex_bytes(line, line_len, g_uds_cert + received,
                         cert_len - received, &chunk_len));
    received += chunk_len;
    base_printf("ACK\r\n");
  }

  // Validate ASN.1 outer SEQUENCE length matches `cert_len`.
  uint32_t decoded_asn1_len = cert_x509_asn1_decode_size_header(g_uds_cert);
  if (decoded_asn1_len != cert_len) {
    LOG_ERROR("UDS ASN.1 length mismatch: header=%u received=%u",
              decoded_asn1_len, cert_len);
    return INVALID_ARGUMENT();
  }

  hmac_sha384_digest_t expected_sha384;
  hmac_sha384(g_uds_cert, cert_len, &expected_sha384);

  // Zero-pad tail to a 16-byte RRAM granule boundary and write raw DER at
  // offset 0 of `EmulRegionA[48..63]` (`kNvmInfoPageDiceMldsaUds`).
  size_t padded_len =
      (cert_len + kRramGranuleBytes - 1u) & ~(size_t)(kRramGranuleBytes - 1u);
  if (padded_len > sizeof(g_uds_cert)) {
    return RESOURCE_EXHAUSTED();
  }
  if (padded_len > cert_len) {
    memset(g_uds_cert + cert_len, 0, padded_len - cert_len);
  }
  uint32_t padded_words = (uint32_t)(padded_len / sizeof(uint32_t));
  TRY(nvm_ctrl_info_write(kNvmInfoPageDiceMldsaUds, /*offset=*/0, padded_words,
                          g_uds_cert));

  // Read back and verify SHA-384 integrity before acknowledging.
  memset(g_uds_cert, 0, padded_len);
  TRY(nvm_ctrl_info_read(kNvmInfoPageDiceMldsaUds, /*offset=*/0, padded_words,
                         g_uds_cert));
  hmac_sha384_digest_t rb_sha384;
  hmac_sha384(g_uds_cert, cert_len, &rb_sha384);
  CHECK_ARRAYS_EQ(expected_sha384.digest, rb_sha384.digest,
                  ARRAYSIZE(expected_sha384.digest));

  base_printf("UDS_WRITTEN\r\n");
  return OK_STATUS();
}

static status_t run_uds_shim(void) {
  sec_mmio_init();
  // Mask ROM leaves the watchdog enabled in PROD; disable it while waiting for
  // host UART certificate provisioning.
  watchdog_disable();
  TRY(entropy_complex_init(kHardenedBoolFalse));

  // Provision deterministic test seeds and invalidate any stale CDI_0 / CDI_1
  // stage metadata so Stage 2 executes a clean cold-boot endorsement.
  TRY(provision_test_seeds());
  TRY(nvm_ctrl_info_erase(kNvmInfoPageDiceMetaCdi0));
  TRY(nvm_ctrl_info_erase(kNvmInfoPageDiceMetaCdi1));

  // Verify Mask ROM advanced keymgr_dpe to Available with UDS in Slot 1.
  CHECK(sc_keymgr_dpe_state_check(kScKeymgrDPEStateAvailable) == kErrorOk);

  // Derive raw ML-DSA-87 UDS public key via hardware sideloading.
  TRY(otbn_mldsa_attest_keygen(kKeymgrDpeAttestSlot,
                               &kMldsa87UdsKeymgrDiversifier,
                               kNvmInfoFieldUdsKeySeedIdx, &g_uds_pk,
                               /*tr=*/NULL));

  print_base64_line("UDS_PK", (const uint8_t *)g_uds_pk.data,
                    kSigverifyMldsa87PkBytes);
  base_printf("READY_FOR_UDS_CERT\r\n");

  TRY(receive_and_store_uds_cert());
  return OK_STATUS();
}

bool test_main(void) {
  status_t sts = run_uds_shim();
  if (status_err(sts)) {
    LOG_ERROR("mldsa_uds_shim: %r", sts);
  }
  return status_ok(sts);
}
