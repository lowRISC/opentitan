// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdalign.h>
#include <stddef.h>
#include <stdint.h>

#include "sw/device/lib/base/status.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/runtime/print.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/silicon_creator/lib/cert/cert.h"
#include "sw/device/silicon_creator/lib/nvm_ctrl.h"

// Blank EmulRegionA reads latch IsFatal=1 rram_ctrl fatal_err alerts
// (FAULT_STATUS.PHY_RELBL_ERR) that persist until reset before test_main().
OTTF_DEFINE_TEST_CONFIG(.ignore_alerts = true);

static const char kBase64[] =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

static alignas(4) uint8_t cert_buf[kNvmInfoPageDiceMldsaUdsSize];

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
  // 48 raw bytes -> 64 base64 characters per chunk (multiple of 3 bytes so
  // intermediate chunks emit no '=' padding).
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

static status_t print_mldsa_cert(const char *label, nvm_info_page_t info_page,
                                 size_t slot_size) {
  // Two-step ASN.1 read: read only the 4-byte DER header first so blank
  // trailing RRAM pages do not trigger RD_ERR and zero out valid certs.
  uint32_t header_word = 0;
  TRY(nvm_ctrl_info_read_zeros_on_read_error(info_page, /*offset=*/0,
                                             /*word_count=*/1, &header_word));
  uint32_t cert_len =
      cert_x509_asn1_decode_size_header((const uint8_t *)&header_word);
  if (cert_len < 4 || cert_len > slot_size || cert_len > sizeof(cert_buf)) {
    LOG_INFO("%s not provisioned", label);
    return OK_STATUS();
  }

  uint32_t word_count =
      (cert_len + (uint32_t)sizeof(uint32_t) - 1) / sizeof(uint32_t);
  TRY(nvm_ctrl_info_read_zeros_on_read_error(info_page, /*offset=*/0,
                                             word_count, cert_buf));
  if (cert_x509_asn1_decode_size_header(cert_buf) != cert_len) {
    LOG_INFO("%s not valid", label);
    return OK_STATUS();
  }

  LOG_INFO("%s sz=%u", label, cert_len);
  print_base64_line(label, cert_buf, cert_len);
  return OK_STATUS();
}

static status_t print_owner_block(const char *label,
                                  nvm_info_page_t info_page) {
  enum { kOwnerBlockBytes = 2048 };
  TRY(nvm_ctrl_info_read(info_page, /*offset=*/0,
                         kOwnerBlockBytes / sizeof(uint32_t), cert_buf));
  print_base64_line(label, cert_buf, kOwnerBlockBytes);
  return OK_STATUS();
}

static status_t print_certs(void) {
  // Emit owner blocks first so host rescue tests waiting on `OWNER_PAGE_0`
  // do not have to wait for >20 KiB of base64 ML-DSA-87 certificates over UART.
  TRY(print_owner_block("OWNER_PAGE_0", kNvmInfoPageOwnerSlot0));
  TRY(print_owner_block("OWNER_PAGE_1", kNvmInfoPageOwnerSlot1));

  TRY(print_mldsa_cert("UDS", kNvmInfoPageDiceMldsaUds,
                       kNvmInfoPageDiceMldsaUdsSize));
  TRY(print_mldsa_cert("CDI_0", kNvmInfoPageDiceMldsaCdi0,
                       kNvmInfoPageDiceMldsaCdi0Size));
  TRY(print_mldsa_cert("CDI_1", kNvmInfoPageDiceMldsaCdi1,
                       kNvmInfoPageDiceMldsaCdi1Size));

  return OK_STATUS();
}

bool test_main(void) {
  status_t sts = print_certs();
  if (status_err(sts)) {
    LOG_ERROR("print_certs: %r", sts);
  }
  return status_ok(sts);
}
