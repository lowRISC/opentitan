// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Covers CMVP testplan rows:
//   31: Module name/version service output includes module name and version.
//   32: Output accurately represents the module components.

#include <stdbool.h>
#include <stdint.h>
#include <string.h>

#include "sw/device/lib/base/csr.h"
#include "sw/device/lib/crypto/include/config.h"
#include "sw/device/lib/crypto/include/cryptolib_build_info.h"
#include "sw/device/lib/crypto/include/datatypes.h"
#include "sw/device/lib/runtime/log.h"
#include "sw/device/lib/testing/test_framework/check.h"
#include "sw/device/lib/testing/test_framework/ottf_main.h"
#include "sw/device/tests/crypto/cmvp/cmvp_test_utils.h"

#include CMVP_BLOB_HASH_HEADER

OTTF_DEFINE_TEST_CONFIG();

static otcrypto_state_t g_crypto_state = {0};

bool test_main(void) {
  LOG_INFO("Test: CMVP module name and version service (rows 31-32)");

  CHECK_STATUS_OK(
      otcrypto_init(kOtcryptoKeySecurityLevelHigh, &g_crypto_state));
  CSR_CLEAR_BITS(CSR_REG_CPUCTRL, 0x4);

  uint8_t name_bytes[kOtcryptoModuleNameBytes + 1] = {0};
  otcrypto_byte_buf_t name_buf = OTCRYPTO_MAKE_BUF(
      otcrypto_byte_buf_t, name_bytes, kOtcryptoModuleNameBytes);
  CHECK_STATUS_OK(otcrypto_module_name(&name_buf));
  name_bytes[kOtcryptoModuleNameBytes] = '\0';

  uint32_t version = 0;
  bool released = false;
  uint32_t scm_low = 0;
  uint32_t scm_high = 0;
  CHECK_STATUS_OK(
      otcrypto_build_info(&version, &released, &scm_low, &scm_high));

  uint32_t major = 0;
  uint32_t minor = 0;
  uint32_t patch = 0;
  otcrypto_version_decode(version, &major, &minor, &patch);

  otcrypto_lib_version_t lib_ver = otcrypto_lib_version();
  uint32_t rom_ver = 0;
  CHECK_STATUS_OK(otcrypto_rom_version(&rom_ver));

  LOG_INFO("Module name:    %s", (const char *)name_bytes);
  LOG_INFO("Version (raw):  0x%08x (decoded: %u.%u.%u)", version,
           (unsigned int)major, (unsigned int)minor, (unsigned int)patch);
  LOG_INFO("Lib version:    0x%08x", (unsigned int)lib_ver);
  LOG_INFO("Released:       %s", released ? "true" : "false");
  LOG_INFO("SCM revision:   0x%08x%08x", scm_high, scm_low);
  LOG_INFO("ROM version:    0x%08x", rom_ver);
  cmvp_log_hex("Blob SHA-384 ", kCmvpStoredHash, sizeof(kCmvpStoredHash));

  static const char kExpectedName[] = "otcrypto_earlgrey_cryptolib";
  CHECK(memcmp(name_bytes, kExpectedName, kOtcryptoModuleNameBytes) == 0,
        "Unexpected module name: %s", (const char *)name_bytes);
  CHECK(version == (uint32_t)lib_ver,
        "otcrypto_build_info version (0x%08x) != otcrypto_lib_version (0x%08x)",
        version, (unsigned int)lib_ver);

  uint8_t lock_status = otcrypto_show_status(&g_crypto_state);
  CHECK(lock_status == kHardenedByteBoolFalse,
        "Expected UNLOCKED status, got %s (0x%02x)",
        cmvp_lock_state_str(lock_status), lock_status);

  LOG_INFO("Test: PASSED");
  return true;
}
