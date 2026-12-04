// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_MOCK_HMAC_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_MOCK_HMAC_H_

#include "sw/device/lib/base/global_mock.h"
#include "sw/device/silicon_creator/lib/drivers/hmac.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

namespace rom_test {
namespace internal {

/**
 * Mock class for hmac.c.
 */
class MockHmac : public global_mock::GlobalMock<MockHmac> {
 public:
  MOCK_METHOD(void, sha256_configure, (bool));
  MOCK_METHOD(void, sha256_start, ());
  MOCK_METHOD(void, sha256_init, ());
  MOCK_METHOD(void, sha256_update, (const void *, size_t));
  MOCK_METHOD(void, sha256_update_words, (const uint32_t *, size_t));
  MOCK_METHOD(void, sha256_process, ());
  MOCK_METHOD(void, sha256_final_truncated, (uint32_t *, size_t));
  MOCK_METHOD(void, sha256_final, (hmac_digest_t *));
  MOCK_METHOD(void, sha256, (const void *, size_t, hmac_digest_t *));
  MOCK_METHOD(void, sha256_save, (hmac_context_t *));
  MOCK_METHOD(void, sha256_restore, (const hmac_context_t *));
  MOCK_METHOD(void, sha384_configure, ());
  MOCK_METHOD(void, sha384_init, ());
  MOCK_METHOD(void, sha384_update, (const void *, size_t));
  MOCK_METHOD(void, sha384_update_words, (const uint32_t *, size_t));
  MOCK_METHOD(void, sha384_process, ());
  MOCK_METHOD(void, sha384_final, (hmac_sha384_digest_t *));
  MOCK_METHOD(void, sha384, (const void *, size_t, hmac_sha384_digest_t *));
};

}  // namespace internal

using MockHmac = testing::StrictMock<internal::MockHmac>;

}  // namespace rom_test

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_DRIVERS_MOCK_HMAC_H_
