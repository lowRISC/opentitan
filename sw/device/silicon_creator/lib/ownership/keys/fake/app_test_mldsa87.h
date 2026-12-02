// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_TEST_MLDSA87_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_TEST_MLDSA87_H_

// Big-endian SHA-384(pk_raw) (12 LE words) for app_test_mldsa87.
#define APP_TEST_MLDSA87_TR                                               \
  {.digest = {0x6156374f, 0xf3bf8b88, 0xce6f85a3, 0xb480b17e, 0xb1dcb22e, \
              0xa5a83314, 0x4a6836c2, 0xaaf4296f, 0x78dfc06a, 0x2ac187ad, \
              0xbc769a5e, 0xdd77bde6}}

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_TEST_MLDSA87_H_
