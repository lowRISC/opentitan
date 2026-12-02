// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_DEV_MLDSA87_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_DEV_MLDSA87_H_

// Big-endian SHA-384(pk_raw) (12 LE words) for app_dev_mldsa87.
#define APP_DEV_MLDSA87_TR                                                \
  {.digest = {0xf8db2a16, 0xd4abd014, 0xd192f61b, 0xb37058d6, 0x14a58270, \
              0x9da10f88, 0xc3c4848f, 0x8d305fc3, 0xa422f091, 0x3ad6bd63, \
              0x4b3b9ee6, 0xc4b23176}}

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_DEV_MLDSA87_H_
