// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_PROD_MLDSA87_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_PROD_MLDSA87_H_

// Big-endian SHA-384(pk_raw) (12 LE words) for app_prod_mldsa87.
#define APP_PROD_MLDSA87_TR                                               \
  {.digest = {0xfeb56d86, 0xb0677c37, 0xfd15a82e, 0xfe7c6750, 0x9e0e0e5c, \
              0x783d3f71, 0x984e2df4, 0x746c6538, 0xd47270b3, 0x7fe09783, \
              0xe20fc865, 0xe9e3b43d}}

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_PROD_MLDSA87_H_
