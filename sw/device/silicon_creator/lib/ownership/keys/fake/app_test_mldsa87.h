// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_TEST_MLDSA87_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_TEST_MLDSA87_H_

// Big-endian SHA-384("OT-APPK-v1\0\0" || LE32(alg_id) || pk_mldsa) (12 LE
// words) for app_test_mldsa87 (ML-DSA-87 only).
#define APP_TEST_MLDSA87_ONLY_COMMITMENT                                  \
  {.digest = {0x16fc355c, 0x89956c51, 0x0f1ed550, 0xa43a3ed2, 0x7249bf45, \
              0xe7915e8b, 0x7c1ca0a8, 0x261cb703, 0x2bb3aa3d, 0xcd9b1065, \
              0x2791b052, 0x1284a344}}

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_TEST_MLDSA87_H_
