// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_DEV_MLDSA87_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_DEV_MLDSA87_H_

// Big-endian SHA-384("OT-APPK-v1\0\0" || LE32(alg_id) || pk_mldsa) (12 LE
// words) for app_dev_mldsa87 (ML-DSA-87 only).
#define APP_DEV_MLDSA87_ONLY_COMMITMENT                                   \
  {.digest = {0x2e951e93, 0xd75ecdc6, 0xbb06b04f, 0xf226a740, 0x38230985, \
              0x3398779b, 0xef0c97c8, 0xc393411e, 0x6709e084, 0x16b4ae53, \
              0xe7c5a004, 0xebfdaeb5}}

// Big-endian SHA-384("OT-APPK-v1\0\0" || LE32(alg_id) || pk_mldsa || pk_slhdsa)
// (12 LE words) for app_dev_mldsa87 + app_dev_spx (Hybrid).
#define APP_DEV_MLDSA87_HYBRID_COMMITMENT                                 \
  {.digest = {0x20509e37, 0x361f4b57, 0xb6d519bf, 0xdab00a26, 0x9d22d2d7, \
              0xed855b34, 0xf28e74c4, 0xf64f23af, 0x15f4da9b, 0x98755833, \
              0xc506b390, 0xd7d2ad71}}

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_DEV_MLDSA87_H_
