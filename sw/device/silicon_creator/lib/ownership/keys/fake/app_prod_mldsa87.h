// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_PROD_MLDSA87_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_PROD_MLDSA87_H_

// Big-endian SHA-384("OT-APPK-v1\0\0" || LE32(alg_id) || pk_mldsa) (12 LE
// words) for app_prod_mldsa87 (ML-DSA-87 only).
#define APP_PROD_MLDSA87_ONLY_COMMITMENT                                  \
  {.digest = {0xde763961, 0xa2075c43, 0xd13b4a1f, 0x2cd2b964, 0xeca9f2b4, \
              0x8735d50c, 0x70d57b6f, 0x700e4298, 0xeb8c4261, 0x0d4dfc47, \
              0x8b156d35, 0x57b413f1}}

// Big-endian SHA-384("OT-APPK-v1\0\0" || LE32(alg_id) || pk_mldsa || pk_slhdsa)
// (12 LE words) for app_prod_mldsa87 + app_prod_spx (Hybrid).
#define APP_PROD_MLDSA87_HYBRID_COMMITMENT                                \
  {.digest = {0xe285ce1a, 0xc43aeb13, 0xb69a784a, 0x408969c3, 0x1ca9d0e3, \
              0x8e105925, 0x47e2eb48, 0x90c55cc0, 0xa116c98e, 0x3526abb1, \
              0xbd349003, 0xa8defbb3}}

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_OWNERSHIP_KEYS_FAKE_APP_PROD_MLDSA87_H_
