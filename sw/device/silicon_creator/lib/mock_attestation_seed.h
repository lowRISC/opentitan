// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_MOCK_ATTESTATION_SEED_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_MOCK_ATTESTATION_SEED_H_

#include "sw/device/lib/base/global_mock.h"
#include "sw/device/silicon_creator/lib/attestation_seed.h"
#include "sw/device/silicon_creator/testing/rom_test.h"

namespace rom_test {
namespace internal {

/**
 * Mock class for `attestation_seed`.
 */
class MockAttestationSeed
    : public global_mock::GlobalMock<MockAttestationSeed> {
 public:
  MOCK_METHOD(rom_error_t, KeygenSeed,
              (uint32_t additional_seed_idx, uint32_t *seed));
};

}  // namespace internal

using MockAttestationSeed = testing::StrictMock<internal::MockAttestationSeed>;

}  // namespace rom_test

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_LIB_MOCK_ATTESTATION_SEED_H_
