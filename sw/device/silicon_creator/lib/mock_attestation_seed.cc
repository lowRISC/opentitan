// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/mock_attestation_seed.h"

namespace rom_test {
extern "C" {

rom_error_t otbn_boot_attestation_keygen_seed(uint32_t additional_seed_idx,
                                              uint32_t *seed) {
  return MockAttestationSeed::Instance().KeygenSeed(additional_seed_idx, seed);
}

}  // extern "C"
}  // namespace rom_test
