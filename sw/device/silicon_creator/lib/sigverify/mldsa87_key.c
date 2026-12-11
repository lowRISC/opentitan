// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/sigverify/mldsa87_key.h"

// Dummy placeholder byte for ISO C11 (no zero-length arrays); empty context is
// selected by `kSigverifyMldsa87ImageContextSize = 0`.
const uint8_t kSigverifyMldsa87ImageContext[] = {0};
const size_t kSigverifyMldsa87ImageContextSize = 0;
