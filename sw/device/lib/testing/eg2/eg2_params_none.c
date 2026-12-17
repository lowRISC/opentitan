// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/lib/testing/eg2/eg2_params.h"

// A test without parameters gets an empty table. The weak definitions live in
// their own file so that the compiler of eg2_params.c cannot fold them.
OT_WEAK const eg2_param_t kEg2Params[1];
OT_WEAK const size_t kEg2ParamCount = 0;
