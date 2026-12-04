// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include "sw/device/silicon_creator/lib/base/imm_cdi0_handoff.h"

#include "sw/device/lib/base/macros.h"

// Raw DER CDI_0 certificate handoff populated by immutable ROM_EXT on cache
// miss and flushed/shredded by mutable ROM_EXT.
OT_SET_BSS_SECTION(".imm_cdi0_handoff",
                   OT_USED imm_cdi0_handoff_t imm_cdi0_handoff;)
