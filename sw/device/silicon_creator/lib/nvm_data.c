// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// The backend-independent half of the NVM firmware-image API.
//
// Whether an image has to be copied anywhere to be reachable depends on the
// NVM, so `nvm_data_load()`/`nvm_data_get()` live in a per-backend file --
// currently only nvm_data_mapped.c -- of which the `nvm_ctrl` build rule
// compiles exactly one. Releasing an image is the same nothing either way.

#include "sw/device/silicon_creator/lib/nvm_ctrl.h"

void nvm_data_unload(nvm_data_id_t data_id) { (void)data_id; }
