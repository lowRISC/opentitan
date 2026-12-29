// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CMVP_MODE_COMMANDS_H_
#define OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CMVP_MODE_COMMANDS_H_

#include "sw/device/lib/ujson/ujson_derive.h"

#ifdef __cplusplus
extern "C" {
#endif

// clang-format off

#define CMVP_MODE_OPERATION(_, value) \
    value(_, Init) \
    value(_, IntegrityCheck) \
    value(_, ShowStatus) \
    value(_, ForceFault) \
    value(_, TrySha256) \
    value(_, Quit)
UJSON_SERDE_ENUM(CmvpModeOperation, cmvp_mode_operation_t, CMVP_MODE_OPERATION);

#define CMVP_MODE_OUTPUT(field, string) \
    field(status, uint32_t) \
    field(status_ok, bool) \
    field(show_status, uint8_t) \
    field(kat_state, uint32_t) \
    field(self_check_state, uint8_t)
UJSON_SERDE_STRUCT(CmvpModeOutput, cmvp_mode_output_t, CMVP_MODE_OUTPUT);

// clang-format on

#ifdef __cplusplus
}
#endif
#endif  // OPENTITAN_SW_DEVICE_TESTS_CRYPTO_CMVP_MODE_COMMANDS_H_
