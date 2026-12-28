// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_SILICON_CREATOR_MANUF_LIB_AST_PROGRAM_H_
#define OPENTITAN_SW_DEVICE_SILICON_CREATOR_MANUF_LIB_AST_PROGRAM_H_

#include <stdbool.h>
#include <stdint.h>

#include "sw/device/lib/base/status.h"

/**
 * Sets up the UART (if `verbose`) and the flash info page that holds the AST
 * calibration data.
 *
 * @param verbose Whether to log to the UART.
 * @return OK_STATUS on success.
 */
status_t ast_program_init(bool verbose);

/**
 * Reads the AST calibration data from flash info page 0 and writes it to the
 * AST registers with `ast_program_write_fields()`.
 *
 * @param verbose Whether to log to the UART.
 * @return OK_STATUS on success.
 */
status_t ast_program_config(bool verbose);

/**
 * Writes AST calibration data to the AST registers, field by field.
 *
 * The data has the layout of CREATOR_SW_CFG_AST_CFG, which the AST
 * configuration map describes (ast_trim.h); it is not an image of the AST
 * registers. Only the fields of the phases from AST_TRIM_MANUF_FIRST_PHASE on,
 * whose group is set in the group valid word, are written. The rest of the
 * configuration is left to the ROM, which applies it from OTP on every boot.
 *
 * @param cfg AST calibration data, kFlashInfoAstCalibrationDataSizeIn32BitWords
 * words.
 */
void ast_program_write_fields(const uint32_t *cfg);

#endif  // OPENTITAN_SW_DEVICE_SILICON_CREATOR_MANUF_LIB_AST_PROGRAM_H_
