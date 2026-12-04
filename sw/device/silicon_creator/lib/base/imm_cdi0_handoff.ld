/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

/**
 * Raw DER CDI_0 certificate handoff stored in the .imm_cdi0_handoff section
 * of RAM.
 *
 * This buffer is transferred from immutable ROM_EXT to mutable ROM_EXT without
 * shifting .static_critical or .static_dice.
 *
 * This file should be included inside of a `SECTIONS` block where a
 * `ram_main` memory is defined, immediately after the .static_dice section
 * and before .data and .bss.
 */

.imm_cdi0_handoff (NOLOAD) : ALIGN(16) {
  ASSERT(
    . == ALIGN(ORIGIN(ram_main) + SIZEOF(.static_critical) + SIZEOF(.static_dice), 16),
    "Error: .imm_cdi0_handoff section does not follow the .static_dice section.");

  KEEP(*(.imm_cdi0_handoff))

  ASSERT(
    SIZEOF(.imm_cdi0_handoff) == 8240,
    "Error: .imm_cdi0_handoff section size has changed.");
} > ram_main
