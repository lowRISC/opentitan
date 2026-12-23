# Copyright lowRISC contributors.
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

# CHERIoT mode from reset: a 16-byte capability derived from mtdc, its fields, and memory
# accesses through it.

#include "cheriot_macros.h"

  .section .text.init
  .globl _start

# Traps go to the boot address (mtcc keeps mtvec's reset value); no trap is expected.
trap_handler:
  j fail

  .org 0x80
_start:
  # The root memory capability (reset value of mtdc) is tagged
  cspecialr x5, SCR_MTDC
  cgettag x6, x5
  li x7, 1
  bne x6, x7, fail

  # Moving its address to the buffer keeps the tag
  lui x8, %hi(buffer)
  addi x8, x8, %lo(buffer)
  csetaddr x5, x5, x8
  cgetaddr x6, x5
  bne x6, x8, fail
  cgettag x6, x5
  bne x6, x7, fail

  # Bounds of 16 bytes are exact: base is the buffer, length 16, still tagged
  csetboundsimm x5, x5, 16
  cgetbase x6, x5
  bne x6, x8, fail
  cgetlen x6, x5
  li x9, 16
  bne x6, x9, fail
  cgettag x6, x5
  bne x6, x7, fail

  # Stores and loads through the bounded capability, at its base and 4 bytes above
  li x10, 0x5a5a1234
  sw x10, 0(x5)
  cincaddrimm x11, x5, 4
  cgetaddr x6, x11
  addi x12, x8, 4
  bne x6, x12, fail
  not x13, x10
  sw x13, 0(x11)
  lw x6, 0(x5)
  bne x6, x10, fail
  lw x6, 0(x11)
  bne x6, x13, fail

  # CClearTag clears only the tag
  ccleartag x14, x5
  cgettag x6, x14
  bne x6, x0, fail
  cgetaddr x6, x14
  bne x6, x8, fail

pass:
  cheriot_test_end TEST_PASS
fail:
  cheriot_test_end TEST_FAIL

  .data
  .align 4
buffer:
  .word 0, 0, 0, 0
