// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#include <stdint.h>

extern uint8_t __llvm_prf_cnts_start[];
extern uint8_t __llvm_prf_cnts_end[];

void coverage_restore_asm_counters(uint32_t a, uint32_t b) {
  int32_t remaining = (int32_t)(__llvm_prf_cnts_end - __llvm_prf_cnts_start);
  for (int i = 0; i < 32 && remaining > 0; i++, remaining--) {
    if ((a >> i) & 1) {
      __llvm_prf_cnts_start[i] = 0;
    }
  }
  for (int i = 0; i < 32 && remaining > 0; i++, remaining--) {
    if ((b >> i) & 1) {
      __llvm_prf_cnts_start[i + 32] = 0;
    }
  }
}
