// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_TESTING_TEST_FRAMEWORK_OTTF_TRAPFRAME_H_
#define OPENTITAN_SW_DEVICE_LIB_TESTING_TEST_FRAMEWORK_OTTF_TRAPFRAME_H_
// Include guard for assembler
#ifndef __ASSEMBLER__
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#endif  // __ASSEMBLER__

/**
 * @file
 * @brief Definitions for the OTTF trapframe type.
 *
 * This header defines the type of the trapframe used in OTTF,
 * and is meant to be included by both C and Assembly code.
 *
 * The assembler pre-processor does not support C constructs, therefore
 * the C struct definition is guarded by the __ASSEMBLER__ macro not
 * being defined.
 *
 * The assembler instead gets just the offsets of each
 * field and the total size of the trapframe.
 *
 * Static assertions in the C-only code are used to ensure that the C
 * and the assembler macros agree on the size and layout of the trapframe.
 */

// Include guard for assembler
#ifndef __ASSEMBLER__

/**
 * Definition of the OTTF Trapframe for C code.
 */
typedef struct ottf_trapframe {
  uint32_t mepc;
  uint32_t ra;
  uint32_t t0;
  uint32_t t1;
  uint32_t t2;
  uint32_t s0;
  uint32_t s1;
  uint32_t a0;
  uint32_t a1;
  uint32_t a2;
  uint32_t a3;
  uint32_t a4;
  uint32_t a5;
  uint32_t a6;
  uint32_t a7;
  uint32_t s2;
  uint32_t s3;
  uint32_t s4;
  uint32_t s5;
  uint32_t s6;
  uint32_t s7;
  uint32_t s8;
  uint32_t s9;
  uint32_t s10;
  uint32_t s11;
  uint32_t t3;
  uint32_t t4;
  uint32_t t5;
  uint32_t t6;
  uint32_t mstatus;
} ottf_trapframe_t;

#endif  // __ASSEMBLER__

/**
 * Field offsets of and size of `ottf_trapframe_t`
 * for use in Assembly context save/restore code.
 */

#define OTTF_TRAPFRAME_SIZE 120

#define OTTF_TRAPFRAME_OFFSET_MEPC 0
#define OTTF_TRAPFRAME_OFFSET_RA 4
#define OTTF_TRAPFRAME_OFFSET_T0 8
#define OTTF_TRAPFRAME_OFFSET_T1 12
#define OTTF_TRAPFRAME_OFFSET_T2 16
#define OTTF_TRAPFRAME_OFFSET_S0 20
#define OTTF_TRAPFRAME_OFFSET_S1 24
#define OTTF_TRAPFRAME_OFFSET_A0 28
#define OTTF_TRAPFRAME_OFFSET_A1 32
#define OTTF_TRAPFRAME_OFFSET_A2 36
#define OTTF_TRAPFRAME_OFFSET_A3 40
#define OTTF_TRAPFRAME_OFFSET_A4 44
#define OTTF_TRAPFRAME_OFFSET_A5 48
#define OTTF_TRAPFRAME_OFFSET_A6 52
#define OTTF_TRAPFRAME_OFFSET_A7 56
#define OTTF_TRAPFRAME_OFFSET_S2 60
#define OTTF_TRAPFRAME_OFFSET_S3 64
#define OTTF_TRAPFRAME_OFFSET_S4 68
#define OTTF_TRAPFRAME_OFFSET_S5 72
#define OTTF_TRAPFRAME_OFFSET_S6 76
#define OTTF_TRAPFRAME_OFFSET_S7 80
#define OTTF_TRAPFRAME_OFFSET_S8 84
#define OTTF_TRAPFRAME_OFFSET_S9 88
#define OTTF_TRAPFRAME_OFFSET_S10 92
#define OTTF_TRAPFRAME_OFFSET_S11 96
#define OTTF_TRAPFRAME_OFFSET_T3 100
#define OTTF_TRAPFRAME_OFFSET_T4 104
#define OTTF_TRAPFRAME_OFFSET_T5 108
#define OTTF_TRAPFRAME_OFFSET_T6 112
#define OTTF_TRAPFRAME_OFFSET_MSTATUS 116

// Include guard for assembler
#ifndef __ASSEMBLER__

static_assert(sizeof(ottf_trapframe_t) == OTTF_TRAPFRAME_SIZE,
              "incorrect size of ottf_trapframe_t");

static_assert(offsetof(ottf_trapframe_t, mepc) == OTTF_TRAPFRAME_OFFSET_MEPC,
              "incorrect offset of mepc in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, ra) == OTTF_TRAPFRAME_OFFSET_RA,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, t0) == OTTF_TRAPFRAME_OFFSET_T0,
              "incorrect offset of t0 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, t1) == OTTF_TRAPFRAME_OFFSET_T1,
              "incorrect offset of t1 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, t2) == OTTF_TRAPFRAME_OFFSET_T2,
              "incorrect offset of t2 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, s0) == OTTF_TRAPFRAME_OFFSET_S0,
              "incorrect offset of s0 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, s1) == OTTF_TRAPFRAME_OFFSET_S1,
              "incorrect offset of s1 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, a0) == OTTF_TRAPFRAME_OFFSET_A0,
              "incorrect offset of a0 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, a1) == OTTF_TRAPFRAME_OFFSET_A1,
              "incorrect offset of a1 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, a2) == OTTF_TRAPFRAME_OFFSET_A2,
              "incorrect offset of a2 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, a3) == OTTF_TRAPFRAME_OFFSET_A3,
              "incorrect offset of a3 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, a4) == OTTF_TRAPFRAME_OFFSET_A4,
              "incorrect offset of a4 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, a5) == OTTF_TRAPFRAME_OFFSET_A5,
              "incorrect offset of a5 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, a6) == OTTF_TRAPFRAME_OFFSET_A6,
              "incorrect offset of a6 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, a7) == OTTF_TRAPFRAME_OFFSET_A7,
              "incorrect offset of a7 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, s2) == OTTF_TRAPFRAME_OFFSET_S2,
              "incorrect offset of s2 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, s3) == OTTF_TRAPFRAME_OFFSET_S3,
              "incorrect offset of s3 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, s4) == OTTF_TRAPFRAME_OFFSET_S4,
              "incorrect offset of s4 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, s5) == OTTF_TRAPFRAME_OFFSET_S5,
              "incorrect offset of s5 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, s6) == OTTF_TRAPFRAME_OFFSET_S6,
              "incorrect offset of s6 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, s7) == OTTF_TRAPFRAME_OFFSET_S7,
              "incorrect offset of s7 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, s8) == OTTF_TRAPFRAME_OFFSET_S8,
              "incorrect offset of s8 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, s9) == OTTF_TRAPFRAME_OFFSET_S9,
              "incorrect offset of s9 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, s10) == OTTF_TRAPFRAME_OFFSET_S10,
              "incorrect offset of s10 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, s11) == OTTF_TRAPFRAME_OFFSET_S11,
              "incorrect offset of s11 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, t3) == OTTF_TRAPFRAME_OFFSET_T3,
              "incorrect offset of t3 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, t4) == OTTF_TRAPFRAME_OFFSET_T4,
              "incorrect offset of t4 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, t5) == OTTF_TRAPFRAME_OFFSET_T5,
              "incorrect offset of t5 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, t6) == OTTF_TRAPFRAME_OFFSET_T6,
              "incorrect offset of t6 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, mstatus) ==
                  OTTF_TRAPFRAME_OFFSET_MSTATUS,
              "incorrect offset of mstatus in ottf_trapframe_t");

#endif  // __ASSEMBLER__

#endif  // OPENTITAN_SW_DEVICE_LIB_TESTING_TEST_FRAMEWORK_OTTF_TRAPFRAME_H_
