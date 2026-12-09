// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

#ifndef OPENTITAN_SW_DEVICE_LIB_TESTING_TEST_FRAMEWORK_OTTF_TRAPFRAME_H_
#define OPENTITAN_SW_DEVICE_LIB_TESTING_TEST_FRAMEWORK_OTTF_TRAPFRAME_H_

// Include guard for assembler
#if !defined(__ASSEMBLER__)
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#endif  // !defined(__ASSEMBLER__)

/**
 * @file
 * @brief Definitions for the OTTF trapframe type.
 *
 * This header defines the type of the trapframe used in OTTF, and is meant to
 * be included by both C and Assembly code.
 *
 * The assembler pre-processor does not support C constructs, therefore the C
 * struct definition is guarded by the __ASSEMBLER__ macro not being defined.
 *
 * The assembler instead gets just the offsets of each field and the total size
 * of the trapframe.
 *
 * Static assertions in the C-only code are used to ensure that the C and the
 * assembler macros agree on the size and layout of the trapframe.
 */

// Include guard for assembler
#if !defined(__ASSEMBLER__)

/**
 * Number of saved general-purpose registers in `ottf_trapframe_t`.
 * All general-purpose registers except `zero`, `sp`, `gp`, and `tp` are saved.
 */
enum {
#if defined(__CHERIOT__)
  kOttfTrapframeRegs = (16 - 4),
#else
  kOttfTrapframeRegs = (32 - 4),
#endif  // defined(__CHERIOT__)
};

/**
 * General-purpose registers that are saved in `ottf_trapframe_t`.
 */
typedef struct ottf_trapframe_gprs {
#if defined(__CHERIOT__)
  uintptr_t ra;
  uintptr_t t0;
  uintptr_t t1;
  uintptr_t t2;
  uintptr_t s0;
  uintptr_t s1;
  uintptr_t a0;
  uintptr_t a1;
  uintptr_t a2;
  uintptr_t a3;
  uintptr_t a4;
  uintptr_t a5;
#else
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
#endif  // defined(__CHERIOT__)
} ottf_trapframe_gprs_t;

/**
 * Definition of the OTTF Trapframe for C code.
 */
typedef struct ottf_trapframe {
#if defined(__CHERIOT__)
  uintptr_t mepc;
#else
  uint32_t mepc;
#endif  // defined(__CHERIOT__)

  union {
    ottf_trapframe_gprs_t gprs;
#if defined(__CHERIOT__)
    uintptr_t regs[kOttfTrapframeRegs];
#else
    uint32_t regs[kOttfTrapframeRegs];
#endif  // defined(__CHERIOT__)
  } u;

  uint32_t mstatus;
} ottf_trapframe_t;

#endif  // !defined(__ASSEMBLER__)

/**
 * Field offsets of and size of `ottf_trapframe_t` for use in Assembly context
 * save and restore code.
 *
 * These become undefined for C code after we've finished static assertions.
 * C code should regular C constructs like `sizeof`.
 */

// clang-format off
#if defined(__CHERIOT__)

#define OTTF_TRAPFRAME_SIZE 112

#define OTTF_TRAPFRAME_OFFSET_MEPC    0
#define OTTF_TRAPFRAME_OFFSET_RA      8
#define OTTF_TRAPFRAME_OFFSET_T0      16
#define OTTF_TRAPFRAME_OFFSET_T1      24
#define OTTF_TRAPFRAME_OFFSET_T2      32
#define OTTF_TRAPFRAME_OFFSET_S0      40
#define OTTF_TRAPFRAME_OFFSET_S1      48
#define OTTF_TRAPFRAME_OFFSET_A0      56
#define OTTF_TRAPFRAME_OFFSET_A1      64
#define OTTF_TRAPFRAME_OFFSET_A2      72
#define OTTF_TRAPFRAME_OFFSET_A3      80
#define OTTF_TRAPFRAME_OFFSET_A4      88
#define OTTF_TRAPFRAME_OFFSET_A5      96
#define OTTF_TRAPFRAME_OFFSET_MSTATUS 104

#else

#define OTTF_TRAPFRAME_SIZE 120

#define OTTF_TRAPFRAME_OFFSET_MEPC    0
#define OTTF_TRAPFRAME_OFFSET_RA      4
#define OTTF_TRAPFRAME_OFFSET_T0      8
#define OTTF_TRAPFRAME_OFFSET_T1      12
#define OTTF_TRAPFRAME_OFFSET_T2      16
#define OTTF_TRAPFRAME_OFFSET_S0      20
#define OTTF_TRAPFRAME_OFFSET_S1      24
#define OTTF_TRAPFRAME_OFFSET_A0      28
#define OTTF_TRAPFRAME_OFFSET_A1      32
#define OTTF_TRAPFRAME_OFFSET_A2      36
#define OTTF_TRAPFRAME_OFFSET_A3      40
#define OTTF_TRAPFRAME_OFFSET_A4      44
#define OTTF_TRAPFRAME_OFFSET_A5      48
#define OTTF_TRAPFRAME_OFFSET_A6      52
#define OTTF_TRAPFRAME_OFFSET_A7      56
#define OTTF_TRAPFRAME_OFFSET_S2      60
#define OTTF_TRAPFRAME_OFFSET_S3      64
#define OTTF_TRAPFRAME_OFFSET_S4      68
#define OTTF_TRAPFRAME_OFFSET_S5      72
#define OTTF_TRAPFRAME_OFFSET_S6      76
#define OTTF_TRAPFRAME_OFFSET_S7      80
#define OTTF_TRAPFRAME_OFFSET_S8      84
#define OTTF_TRAPFRAME_OFFSET_S9      88
#define OTTF_TRAPFRAME_OFFSET_S10     92
#define OTTF_TRAPFRAME_OFFSET_S11     96
#define OTTF_TRAPFRAME_OFFSET_T3      100
#define OTTF_TRAPFRAME_OFFSET_T4      104
#define OTTF_TRAPFRAME_OFFSET_T5      108
#define OTTF_TRAPFRAME_OFFSET_T6      112
#define OTTF_TRAPFRAME_OFFSET_MSTATUS 116

#endif  // defined(__CHERIOT__)
// clang-format on

// Include guard for assembler
#if !defined(__ASSEMBLER__)

static_assert(sizeof(ottf_trapframe_t) == OTTF_TRAPFRAME_SIZE,
              "incorrect size of ottf_trapframe_t");

static_assert(offsetof(ottf_trapframe_t, mepc) == OTTF_TRAPFRAME_OFFSET_MEPC,
              "incorrect offset of mepc in ottf_trapframe_t");

static_assert(offsetof(ottf_trapframe_t, mstatus) ==
                  OTTF_TRAPFRAME_OFFSET_MSTATUS,
              "incorrect offset of mstatus in ottf_trapframe_t");

static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, ra) ==
                  OTTF_TRAPFRAME_OFFSET_RA,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, t0) ==
                  OTTF_TRAPFRAME_OFFSET_T0,
              "incorrect offset of t0 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, t1) ==
                  OTTF_TRAPFRAME_OFFSET_T1,
              "incorrect offset of t1 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, t2) ==
                  OTTF_TRAPFRAME_OFFSET_T2,
              "incorrect offset of t2 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, s0) ==
                  OTTF_TRAPFRAME_OFFSET_S0,
              "incorrect offset of s0 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, s1) ==
                  OTTF_TRAPFRAME_OFFSET_S1,
              "incorrect offset of s1 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, a0) ==
                  OTTF_TRAPFRAME_OFFSET_A0,
              "incorrect offset of a0 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, a1) ==
                  OTTF_TRAPFRAME_OFFSET_A1,
              "incorrect offset of a1 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, a2) ==
                  OTTF_TRAPFRAME_OFFSET_A2,
              "incorrect offset of a2 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, a3) ==
                  OTTF_TRAPFRAME_OFFSET_A3,
              "incorrect offset of a3 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, a4) ==
                  OTTF_TRAPFRAME_OFFSET_A4,
              "incorrect offset of a4 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, a5) ==
                  OTTF_TRAPFRAME_OFFSET_A5,
              "incorrect offset of a5 in ottf_trapframe_t");

#if !defined(__CHERIOT__)

static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, a6) ==
                  OTTF_TRAPFRAME_OFFSET_A6,
              "incorrect offset of a6 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, a7) ==
                  OTTF_TRAPFRAME_OFFSET_A7,
              "incorrect offset of a7 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, s2) ==
                  OTTF_TRAPFRAME_OFFSET_S2,
              "incorrect offset of s2 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, s3) ==
                  OTTF_TRAPFRAME_OFFSET_S3,
              "incorrect offset of s3 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, s4) ==
                  OTTF_TRAPFRAME_OFFSET_S4,
              "incorrect offset of s4 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, s5) ==
                  OTTF_TRAPFRAME_OFFSET_S5,
              "incorrect offset of s5 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, s6) ==
                  OTTF_TRAPFRAME_OFFSET_S6,
              "incorrect offset of s6 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, s7) ==
                  OTTF_TRAPFRAME_OFFSET_S7,
              "incorrect offset of s7 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, s8) ==
                  OTTF_TRAPFRAME_OFFSET_S8,
              "incorrect offset of s8 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, s9) ==
                  OTTF_TRAPFRAME_OFFSET_S9,
              "incorrect offset of s9 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, s10) ==
                  OTTF_TRAPFRAME_OFFSET_S10,
              "incorrect offset of s10 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, s11) ==
                  OTTF_TRAPFRAME_OFFSET_S11,
              "incorrect offset of s11 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, t3) ==
                  OTTF_TRAPFRAME_OFFSET_T3,
              "incorrect offset of t3 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, t4) ==
                  OTTF_TRAPFRAME_OFFSET_T4,
              "incorrect offset of t4 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, t5) ==
                  OTTF_TRAPFRAME_OFFSET_T5,
              "incorrect offset of t5 in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) +
                      offsetof(ottf_trapframe_gprs_t, t6) ==
                  OTTF_TRAPFRAME_OFFSET_T6,
              "incorrect offset of t6 in ottf_trapframe_t");

#endif  // !defined(__CHERIOT__)

#undef OTTF_TRAPFRAME_SIZE

#undef OTTF_TRAPFRAME_OFFSET_MEPC
#undef OTTF_TRAPFRAME_OFFSET_RA
#undef OTTF_TRAPFRAME_OFFSET_T0
#undef OTTF_TRAPFRAME_OFFSET_T1
#undef OTTF_TRAPFRAME_OFFSET_T2
#undef OTTF_TRAPFRAME_OFFSET_S0
#undef OTTF_TRAPFRAME_OFFSET_S1
#undef OTTF_TRAPFRAME_OFFSET_A0
#undef OTTF_TRAPFRAME_OFFSET_A1
#undef OTTF_TRAPFRAME_OFFSET_A2
#undef OTTF_TRAPFRAME_OFFSET_A3
#undef OTTF_TRAPFRAME_OFFSET_A4
#undef OTTF_TRAPFRAME_OFFSET_A5
#undef OTTF_TRAPFRAME_OFFSET_A6
#undef OTTF_TRAPFRAME_OFFSET_A7
#undef OTTF_TRAPFRAME_OFFSET_S2
#undef OTTF_TRAPFRAME_OFFSET_S3
#undef OTTF_TRAPFRAME_OFFSET_S4
#undef OTTF_TRAPFRAME_OFFSET_S5
#undef OTTF_TRAPFRAME_OFFSET_S6
#undef OTTF_TRAPFRAME_OFFSET_S7
#undef OTTF_TRAPFRAME_OFFSET_S8
#undef OTTF_TRAPFRAME_OFFSET_S9
#undef OTTF_TRAPFRAME_OFFSET_S10
#undef OTTF_TRAPFRAME_OFFSET_S11
#undef OTTF_TRAPFRAME_OFFSET_T3
#undef OTTF_TRAPFRAME_OFFSET_T4
#undef OTTF_TRAPFRAME_OFFSET_T5
#undef OTTF_TRAPFRAME_OFFSET_T6
#undef OTTF_TRAPFRAME_OFFSET_MSTATUS

#endif  // !defined(__ASSEMBLER__)

#endif  // OPENTITAN_SW_DEVICE_LIB_TESTING_TEST_FRAMEWORK_OTTF_TRAPFRAME_H_
