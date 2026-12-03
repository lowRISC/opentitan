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
#ifndef __ASSEMBLER__

enum {
  /**
   * Number of saved GPRs in `ottf_trapframe_t`.
   * All GPRs except `zero`, `sp`, `gp`, and `tp` are saved.
   */
  kOttfTrapframeRegs = (32 - 4),
};

/**
 * Definition of the OTTF Trapframe for C code.
 */
typedef struct ottf_trapframe {
  uint32_t mepc;
  union {
    struct {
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
    } reg;
    uint32_t regs[kOttfTrapframeRegs];
  } u;
  uint32_t mstatus;
} ottf_trapframe_t;

#endif  // __ASSEMBLER__

/**
 * Field offsets of and size of `ottf_trapframe_t` for use in Assembly context
 * save and restore code.
 *
 * These become undefined for C code after we've finished static assertions.
 * C code should regular C constructs like `sizeof`.
 */

// clang-format off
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
// clang-format on

// Include guard for assembler
#ifndef __ASSEMBLER__

#define U typeof(((ottf_trapframe_t *)0)->u.reg)

static_assert(sizeof(ottf_trapframe_t) == OTTF_TRAPFRAME_SIZE,
              "incorrect size of ottf_trapframe_t");

static_assert(offsetof(ottf_trapframe_t, mepc) == OTTF_TRAPFRAME_OFFSET_MEPC,
              "incorrect offset of mepc in ottf_trapframe_t");

static_assert(offsetof(ottf_trapframe_t, mstatus) ==
                  OTTF_TRAPFRAME_OFFSET_MSTATUS,
              "incorrect offset of mstatus in ottf_trapframe_t");

static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, ra) ==
                  OTTF_TRAPFRAME_OFFSET_RA,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, t0) ==
                  OTTF_TRAPFRAME_OFFSET_T0,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, t1) ==
                  OTTF_TRAPFRAME_OFFSET_T1,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, t2) ==
                  OTTF_TRAPFRAME_OFFSET_T2,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, s0) ==
                  OTTF_TRAPFRAME_OFFSET_S0,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, s1) ==
                  OTTF_TRAPFRAME_OFFSET_S1,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, a0) ==
                  OTTF_TRAPFRAME_OFFSET_A0,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, a1) ==
                  OTTF_TRAPFRAME_OFFSET_A1,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, a2) ==
                  OTTF_TRAPFRAME_OFFSET_A2,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, a3) ==
                  OTTF_TRAPFRAME_OFFSET_A3,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, a4) ==
                  OTTF_TRAPFRAME_OFFSET_A4,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, a5) ==
                  OTTF_TRAPFRAME_OFFSET_A5,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, a6) ==
                  OTTF_TRAPFRAME_OFFSET_A6,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, a7) ==
                  OTTF_TRAPFRAME_OFFSET_A7,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, s2) ==
                  OTTF_TRAPFRAME_OFFSET_S2,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, s3) ==
                  OTTF_TRAPFRAME_OFFSET_S3,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, s4) ==
                  OTTF_TRAPFRAME_OFFSET_S4,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, s5) ==
                  OTTF_TRAPFRAME_OFFSET_S5,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, s6) ==
                  OTTF_TRAPFRAME_OFFSET_S6,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, s7) ==
                  OTTF_TRAPFRAME_OFFSET_S7,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, s8) ==
                  OTTF_TRAPFRAME_OFFSET_S8,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, s9) ==
                  OTTF_TRAPFRAME_OFFSET_S9,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, s10) ==
                  OTTF_TRAPFRAME_OFFSET_S10,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, s11) ==
                  OTTF_TRAPFRAME_OFFSET_S11,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, t3) ==
                  OTTF_TRAPFRAME_OFFSET_T3,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, t4) ==
                  OTTF_TRAPFRAME_OFFSET_T4,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, t5) ==
                  OTTF_TRAPFRAME_OFFSET_T5,
              "incorrect offset of ra in ottf_trapframe_t");
static_assert(offsetof(ottf_trapframe_t, u) + offsetof(U, t6) ==
                  OTTF_TRAPFRAME_OFFSET_T6,
              "incorrect offset of ra in ottf_trapframe_t");

#undef U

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

#endif  // __ASSEMBLER__

#endif  // OPENTITAN_SW_DEVICE_LIB_TESTING_TEST_FRAMEWORK_OTTF_TRAPFRAME_H_
