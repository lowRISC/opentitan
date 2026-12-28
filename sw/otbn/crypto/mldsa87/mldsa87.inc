/* Copyright lowRISC contributors (OpenTitan project). */
/* Licensed under the Apache License, Version 2.0, see LICENSE for details. */
/* SPDX-License-Identifier: Apache-2.0 */

/* Constants and macros common to all ML-DSA-87 routines. */

.ifndef MLDSA87_INC
.set MLDSA87_INC, 1

/*
 * Mode identifiers. The keygen and sign values must match the ones declared in
 * the cryptolib files `sw/device/lib/crypto/include/mldsa.h` and
 * `sw/device/lib/crypto/impl/mldsa/mldsa.c`.
 */
.equ MLDSA87_MODE_KEYGEN_RND, 0x5514edb7
.equ MLDSA87_MODE_KEYGEN_DET, 0xfaacd725
.equ MLDSA87_MODE_SIGN_ABRIDGED, 0x29d8e5c9
.equ MLDSA87_MODE_SIGN_RND, 0x7138777c
.equ MLDSA87_MODE_SIGN_DET, 0x8accea7f
.equ MLDSA87_MODE_VERIFY, 0x1f9b0e52

/*
 * ML-DSA-87 parameters (FIPS-204, Table 1).
 */
.equ MLDSA87_Q, 8380417      /* Modulus, 2^23 - 2^13 + 1. */
.equ MLDSA87_D, 13           /* Dropped bits from t. */
.equ MLDSA87_TAU, 60         /* Number of +/-1's in the challenge polynomial. */
.equ MLDSA87_GAMMA1, 524288  /* Coefficient range of y, 2^19. */
.equ MLDSA87_GAMMA2, 261888  /* Low-order rounding range, (q - 1) / 32. */
.equ MLDSA87_K, 8            /* Rows of A. */
.equ MLDSA87_L, 7            /* Columns of A. */
.equ MLDSA87_BETA, 120       /* tau * eta. */
.equ MLDSA87_OMEGA, 75       /* Max number of 1's in the hint h. */
.equ MLDSA87_GAMMA1_MINUS_BETA, 524168 /* MLDSA87_GAMMA1 - MLDSA87_BETA (0x7ff88). */

/*
 * Hardened sparse constants and dedicated GPR contract for ML-DSA-87 verify.
 *
 * Dedicated verify-hardening GPRs (unused across all mldsa87 callees & xof.s):
 *   x19: Control-flow state accumulator (derives MLDSA87_VERIFY_OK on exit).
 *   x27: Immutable stack-pointer anchor (`mldsa87_stack`).
 *   x23, x26: Callee-immune shadow pointers (e.g., RHO/C in `compute_w_approx`,
 *             entry stack pointer in `sample_in_ball`).
 *
 * `MLDSA87_VERIFY_OK` and `MLDSA87_VERIFY_FAIL` match the values expected by
 * `sw/device/lib/crypto/impl/mldsa/mldsa.c` and the NIST ACVP test vectors.
 * Internal check and step tokens are 11-bit sparse values (pairwise Hamming
 * distance >= 5, Hamming weight 5-6, and distance >= 19 from any 32-bit
 * `val ^ 0x7fffffff` bit-flip corruption) so they fit in a single `addi`/`xori`
 * instruction to preserve OTBN IMEM headroom.
 */
.equ MLDSA87_VERIFY_OK,               0x7baf73d2
.equ MLDSA87_VERIFY_FAIL,             0xadf1aebd
.equ MLDSA87_CHECK_NORM_OK_1,         0x10f
.equ MLDSA87_CHECK_NORM_OK_2,         0x171
.equ MLDSA87_CHECK_NORM_FAIL,         0x1b6
.equ MLDSA87_CHECK_NORM_DELTA_1,      0x0b9
.equ MLDSA87_CHECK_NORM_DELTA_2,      0x0c7
.equ MLDSA87_CHECK_HINT_OK_1,         0x23a
.equ MLDSA87_CHECK_HINT_OK_2,         0x257
.equ MLDSA87_CHECK_HINT_FAIL,         0x2a5
.equ MLDSA87_CHECK_HWC_OK_1,          0x36c
.equ MLDSA87_CHECK_HWC_OK_2,          0x399
.equ MLDSA87_VERIFY_STEP_MOD,         0x3c2
.equ MLDSA87_VERIFY_STEP_SAMPLE_C,    0x466
.equ MLDSA87_VERIFY_STEP_W_APPROX,    0x493
.equ MLDSA87_VERIFY_STEP_USE_HINT,    0x55a
.equ MLDSA87_VERIFY_STEP_CHALL_HASH,  0x5a8
.equ MLDSA87_VERIFY_STATE_INIT,       0x871d8dc2
/* STATE_INIT ^ STEP_MOD ^ NORM_OK_{1,2} ^ HINT_OK_{1,2} ^ STEP_SAMPLE_C ^
   HWC_OK_{1,2} ^ STEP_W_APPROX ^ STEP_USE_HINT ^ STEP_CHALL_HASH. */
.equ MLDSA87_VERIFY_STATE_EXPECTED,   0x871d8ee1
/* MLDSA87_VERIFY_OK ^ MLDSA87_VERIFY_STATE_EXPECTED. */
.equ MLDSA87_VERIFY_OK_MASK,          0xfcb2fd33

/**
 * Wrap a `jal` instruction and perform an instruction count check on the called
 * routine. If the check fails, the program will be trapped.
 *
 * This macro executes 7 instructions if `num_insn` < 2047 and 8 instructions
 * otherwise.
 *
 * @param func The symbol name of the wrapped routine.
 * @param num_insn The expected number of instructions executed by `func`.
 */
.macro jal_fi, func, num_insn
  /* Push the current instruction count onto the call stack. */
  csrrs x1, INSN_CNT, x0
  /* Call the routine and read the new instruction count into x20. */
  jal x1, \func
  csrrs x20, INSN_CNT, x0
  /* Load the expected number of instructions into x21 and add 2 because macro
     has executed 2 instructions since pushing the first instruction count onto
     the stack. */
  li x21, \num_insn
  addi x21, x21, 2
  /* Re-compute the number of instructions before the `jal`. */
  sub x20, x20, x21
  /* Check that the value in x20 matches the one on the call stack. In the
     positive case, perform an explicit long branch since a simple `beq` might
     expand to a different number of instructions depending on the relative
     address of `fatal_error`. Reading from x1 will pop the count from the call
     stack. */
  beq x1, x20, 1f
  jal x0, fatal_error
1:
.endm

/**
 * Push general-purpose registers onto the stack.
 *
 * This macro executes 2 instructions per register.
 *
 * @param regs The registers to push.
 */
.macro push, regs:vararg
  .irp reg, \regs
    sw \reg, 0(x31)
    addi x31, x31, 4
  .endr
.endm

/**
 * Pop general-purpose registers from the stack.
 *
 * The registers must be given in the reverse order of the matching `push`.
 *
 * This macro executes 2 instructions per register.
 *
 * @param regs The registers to pop.
 */
.macro pop, regs:vararg
  .irp reg, \regs
    addi x31, x31, -4
    lw \reg, 0(x31)
  .endr
.endm

/**
 * Dual-checked equality assertion that branches to a nearby `fatal_lbl`
 * trampoline (which jumps to `fatal_error`) if `ra != rb`.
 *
 * Immune to single-instruction `skip` and `zero_read` faults on either branch,
 * and occupies/executes exactly 2 instructions.
 *
 * @param ra First GPR to compare.
 * @param rb Second GPR to compare.
 * @param fatal_lbl Nearby trampoline label within +-4 KiB.
 */
.macro check_eq_fi, ra, rb, fatal_lbl
  bne \ra, \rb, \fatal_lbl
  bne \ra, \rb, \fatal_lbl
.endm

/**
 * Redundantly load a DMEM symbol address into `rd` and trap via `fatal_lbl` on
 * mismatch (single `bne` is sufficient under single-fault since `la` and `bne`
 * cannot both be faulted). Clobbers `x20`.
 *
 * @param rd Destination GPR.
 * @param sym DMEM symbol name.
 * @param fatal_lbl Nearby trampoline label within +-4 KiB.
 */
.macro la_fi, rd, sym, fatal_lbl
  la \rd, \sym
  la x20, \sym
  bne \rd, x20, \fatal_lbl
.endm

.endif /* MLDSA87_INC */
