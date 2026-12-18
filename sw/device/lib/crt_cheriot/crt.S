// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

/**
 * CRT library for CHERIoT.
 *
 * CHERIoT versions of the C runtime initialization routines.
 */

  // NOTE: The "ax" flag below is necessary to ensure that this section
  // is allocated space in ROM by the linker.
  .section .crt, "ax", @progbits

  /**
   * Write zeros into the section bounded by the start and end addresses.
   * The section must be word (4 byte) aligned. It is valid for the section
   * to have a length of 0 (i.e. the start and end addresses may be equal).

   * This function does not require a valid stack pointer, thread pointer,
   * or global pointer. `mtdc` must contain a capability that spans the
   * section to be cleared.
   *
   * Clobbers a0 and t0.
   *
   * @param a0 start address of section to clear (inclusive).
   * @param a1 end address of section to clear (exclusive).
   */
  .balign 4
  .global crt_section_clear
  .type crt_section_clear, @function
crt_section_clear:

  // Check that start is before end.
  bgeu a0, a1, .L_clear_nothing

  // Check that start and end are word aligned.
  or   t0, a0, a1
  andi t0, t0, 0x3
  bnez t0, .L_clear_error

  cspecialr  t0, mtdc
  csetaddr   ca0, ct0, a0
  sub        t0, a1, a0
  csetbounds ca0, ca0, t0
.L_clear_loop:
  sw            zero, 0(a0)
  cincoffsetimm ca0, ca0, 4
  bltu          a0, a1, .L_clear_loop
  cret

  // If section length is 0 just return. Otherwise end is before start
  // which is invalid so trigger an error.
.L_clear_nothing:
  bne  a0, a1, .L_clear_error
  cret

.L_clear_error:
  unimp

  .size crt_section_clear, .-crt_section_clear

// -----------------------------------------------------------------------------

  /**
   * Copy data from the given source into the section bounded by the start and
   * end addresses. Both the section and the source must be word (4 byte)
   * aligned. It is valid for the section to have a length of 0 (i.e. the start
   * and end addresses may be equal). The source is assumed to have the same
   * length as the target section.
   *
   * The destination section and the source must not overlap.
   *
   * This function does not require a valid stack pointer, thread pointer,
   * or global pointer. `mtdc` must contain a capability that spans the
   * section source and destination.
   *
   * Clobbers a0, a2, t0, and t1.
   *
   * @param a0 start address of destination section (inclusive).
   * @param a1 end address of destination section (exclusive).
   * @param a2 address of source data (inclusive).
   */
  .balign 4
  .global crt_section_copy
  .type crt_section_copy, @function
crt_section_copy:

  // Check that start is before end.
  bgeu a0, a1, .L_copy_nothing

  // Check that start and end are word aligned.
  or   t0, a0, a1
  andi t0, t0, 0x3
  bnez t0, .L_copy_error

  // Check that source does not destructively overlap destination
  // (assuming a forwards copy).
  //
  // src  start          end
  //  |     |             |
  //  +-------------+     |
  //  |   source    |     |
  //  +-------------+     |
  //        +-------------+
  //        | destination |
  //        +-------------+
  //        |             |
  //      start          end
  //
  // TODO: disallow all overlap since it indicates API misuse?
  sub  t0, a0, a2           // (start - src) mod 2**32
  sub  t1, a1, a0           // end - start
  bltu t0, t1, .L_copy_error

  cspecialr  t0, mtdc
  csetaddr   ca0, ct0, a0
  csetaddr   ca2, ct0, a2
  sub        t0, a1, a0
  csetbounds ca0, ca0, t0
  csetbounds ca2, ca2, t0

.L_copy_loop:
  lw            t0, 0(a2)
  cincoffsetimm ca2, ca2, 4
  sw            t0, 0(a0)
  cincoffsetimm ca0, ca0, 4
  bltu          a0, a1, .L_copy_loop
  cret

  // If section length is 0 just return. Otherwise end is before start
  // which is invalid so trigger an error.
.L_copy_nothing:
  bne a0, a1, .L_copy_error
  cret

.L_copy_error:
  unimp

  .size crt_section_copy, .-crt_section_copy

// -----------------------------------------------------------------------------

  /**
   * Apply capability relocations.
   *
   * This is a CHERI-specific runtime pass which initializes global/static
   * capabilities. All capability tags are clear upon reset, which means, for
   * example, that capabilities to static buffers and function pointers are
   * initially unusable. Applying capability relocations means re-initializing
   * these capabilities at runtime with valid tags, by re-deriving the expected
   * capability from the root capabilities.
   *
   * The linker generates a section containing capability relocations to be
   * applied. Each entry contains the address of the capability to be fixed,
   * the bounds and address within those bounds it should contain, and what
   * permissions it should have (executable, RW data, or RO data).
   *
   * This function does not require a valid stack pointer, thread pointer,
   * or global pointer. `mtdc` and `mtcc` must both contain a valid capability
   * that spans the full memory space where capabilities can reside, as well as
   * the cap relocs section.
   *
   * Clobbers a0, t0, t1, and t2.
   *
   * @param a0 start address of cap relocs (`__cap_relocs_start`, inclusive).
   * @param a1 end address of cap relocs (`__cap_relocs_end`, exclusive).
   */
  .balign 4
  .global crt_cap_relocs
  .type crt_cap_relocs, @function
crt_cap_relocs:
  /**
   * Capability relocations are of this form:
   *
   * struct cap_reloc {
   *    unsigned long cr_location;
   *    unsigned long cr_base;
   *    unsigned long cr_offset;
   *    unsigned long cr_length;
   *    unsigned long cr_flags;
   * }
   *
   * If the most-significant bit of `cr_flags` is set, the relocated capability
   * is executable (a function pointer), otherwise it is data (e.g a buffer).
   * If the capability is a data capability, then the next bit indicates whether
   * the data is read-only or read-write.
   */

  #define CAP_RELOC_OFFSET_CR_LOCATION (0 * 4)
  #define CAP_RELOC_OFFSET_CR_BASE     (1 * 4)
  #define CAP_RELOC_OFFSET_CR_OFFSET   (2 * 4)
  #define CAP_RELOC_OFFSET_CR_LENGTH   (3 * 4)
  #define CAP_RELOC_OFFSET_CR_FLAGS    (4 * 4)
  #define CAP_RELOC_SIZE               (5 * 4)

  #define CAP_RELOC_CR_FLAGS_EXEC   (1 << 31)
  #define CAP_RELOC_CR_FLAGS_RODATA (1 << 30)

  // Check that start is before end.
  bgeu a0, a1, .L_cap_reloc_nothing

  // Check that start and end are word aligned.
  or   t0, a0, a1
  andi t0, t0, 0x3
  bnez t0, .L_cap_reloc_error

  // Check that the length of the cap relocs section is
  // a multiple of the size of a capability relocation entry.
  sub  t0, a1, a0
  li   t1, CAP_RELOC_SIZE
  remu t0, t0, t1
  bnez t0, .L_cap_reloc_error

  cspecialr  t0, mtdc
  csetaddr   ca0, ct0, a0
  sub        t0, a1, a0
  csetbounds ca0, ca0, t0

.L_cap_relocs_loop:
  bgeu a0, a1, .L_cap_relocs_done

  lw   t0, CAP_RELOC_OFFSET_CR_FLAGS(a0)
  li   t1, CAP_RELOC_CR_FLAGS_EXEC
  and  t1, t0, t1
  bnez t1, .L_cap_reloc_executable
  li   t1, CAP_RELOC_CR_FLAGS_RODATA
  and  t1, t0, t1
  bnez t1, .L_cap_reloc_data_ro
  // Fallthrough - RW data capability.

.L_cap_reloc_data_rw:
  // RW data capability.
  cspecialr     ct0, mtdc
  lw            t1, CAP_RELOC_OFFSET_CR_LOCATION(a0)
  csetaddr      ct2, ct0, t1
  csetboundsimm ct2, ct2, 8
  lw            t1, CAP_RELOC_OFFSET_CR_BASE(a0)
  csetaddr      ct0, ct0, t1
  lw            t1, CAP_RELOC_OFFSET_CR_LENGTH(a0)
  csetbounds    ct0, ct0, t1
  lw            t1, CAP_RELOC_OFFSET_CR_OFFSET(a0)
  cincoffset    ct0, ct0, t1
  li            t1, ~(__CHERI_CAP_PERMISSION_PERMIT_EXECUTE__)
  candperm      ct0, ct0, t1

  sc            ct0, 0(ct2)
  cincoffsetimm ca0, ca0, CAP_RELOC_SIZE
  j .L_cap_relocs_loop

.L_cap_reloc_data_ro:
  // RO data capability.
  cspecialr     ct0, mtdc
  lw            t1, CAP_RELOC_OFFSET_CR_LOCATION(a0)
  csetaddr      ct2, ct0, t1
  csetboundsimm ct2, ct2, 8
  lw            t1, CAP_RELOC_OFFSET_CR_BASE(a0)
  csetaddr      ct0, ct0, t1
  lw            t1, CAP_RELOC_OFFSET_CR_LENGTH(a0)
  csetbounds    ct0, ct0, t1
  lw            t1, CAP_RELOC_OFFSET_CR_OFFSET(a0)
  cincoffset    ct0, ct0, t1
  li            t1, ~(__CHERI_CAP_PERMISSION_PERMIT_EXECUTE__ | \
                      __CHERI_CAP_PERMISSION_PERMIT_STORE__)
  candperm      ct0, ct0, t1

  sc            ct0, 0(ct2)
  cincoffsetimm ca0, ca0, CAP_RELOC_SIZE
  j .L_cap_relocs_loop

.L_cap_reloc_executable:
  // Executable capability.
  cspecialr     ct0, mtcc
  lw            t1, CAP_RELOC_OFFSET_CR_LOCATION(a0)
  csetaddr      ct2, ct0, t1
  csetboundsimm ct2, ct2, 8
  lw            t1, CAP_RELOC_OFFSET_CR_BASE(a0)
  csetaddr      ct0, ct0, t1
  lw            t1, CAP_RELOC_OFFSET_CR_OFFSET(a0)
  cincoffset    ct0, ct0, t1
  li            t1, ~(__CHERI_CAP_PERMISSION_PERMIT_STORE__)
  candperm      ct0, ct0, t1

  sc            ct0, 0(ct2)
  cincoffsetimm ca0, ca0, CAP_RELOC_SIZE
  j .L_cap_relocs_loop

.L_cap_relocs_done:
  cret

  // If cap relocs length is 0 just return. Otherwise end is before start
  // which is invalid so trigger an error.
.L_cap_reloc_nothing:
  bne a0, a1, .L_cap_reloc_error
  cret

.L_cap_reloc_error:
  unimp

  .size crt_cap_relocs, .-crt_cap_relocs

// -----------------------------------------------------------------------------

  /**
   * Store away the infinite/root memory capability in `_infinite_memory_cap`
   * for C code to derive capabilities to MMIO.
   *
   * Clobbers t0 and t1.
   */
  .balign 4
  .global crt_save_infinite_cap
  .type crt_save_infinite_cap, @function
crt_save_infinite_cap:
  cspecialr ct1, mtdc
  // Manually load absolute address with `lui`+`addi` as the CHERIoT assembler
  // does not recognise the `la` pseudo-instruction.
  lui      t0, %hi(_infinite_memory_cap)
  addi     t0, t0, %lo(_infinite_memory_cap)
  csetaddr ct0, ct1, t0
  sc       ct1, 0(ct0)
  cret

  .size crt_save_infinite_cap, .-crt_save_infinite_cap

// -----------------------------------------------------------------------------

  .section .bss._infinite_memory_cap, "aw", @nobits
  .balign 8
  .globl _infinite_memory_cap
  .type _infinite_memory_cap, @object
_infinite_memory_cap:
  .zero 8
  .size _infinite_memory_cap, . - _infinite_memory_cap
