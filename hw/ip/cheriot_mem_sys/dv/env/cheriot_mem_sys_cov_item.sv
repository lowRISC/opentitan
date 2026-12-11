// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// One functional coverage sample from the reference model (cheriot_mem_sys_env_cov::sample_model).
// `kind` says which covergroup it is for; only that group's fields are set. Each kind is made in
// one place (cheriot_mem_sys_ref_model):
//   SweepCap cov_cap, TbreStart cover_start, TbreEnd cover_sweep_end, NvmCap and SweepRace
//   cover_core, MetaAccess cover_bitmap; SweepSnoop is a copy of a SweepRace sample that the
//   scoreboard completes with where the engine's reads were (write_model_cov).

// A value the model knows, or one it leaves open (the C model's tag sets: bit 0 "0 allowed",
// bit 1 "1 allowed").
typedef enum logic [1:0] {TriNo = 2'b01, TriYes = 2'b10, TriEither = 2'b11} tri_e;

// Where a swept capability's base falls against the revocation bitmap.
typedef enum logic [1:0] {BaseInBitmap, BaseBelowHeap, BaseAboveBitmap} base_class_e;

// What a write to TBRE_START does (registers.md, TBRE_START; theory_of_operation.md "Revocation
// Engine").
typedef enum logic [2:0] {
  StartAccepted,
  StartNumZero,     // TBRE_NUM_CAPS is 0
  StartBaseLow,     // the base is below the main SRAM
  StartBaseHigh,    // the base is above the main SRAM and not in the NVM
  StartNotCheriot,  // not in strict CHERIoT mode
  StartWhileBusy,   // a sweep is running
  StartWroteZero    // START written 0
} start_outcome_e;

// When a core write to a swept capability was answered, against the engine's reads of it
// (theory_of_operation.md "Revocation Engine": watched from the presentation of W0's read).
typedef enum logic [1:0] {
  WindowBefore,   // before W0's read could be presented (not observable at the ports)
  WindowAround,   // around it: either outcome allowed
  WindowBetween,  // after W0's read, before W1's
  WindowLate      // after W1's read was presented
} snoop_window_e;

// A capability store to the NVM (theory_of_operation.md "WTRC").
typedef enum logic [1:0] {
  NvmMatch,     // the NVM holds the stored word
  NvmDiffers,   // it holds another
  NvmPartial,   // not a full-word PutFullData
  NvmOutOfSeq   // out of the W0-W1 sequence
} nvm_outcome_e;

// An access on a bitmap port.
typedef enum logic [2:0] {
  MetaAllowed,
  MetaNotCheriot,  // not in strict CHERIoT mode
  MetaBelow,       // below the meta SRAM
  MetaAbove,       // in the tag region or above it
  MetaMisaligned,
  MetaSubword,
  MetaPartial      // PutPartialData
} meta_outcome_e;

// A core store during a sweep, against the sweep.
typedef enum logic [1:0] {
  RaceOutside,     // outside the swept range
  RaceInRange,     // in the range, another meta word than the engine's last read
  RaceSameWord,    // the meta word of the engine's last read
  RaceRevokedCap   // it stores a capability the sweep revokes
} race_kind_e;

class cheriot_mem_sys_cov_item extends uvm_object;
  `uvm_object_utils(cheriot_mem_sys_cov_item)
  `uvm_object_new

  typedef enum {SweepCap, TbreStart, TbreEnd, SweepSnoop, NvmCap, MetaAccess, SweepRace} kind_e;
  kind_e     kind;
  bit [31:0] addr;

  // SweepCap: one swept capability (and the capability a SweepRace store writes over)
  tri_e           s_tag;
  logic           s_sealing;
  base_class_e    s_base_class;
  tri_e           s_bit;        // its revocation bit
  tri_e           s_revoked;    // whether the sweep revokes it
  int             s_exp;        // its exponent E
  logic           s_corr;       // a[E+8:E] < B: the base's block is below the address's

  // TbreStart
  start_outcome_e st_outcome;
  logic           st_clamped;   // an accepted sweep that runs past the top of its region
  logic           st_nvm;       // an accepted sweep of the NVM

  // TbreEnd: the end of a sweep, as the reference model saw it
  tri_e           e_failed;     // ended with TBRE_STATUS.sweep_err (a fault the test injected)
  logic           e_denied;     // ... and that fault was only an error response to a read of the
                                // swept memory, which raises no alert
  logic           e_nvm;
  logic           e_intr_en;    // INTR_ENABLE.tbre_done set as it ended

  // SweepSnoop
  snoop_window_e  w_window;
  logic           w_upper;      // the write is to W1
  tri_e           w_rev;        // it overwrites a tagged capability the sweep would revoke
  logic           w_nvm;

  // NvmCap
  logic           n_upper;      // W1
  nvm_outcome_e   n_outcome;
  tri_e           n_old_tag;    // the tag before the store (as predicted)

  // MetaAccess
  bitmap_port_e   a_port;
  meta_outcome_e  a_outcome;
  logic           a_write;

  // SweepRace
  race_kind_e     r_kind;

  // A copy of this sample with kind `k` (every field copied).
  function cheriot_mem_sys_cov_item copy_as(kind_e k);
    cheriot_mem_sys_cov_item c = cheriot_mem_sys_cov_item::type_id::create("cov_copy");
    c.kind         = k;
    c.addr         = addr;
    c.s_tag        = s_tag;
    c.s_sealing    = s_sealing;
    c.s_base_class = s_base_class;
    c.s_bit        = s_bit;
    c.s_revoked    = s_revoked;
    c.s_exp        = s_exp;
    c.s_corr       = s_corr;
    c.st_outcome   = st_outcome;
    c.st_clamped   = st_clamped;
    c.st_nvm       = st_nvm;
    c.e_failed     = e_failed;
    c.e_denied     = e_denied;
    c.e_nvm        = e_nvm;
    c.e_intr_en    = e_intr_en;
    c.w_window     = w_window;
    c.w_upper      = w_upper;
    c.w_rev        = w_rev;
    c.w_nvm        = w_nvm;
    c.n_upper      = n_upper;
    c.n_outcome    = n_outcome;
    c.n_old_tag    = n_old_tag;
    c.a_port       = a_port;
    c.a_outcome    = a_outcome;
    c.a_write      = a_write;
    c.r_kind       = r_kind;
    return c;
  endfunction
endclass
