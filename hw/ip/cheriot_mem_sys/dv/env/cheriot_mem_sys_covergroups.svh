// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

  covergroup core_access_cg with function sample(cheriot_mem_sys_core_item it, region_e region);
    cp_opcode: coverpoint it.opcode {
      bins get          = {tlul_pkg::Get};
      bins put_full     = {tlul_pkg::PutFullData};
      bins put_partial  = {tlul_pkg::PutPartialData};
    }
    cp_size: coverpoint it.size {
      bins byte_ = {0};
      bins half  = {1};
      bins word  = {2};
    }
    cp_aligned: coverpoint (it.addr[2:0] == 0);
    cp_tag: coverpoint it.tag;
    // Cast away the enum type: Xcelium otherwise prunes all non-enumerator
    // values (OBINVE), even though mode_gating drives all 16 bit encodings.
    cp_mode: coverpoint mode_bits_t'(it.ena) {
      bins cheriot = {prim_mubi_pkg::MuBi4True};
      bins epmp    = {prim_mubi_pkg::MuBi4False};
      bins invalid[] = {0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15};
    }
    // Operation crosses distinguish the three documented mode classes; the
    // encoding point above separately proves every invalid encoding was used.
    cp_mode_class: coverpoint (it.ena == prim_mubi_pkg::MuBi4True ? 0 :
                              it.ena == prim_mubi_pkg::MuBi4False ? 1 : 2) {
      bins cheriot = {0};
      bins epmp = {1};
      bins invalid = {2};
    }
    cp_region: coverpoint region {
      bins sram     = {RegionSram};
      bins nvm      = {RegionNvm};
      bins untagged = {RegionUntagged};
      bins error    = {RegionError};
    }
    cp_err: coverpoint it.err;
    cp_rtag: coverpoint it.rtag iff (it.opcode == tlul_pkg::Get);

    // A store with each tag, and a load with and without the hint, everywhere, in each mode.
    x_op_tag_region_mode: cross cp_opcode, cp_tag, cp_region, cp_mode_class {
      // The core cannot produce a tagged partial write (WTRC fault tests are separate).
      ignore_bins tagged_partial = binsof(cp_opcode.put_partial) && binsof(cp_tag) intersect {1};
    }
    x_write_size_region: cross cp_opcode, cp_size, cp_region {
      ignore_bins reads = binsof(cp_opcode.get);
    }
    // A capability load (hinted word) returning each tag in each tagged region.
    x_load_rtag_region: cross cp_rtag, cp_region, cp_mode_class {
      // Tag-1 responses require strict CHERIoT mode.
      ignore_bins tag_off = binsof(cp_rtag) intersect {1} &&
                            (binsof(cp_mode_class.epmp) || binsof(cp_mode_class.invalid));
      ignore_bins untagged = binsof(cp_region) intersect {RegionUntagged, RegionError};
    }
    x_op_err_region: cross cp_opcode, cp_err, cp_region {
      // RegionError is the bench memory's documented always-error region.
      ignore_bins error_region_success = binsof(cp_region.error) && binsof(cp_err) intersect {0};
      // A successful partial NVM store cannot happen: the NVM is read-only on the interconnect
      // (partial capability stores are refused by the WTRC; plain ones by the read-only NVM, the
      // bench's start_mem_side ro range).
      ignore_bins nvm_partial_success = binsof(cp_opcode.put_partial) &&
          binsof(cp_region.nvm) && binsof(cp_err) intersect {0};
    }
  endgroup

  // The bitmap ports: the software window and the core's TRVK port.
  covergroup bitmap_access_cg with function sample(bit core_port, tl_seq_item it);
    cp_port: coverpoint core_port {
      bins window    = {0};
      bins core_trvk = {1};
    }
    cp_opcode: coverpoint tlul_pkg::tl_a_op_e'(it.a_opcode) {
      bins get         = {tlul_pkg::Get};
      bins put_full    = {tlul_pkg::PutFullData};
      bins put_partial = {tlul_pkg::PutPartialData};
    }
    cp_err: coverpoint it.d_error;
    x_port_op_err: cross cp_port, cp_opcode, cp_err {
      // Both bitmap access checkers refuse PutPartialData.
      ignore_bins partial_success = binsof(cp_opcode.put_partial) && binsof(cp_err) intersect {0};
    }
  endgroup

  // ---- Coverage of the reference model's samples (cheriot_mem_sys_cov_item) ----
  // Each covergroup takes the item; only the fields of its `kind` are set.

  // One swept capability
  covergroup cms_sweep_cap_cg with function sample(cheriot_mem_sys_cov_item it);
    cp_tag: coverpoint it.s_tag {
      bins clear = {TriNo}; bins set_ = {TriYes}; bins either_ = {TriEither};
    }
    cp_sealing: coverpoint it.s_sealing iff (it.s_tag == TriYes);
    cp_base: coverpoint it.s_base_class iff (it.s_tag == TriYes) {
      bins in_range = {BaseInBitmap}; bins below = {BaseBelowHeap}; bins above = {BaseAboveBitmap};
    }
    cp_bit: coverpoint it.s_bit iff (it.s_tag == TriYes && it.s_base_class == BaseInBitmap) {
      bins clear = {TriNo}; bins set_ = {TriYes}; bins either_ = {TriEither};
    }
    cp_revoked: coverpoint it.s_revoked {
      bins clear = {TriNo}; bins set_ = {TriYes}; bins either_ = {TriEither};
    }
    cp_exp: coverpoint it.s_exp iff (it.s_tag == TriYes) {
      bins e0 = {0}; bins low = {[1:4]}; bins mid = {[5:13]}; bins e14 = {14}; bins e24 = {24};
    }
    cp_corr: coverpoint it.s_corr iff (it.s_tag == TriYes);
    x_outcome: cross cp_sealing, cp_base, cp_bit {
      // Bitmap samples exist only for bases in the window; no cross outside it.
      ignore_bins no_bitmap = binsof(cp_base.below) || binsof(cp_base.above);
    }
  endgroup

  // A write to TBRE_START
  covergroup cms_tbre_start_cg with function sample(cheriot_mem_sys_cov_item it);
    cp_outcome: coverpoint it.st_outcome {
      bins accepted    = {StartAccepted};
      bins num_zero    = {StartNumZero};
      bins base_low    = {StartBaseLow};
      bins base_high   = {StartBaseHigh};
      bins not_cheriot = {StartNotCheriot};
      bins while_busy  = {StartWhileBusy};
      bins wrote_zero  = {StartWroteZero};
    }
    cp_clamped: coverpoint it.st_clamped iff (it.st_outcome == StartAccepted);
    cp_nvm:     coverpoint it.st_nvm iff (it.st_outcome == StartAccepted);
    x_region_clamped: cross cp_nvm, cp_clamped;
  endgroup

  // The end of a sweep
  covergroup cms_tbre_end_cg with function sample(cheriot_mem_sys_cov_item it);
    cp_failed: coverpoint it.e_failed {
      bins clear = {TriNo}; bins set_ = {TriYes}; bins either_ = {TriEither};
    }
    cp_denied:  coverpoint it.e_denied iff (it.e_failed == TriYes);
    cp_nvm:     coverpoint it.e_nvm;
    cp_intr_en: coverpoint it.e_intr_en;
    x_failed_intr: cross cp_failed, cp_intr_en;
  endgroup

  // A core write to a swept capability, by when it was answered against the engine's reads of it
  covergroup cms_sweep_snoop_cg with function sample(cheriot_mem_sys_cov_item it);
    cp_window: coverpoint it.w_window {
      // The ports cannot tell "before W0's read was presented" from "presented, not yet taken":
      // both count as around.
      ignore_bins early_unobservable = {WindowBefore};
      bins around  = {WindowAround};
      bins between = {WindowBetween};
      bins late    = {WindowLate};
    }
    cp_upper: coverpoint it.w_upper;
    cp_rev: coverpoint it.w_rev {
      bins clear = {TriNo}; bins set_ = {TriYes}; bins either_ = {TriEither};
    }
    cp_nvm: coverpoint it.w_nvm;
    x_window_word: cross cp_window, cp_upper;
    x_window_rev:  cross cp_window, cp_rev;
  endgroup

  // A capability store to the NVM (theory_of_operation.md "WTRC")
  covergroup cms_nvm_cap_cg with function sample(cheriot_mem_sys_cov_item it);
    cp_upper: coverpoint it.n_upper;
    cp_outcome: coverpoint it.n_outcome {
      bins match = {NvmMatch}; bins differs = {NvmDiffers}; bins partial = {NvmPartial};
      bins out_of_seq = {NvmOutOfSeq};
    }
    cp_old_tag: coverpoint it.n_old_tag {
      bins clear = {TriNo}; bins set_ = {TriYes}; bins either_ = {TriEither};
    }
    x_word_outcome: cross cp_upper, cp_outcome;
    x_outcome_tag:  cross cp_outcome, cp_old_tag;
  endgroup

  // An access on a bitmap port
  covergroup cms_meta_access_cg with function sample(cheriot_mem_sys_cov_item it);
    cp_port: coverpoint it.a_port;
    cp_outcome: coverpoint it.a_outcome {
      bins allowed    = {MetaAllowed};
      bins not_cheriot = {MetaNotCheriot};
      bins below      = {MetaBelow};
      bins above      = {MetaAbove};
      bins misaligned = {MetaMisaligned};
      bins subword    = {MetaSubword};
      bins partial    = {MetaPartial};
    }
    cp_write: coverpoint it.a_write;
    x_all: cross cp_port, cp_outcome, cp_write {
      ignore_bins partial_read = binsof(cp_outcome.partial) && binsof(cp_write) intersect {0};
    }
  endgroup

  // A core store during a sweep, against the sweep
  covergroup cms_sweep_race_cg with function sample(cheriot_mem_sys_cov_item it);
    cp_kind: coverpoint it.r_kind {
      bins outside = {RaceOutside}; bins in_range = {RaceInRange}; bins same_word = {RaceSameWord};
      bins revoked_cap = {RaceRevokedCap};
    }
  endgroup

  // Samples per covergroup, for the report.
  int unsigned model_samples[string];
