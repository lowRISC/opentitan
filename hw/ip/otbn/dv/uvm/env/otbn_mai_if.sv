// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Bound into otbn_mai and used to help collect MAI events for coverage (mai_ops_cg and
// mai_readback_cg in otbn_env_cov).

interface otbn_mai_if (
  input logic clk_i,
  input logic rst_ni,

  // The signals below are all bound in with .* so the names match those in otbn_mai.sv

  // A secure wipe is running. The MAI discards any ongoing operation.
  input logic sec_wipe_mai_i,
  input logic sec_wipe_running_i,

  // A write to MAI_CTRL that is accepted (not a software error) and has START set. ma_mask_op_d is
  // the operation that this START runs, which includes an operation written by the same write.
  input logic                ma_start,
  input otbn_pkg::mask_op_e  ma_mask_op_d,

  // BUSY is the MAI_STATUS.BUSY bit. ma_in_valid_q is high while the input WSRs are being
  // dispatched into the accelerator (that is, MAI_STATUS.INPUT_READY is low). ma_out_ready is high
  // in each cycle where the accelerator produces a result word.
  input logic ma_busy_q,
  input logic ma_in_valid_q,
  input logic ma_out_ready,

  // The index of the first element that the next dispatch processes (the shuffled start index).
  // This is loaded at the end of the preceding dispatch or secure wipe, so it already holds the
  // start index of an operation when START arrives.
  input logic [2:0] in_cnt_load_val_q,

  // The input WSRs and the modulus
  input otbn_pkg::otbn_wide_intg_word_t ispr_mai_in0_s0_q,
  input otbn_pkg::otbn_wide_intg_word_t ispr_mai_in0_s1_q,
  input otbn_pkg::otbn_wide_intg_word_t ispr_mai_in1_s0_q,
  input otbn_pkg::otbn_wide_intg_word_t ispr_mai_in1_s1_q,
  input otbn_pkg::otbn_wide_intg_word_t ispr_mod_intg_i
);

  // Number of 32-bit elements in an input WSR
  localparam int unsigned NumElems = otbn_pkg::BaseWordsPerWLEN;

  // A cycle counter that restarts at reset. This lets coverage code measure the distance in
  // cycles between events.
  longint unsigned cycle_q;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      cycle_q <= '0;
    end else begin
      cycle_q <= cycle_q + 1;
    end
  end

  // A result word is written to the MAI_RES WSRs in this cycle. The accelerator does not write
  // during a secure wipe.
  logic res_wr;
  assign res_wr = ma_out_ready & ~sec_wipe_running_i;

  // The 32-bit data of element idx of one of the input WSRs. which is 0 for MAI_IN0_S0, 1 for
  // MAI_IN0_S1, 2 for MAI_IN1_S0 and 3 for MAI_IN1_S1.
  function automatic logic [31:0] in_word(int unsigned which, int unsigned idx);
    case (which)
      0:       return ispr_mai_in0_s0_q[idx].word;
      1:       return ispr_mai_in0_s1_q[idx].word;
      2:       return ispr_mai_in1_s0_q[idx].word;
      default: return ispr_mai_in1_s1_q[idx].word;
    endcase
  endfunction

  // The modulus that the MAI uses (the lowest 32 bits of the MOD WSR)
  function automatic logic [31:0] mod_word();
    return ispr_mod_intg_i[0].word;
  endfunction

endinterface
