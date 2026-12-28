// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Assertions for otbn_mai.
// Intended to be used with a formal tool.

`include "prim_assert.sv"

module otbn_mai_assert_fpv
  import otbn_pkg::*;
#(
  parameter bit SecFixMaiOpSeq = 1'b0
) (
  input logic               clk_i,
  input logic               rst_ni,
  input logic               sec_wipe_mai_i,
  input logic               sec_wipe_running_i,
  input logic               ispr_mai_ctrl_wr_i,
  input logic [31:0]        ispr_mai_ctrl_wdata_i,
  input logic [31:0]        ispr_mai_ctrl_rdata_o,
  input logic [31:0]        ispr_mai_status_rdata_o,
  input logic               ispr_mai_in0_s0_wr_i,
  input logic               sec_wipe_ispr_mai_in0_s0_i,
  input logic [ExtWLEN-1:0] ispr_mai_in0_s0_wdata_i,
  input logic               ispr_mai_in0_s1_wr_i,
  input logic               sec_wipe_ispr_mai_in0_s1_i,
  input logic [ExtWLEN-1:0] ispr_mai_in0_s1_wdata_i,
  input logic               ispr_mai_in1_s0_wr_i,
  input logic               sec_wipe_ispr_mai_in1_s0_i,
  input logic [ExtWLEN-1:0] ispr_mai_in1_s0_wdata_i,
  input logic               ispr_mai_in1_s1_wr_i,
  input logic               sec_wipe_ispr_mai_in1_s1_i,
  input logic [ExtWLEN-1:0] ispr_mai_in1_s1_wdata_i,
  input logic               ispr_mai_res_s0_wr_i,
  input logic               sec_wipe_ispr_mai_res_s0_i,
  input logic [ExtWLEN-1:0] ispr_mai_res_s0_wdata_i,
  input logic               ispr_mai_res_s1_wr_i,
  input logic               sec_wipe_ispr_mai_res_s1_i,
  input logic [ExtWLEN-1:0] ispr_mai_res_s1_wdata_i,
  input logic [ExtWLEN-1:0] ispr_mai_in0_s0_rdata_o,
  input logic [ExtWLEN-1:0] ispr_mai_in0_s1_rdata_o,
  input logic [ExtWLEN-1:0] ispr_mai_in1_s0_rdata_o,
  input logic [ExtWLEN-1:0] ispr_mai_in1_s1_rdata_o,
  input logic [ExtWLEN-1:0] ispr_mai_res_s0_rdata_o,
  input logic [ExtWLEN-1:0] ispr_mai_res_s1_rdata_o,
  input logic [ExtWLEN-1:0] ispr_mod_intg_i,
  input logic               mai_software_error_o,
  input logic               mai_reg_intg_violation_err_o,
  input logic               mai_state_err_o,
  input logic [UrndLen-1:0] urnd_data_i
);

  // No properties yet: this skeleton only establishes that the FPV flow can
  // compile and run on otbn_mai. Assertions, assumptions and covers will be
  // added in follow-up changes.

endmodule : otbn_mai_assert_fpv
