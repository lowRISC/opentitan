// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Assertions for otbn_kmac_if.
// Intended to be used with a formal tool.

`include "prim_assert.sv"

module otbn_kmac_if_assert_fpv
  import otbn_pkg::*;
(
  input logic clk_i,
  input logic rst_ni,
  input kmac_pkg::app_req_t app_req_o,
  input kmac_pkg::app_rsp_t app_rsp_i,
  input logic ispr_kmac_status_wr_i,
  input logic[31:0] ispr_kmac_status_wdata_i,
  input logic ispr_kmac_ctrl_wr_i,
  input logic[31:0] ispr_kmac_ctrl_wdata_i,
  input logic ispr_kmac_cfg_wr_i,
  input logic[31:0] ispr_kmac_cfg_wdata_i,
  input logic ispr_kmac_strb_wr_i,
  input logic[31:0] ispr_kmac_strb_wdata_i,
  input logic[31:0] ispr_kmac_status_rdata_o,
  input logic[31:0] ispr_kmac_cfg_rdata_o,
  input logic[31:0] ispr_kmac_strb_rdata_o,
  input logic ispr_kmac_data_s0_wr_i,
  input logic[ExtWLEN-1:0] ispr_kmac_data_s0_wdata_i,
  input logic ispr_kmac_data_s1_wr_i,
  input logic[ExtWLEN-1:0] ispr_kmac_data_s1_wdata_i,
  input logic ispr_kmac_data_s0_rd_i,
  input logic[ExtWLEN-1:0] ispr_kmac_data_s0_rdata_o,
  input logic ispr_kmac_data_s1_rd_i,
  input logic[ExtWLEN-1:0] ispr_kmac_data_s1_rdata_o,
  input logic sec_wipe_running_i,
  input logic sec_wipe_ispr_kmac_data_s0_i,
  input logic sec_wipe_ispr_kmac_data_s1_i,
  input logic[UrndLen-1:0] urnd_data_i,
  input logic sec_wipe_err_o,
  input logic reg_intg_violation_err_o,
  input logic state_err_o,
  //  DUT FSM state signal (8-bit sparse-FSM encoding)
  input logic [7:0] state_q
);

  // No properties yet: this skeleton only establishes that the FPV flow can
  // compile and run on otbn_kmac_if. Assertions, assumptions and covers will
  // be added in follow-up changes.

endmodule : otbn_kmac_if_assert_fpv
