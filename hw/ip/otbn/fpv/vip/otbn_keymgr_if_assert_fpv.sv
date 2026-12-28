// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Assertions for otbn_keymgr_if.
// Intended to be used with a formal tool.
//
// Scope: protocol and timing only. Data-path correctness (ECC of the captured beat, response
// contents vs the digest WSRs, STRB values seen by software programs) is checked in simulation.

`include "prim_assert.sv"

module otbn_keymgr_if_assert_fpv
  import otbn_pkg::*;
(
  input logic                clk_i,
  input logic                rst_ni,

  input kmac_pkg::app_req_t  keymgr_app_i,
  input kmac_pkg::app_rsp_t  keymgr_app_o,

  input logic                ispr_keymgr_ctrl_wr_i,
  input logic [31:0]         ispr_keymgr_ctrl_wdata_i,
  input logic [31:0]         ispr_keymgr_status_rdata_o,

  input logic                ispr_keymgr_msg_s0_l_wr_i,
  input logic [ExtWLEN-1:0]  ispr_keymgr_msg_s0_l_wdata_i,
  input logic                ispr_keymgr_msg_s0_h_wr_i,
  input logic [ExtWLEN-1:0]  ispr_keymgr_msg_s0_h_wdata_i,
  input logic                ispr_keymgr_msg_s1_l_wr_i,
  input logic [ExtWLEN-1:0]  ispr_keymgr_msg_s1_l_wdata_i,
  input logic                ispr_keymgr_msg_s1_h_wr_i,
  input logic [ExtWLEN-1:0]  ispr_keymgr_msg_s1_h_wdata_i,

  input logic                ispr_keymgr_msg_s0_l_rd_i,
  input logic [ExtWLEN-1:0]  ispr_keymgr_msg_s0_l_rdata_o,
  input logic [ExtWLEN-1:0]  ispr_keymgr_msg_s0_h_rdata_o,
  input logic [ExtWLEN-1:0]  ispr_keymgr_msg_s1_l_rdata_o,
  input logic [ExtWLEN-1:0]  ispr_keymgr_msg_s1_h_rdata_o,

  input logic                sec_wipe_running_i,
  input logic                sec_wipe_ispr_keymgr_msg_s0_l_i,
  input logic                sec_wipe_ispr_keymgr_msg_s0_h_i,
  input logic                sec_wipe_ispr_keymgr_msg_s1_l_i,
  input logic                sec_wipe_ispr_keymgr_msg_s1_h_i,
  input logic [UrndLen-1:0]  urnd_data_i,

  input logic                sec_wipe_err_o,
  input logic                reg_intg_violation_err_o,
  input logic                state_err_o,

  // Internal signal of otbn_keymgr_if (sec_wipe_running_i || latched wipe flag).
  input logic                sec_wipe_detected
);

  // No properties yet: this skeleton only establishes that the FPV flow can
  // compile and run on otbn_keymgr_if. Assertions, assumptions and covers will
  // be added in follow-up changes.

endmodule : otbn_keymgr_if_assert_fpv
