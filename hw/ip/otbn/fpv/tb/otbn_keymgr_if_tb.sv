// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Testbench module for otbn_keymgr_if.
// Intended to be used with a formal tool.

module otbn_keymgr_if_tb
  import otbn_pkg::*;
(
  input logic clk_i,
  input logic rst_ni,

  // Keymgr app interface
  input  kmac_pkg::app_req_t keymgr_app_i,
  output kmac_pkg::app_rsp_t keymgr_app_o,

  // CSR write
  input logic        ispr_keymgr_ctrl_wr_i,
  input logic [31:0] ispr_keymgr_ctrl_wdata_i,

  // CSR read
  output logic [31:0] ispr_keymgr_status_rdata_o,

  // WSR write
  input logic               ispr_keymgr_msg_s0_l_wr_i,
  input logic [ExtWLEN-1:0] ispr_keymgr_msg_s0_l_wdata_i,
  input logic               ispr_keymgr_msg_s0_h_wr_i,
  input logic [ExtWLEN-1:0] ispr_keymgr_msg_s0_h_wdata_i,
  input logic               ispr_keymgr_msg_s1_l_wr_i,
  input logic [ExtWLEN-1:0] ispr_keymgr_msg_s1_l_wdata_i,
  input logic               ispr_keymgr_msg_s1_h_wr_i,
  input logic [ExtWLEN-1:0] ispr_keymgr_msg_s1_h_wdata_i,

  // WSR read
  input  logic               ispr_keymgr_msg_s0_l_rd_i,
  output logic [ExtWLEN-1:0] ispr_keymgr_msg_s0_l_rdata_o,
  output logic [ExtWLEN-1:0] ispr_keymgr_msg_s0_h_rdata_o,
  output logic [ExtWLEN-1:0] ispr_keymgr_msg_s1_l_rdata_o,
  output logic [ExtWLEN-1:0] ispr_keymgr_msg_s1_h_rdata_o,

  // Secure wipe
  input logic               sec_wipe_running_i,
  input logic               sec_wipe_ispr_keymgr_msg_s0_l_i,
  input logic               sec_wipe_ispr_keymgr_msg_s0_h_i,
  input logic               sec_wipe_ispr_keymgr_msg_s1_l_i,
  input logic               sec_wipe_ispr_keymgr_msg_s1_h_i,
  input logic [UrndLen-1:0] urnd_data_i,

  // Errors
  output logic sec_wipe_err_o,
  output logic reg_intg_violation_err_o,
  output logic state_err_o
);

  otbn_keymgr_if dut (
    .clk_i,
    .rst_ni,
    .keymgr_app_i,
    .keymgr_app_o,
    .ispr_keymgr_ctrl_wr_i,
    .ispr_keymgr_ctrl_wdata_i,
    .ispr_keymgr_status_rdata_o,
    .ispr_keymgr_msg_s0_l_wr_i,
    .ispr_keymgr_msg_s0_l_wdata_i,
    .ispr_keymgr_msg_s0_h_wr_i,
    .ispr_keymgr_msg_s0_h_wdata_i,
    .ispr_keymgr_msg_s1_l_wr_i,
    .ispr_keymgr_msg_s1_l_wdata_i,
    .ispr_keymgr_msg_s1_h_wr_i,
    .ispr_keymgr_msg_s1_h_wdata_i,
    .ispr_keymgr_msg_s0_l_rd_i,
    .ispr_keymgr_msg_s0_l_rdata_o,
    .ispr_keymgr_msg_s0_h_rdata_o,
    .ispr_keymgr_msg_s1_l_rdata_o,
    .ispr_keymgr_msg_s1_h_rdata_o,
    .sec_wipe_running_i,
    .sec_wipe_ispr_keymgr_msg_s0_l_i,
    .sec_wipe_ispr_keymgr_msg_s0_h_i,
    .sec_wipe_ispr_keymgr_msg_s1_l_i,
    .sec_wipe_ispr_keymgr_msg_s1_h_i,
    .urnd_data_i,
    .sec_wipe_err_o,
    .reg_intg_violation_err_o,
    .state_err_o
  );

endmodule : otbn_keymgr_if_tb
