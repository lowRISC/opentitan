// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Testbench module for otbn_kmac_if.
// Intended to be used with a formal tool.

module otbn_kmac_if_tb
  import otbn_pkg::*;
(
  input logic clk_i,
  input logic rst_ni,
  output kmac_pkg::app_req_t app_req_o,
  input kmac_pkg::app_rsp_t app_rsp_i,
  input logic ispr_kmac_status_wr_i,
  input logic[31:0] ispr_kmac_status_wdata_i,
  input logic ispr_kmac_ctrl_wr_i,
  input logic[31:0] ispr_kmac_ctrl_wdata_i,
  input logic ispr_kmac_cfg_wr_i,
  input logic[31:0] ispr_kmac_cfg_wdata_i,
  input logic ispr_kmac_strb_wr_i,
  input logic[31:0] ispr_kmac_strb_wdata_i,
  output logic[31:0] ispr_kmac_status_rdata_o,
  output logic[31:0] ispr_kmac_cfg_rdata_o,
  output logic[31:0] ispr_kmac_strb_rdata_o,
  input logic ispr_kmac_data_s0_wr_i,
  input logic[ExtWLEN-1:0] ispr_kmac_data_s0_wdata_i,
  input logic ispr_kmac_data_s1_wr_i,
  input logic[ExtWLEN-1:0] ispr_kmac_data_s1_wdata_i,
  input logic ispr_kmac_data_s0_rd_i,
  output logic[ExtWLEN-1:0] ispr_kmac_data_s0_rdata_o,
  input logic ispr_kmac_data_s1_rd_i,
  output logic[ExtWLEN-1:0] ispr_kmac_data_s1_rdata_o,
  input logic sec_wipe_running_i,
  input logic sec_wipe_ispr_kmac_data_s0_i,
  input logic sec_wipe_ispr_kmac_data_s1_i,
  input logic[UrndLen-1:0] urnd_data_i,
  output logic sec_wipe_err_o,
  output logic reg_intg_violation_err_o,
  output logic state_err_o
);


  otbn_kmac_if dut (
    .clk_i,
    .rst_ni,
    .app_req_o,
    .app_rsp_i,
    .ispr_kmac_status_wr_i,
    .ispr_kmac_status_wdata_i,
    .ispr_kmac_ctrl_wr_i,
    .ispr_kmac_ctrl_wdata_i,
    .ispr_kmac_cfg_wr_i,
    .ispr_kmac_cfg_wdata_i,
    .ispr_kmac_strb_wr_i,
    .ispr_kmac_strb_wdata_i,
    .ispr_kmac_status_rdata_o,
    .ispr_kmac_cfg_rdata_o,
    .ispr_kmac_strb_rdata_o,
    .ispr_kmac_data_s0_wr_i,
    .ispr_kmac_data_s0_wdata_i,
    .ispr_kmac_data_s1_wr_i,
    .ispr_kmac_data_s1_wdata_i,
    .ispr_kmac_data_s0_rd_i,
    .ispr_kmac_data_s0_rdata_o,
    .ispr_kmac_data_s1_rd_i,
    .ispr_kmac_data_s1_rdata_o,
    .sec_wipe_running_i,
    .sec_wipe_ispr_kmac_data_s0_i,
    .sec_wipe_ispr_kmac_data_s1_i,
    .urnd_data_i,
    .sec_wipe_err_o,
    .reg_intg_violation_err_o,
    .state_err_o
  );


endmodule : otbn_kmac_if_tb
