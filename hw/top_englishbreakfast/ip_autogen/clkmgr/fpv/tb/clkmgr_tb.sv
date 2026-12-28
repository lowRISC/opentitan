// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
module clkmgr_tb
  import clkmgr_pkg::*;
  import lc_ctrl_pkg::lc_tx_t;
  import prim_mubi_pkg::mubi4_t;
(
  // The formal clock and reset
  input clk_i,
  input rst_ni,

  // Bus interface and alerts
  input  tlul_pkg::tl_h2d_t tl_i,
  output tlul_pkg::tl_d2h_t tl_o,
  input  prim_alert_pkg::alert_rx_t [clkmgr_reg_pkg::NumAlerts-1:0] alert_rx_i,
  output prim_alert_pkg::alert_tx_t [clkmgr_reg_pkg::NumAlerts-1:0] alert_tx_o,

  // Idle hints
  input mubi4_t [0:0] idle_i,

  // Life cycle and the external clock
  input  lc_tx_t lc_hw_debug_en_i,
  input  lc_tx_t lc_clk_byp_req_i,
  output lc_tx_t lc_clk_byp_ack_o,
  output mubi4_t io_clk_byp_req_o,
  input  mubi4_t io_clk_byp_ack_i,
  output mubi4_t all_clk_byp_req_o,
  input  mubi4_t all_clk_byp_ack_i,
  output mubi4_t hi_speed_sel_o,
  input  mubi4_t div_step_down_req_i,
  input  mubi4_t calib_rdy_i,

  // Jitter enable and clock gating indications
  output mubi4_t jitter_en_o,
  output clkmgr_cg_en_primary_t cg_en_o,

  // Power manager and scan mode
  input  pwrmgr_pkg::pwr_clk_req_t pwr_i,
  output pwrmgr_pkg::pwr_clk_rsp_t pwr_o,
  input  main_pd_aon_clk_en_i,
  input  mubi4_t scanmode_i,

  // Output clocks
  output clkmgr_out_primary_t clocks_o,
  output clkmgr_out_secondary_t clocks_secondary_o
);

  // Every root clock is the formal clock. The always on clock is 32 times slower, as the clock
  // measurement needs.
  logic clk_main;
  assign clk_main = clk_i;
  logic clk_io;
  assign clk_io = clk_i;
  logic clk_usb;
  assign clk_usb = clk_i;

  logic [4:0] aon_div_q;
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      aon_div_q <= '0;
    end else begin
      aon_div_q <= aon_div_q + 5'd1;
    end
  end
  logic clk_aon;
  assign clk_aon = aon_div_q[4];

  // lc_ctrl is in reset with clkmgr, so its external clock request is Off during reset and free
  // after it.
  lc_tx_t lc_clk_byp_req;
  assign lc_clk_byp_req = rst_ni ? lc_clk_byp_req_i : lc_ctrl_pkg::Off;

  // The two buses between the partitions.
  intraip_s2p_t intraip_s2p;
  intraip_p2s_t intraip_p2s;

  clkmgr_part_primary dut_primary (
    .clk_i,
    .rst_ni,
    .rst_shadowed_ni(rst_ni),
    .clk_main_i(clk_main),
    .rst_main_ni(rst_ni),
    .clk_io_i(clk_io),
    .rst_io_ni(rst_ni),
    .clk_usb_i(clk_usb),
    .rst_usb_ni(rst_ni),
    .rst_aon_ni(rst_ni),
    .rst_io_div4_ni(rst_ni),
    .rst_root_ni(rst_ni),
    .rst_root_main_ni(rst_ni),
    .rst_root_io_ni(rst_ni),
    .rst_root_io_div4_ni(rst_ni),
    .rst_root_usb_ni(rst_ni),
    .tl_i,
    .tl_o,
    .alert_rx_i,
    .alert_tx_o,
    .idle_i,
    .lc_hw_debug_en_i,
    .lc_clk_byp_req_i(lc_clk_byp_req),
    .lc_clk_byp_ack_o,
    .io_clk_byp_req_o,
    .io_clk_byp_ack_i,
    .all_clk_byp_req_o,
    .all_clk_byp_ack_i,
    .hi_speed_sel_o,
    .div_step_down_req_i,
    .calib_rdy_i,
    .jitter_en_o,
    .cg_en_o,
    .clocks_o,
    .intraip_s2p_i(intraip_s2p),
    .intraip_p2s_o(intraip_p2s)
  );

  clkmgr_part_secondary dut_secondary (
    .clk_aon_i(clk_aon),
    .rst_aon_ni(rst_ni),
    .pwr_i,
    .pwr_o,
    .main_pd_aon_clk_en_i,
    .scanmode_i,
    .clocks_secondary_o,
    .intraip_s2p_o(intraip_s2p),
    .intraip_p2s_i(intraip_p2s)
  );

endmodule : clkmgr_tb
