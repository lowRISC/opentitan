// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
// Standalone primary-partition bench. All configuration uses the DUT's TL-UL port.
module i3c_smoke (
  input logic clk_i,
  input logic rst_ni,
  input logic clk_aon_i,
  input logic rst_aon_ni,
  input logic a_valid,
  input logic a_write,
  input logic [31:0] a_address,
  input logic [31:0] a_data,
  output logic a_ready,
  input logic d_ready,
  output logic d_valid,
  output logic [31:0] d_data,
  output logic [2:0] d_opcode,
  output logic [7:0] d_source,
  output logic [1:0] d_size,
  output logic d_error,
  output logic d_intg_error,
  input logic ctrl_scl,
  input logic ctrl_sda,
  // SDA drive of a second external target model (multi-peer tests only).
  // Held at 1 (released) by the environment otherwise.
  input logic peer2_sda,
  output logic bus_scl,
  output logic bus_sda,
  // Raw DUT pad drive for the passive bus checker, which attributes each bit to
  // the DUT or to the external peer. Not used by the stimulus.
  output logic dut_scl_o,
  output logic dut_scl_en_o,
  output logic dut_sda_o,
  output logic dut_sda_en_o,
  output logic intr_targ,
  output logic intr_hci,
  output logic alert_active
);
  import tlul_pkg::*;
  tl_h2d_t tl_raw, tl_h2d;
  tl_d2h_t tl_d2h;
  prim_alert_pkg::alert_tx_t [i3c_reg_pkg::NumAlerts-1:0] alert_tx;
  logic dut_scl, dut_scl_en, dut_sda, dut_sda_en;

  always_comb begin
    tl_raw = TL_H2D_DEFAULT;
    tl_raw.a_valid = a_valid;
    tl_raw.a_opcode = a_write ? PutFullData : Get;
    tl_raw.a_address = a_address;
    tl_raw.a_data = a_data;
    tl_raw.a_size = 2;
    tl_raw.a_mask = 4'hf;
    tl_raw.a_source = '0;
    tl_raw.a_user.instr_type = prim_mubi_pkg::MuBi4False;
    tl_raw.d_ready = d_ready;
  end
  tlul_cmd_intg_gen u_cmd_intg (.tl_i(tl_raw), .tl_o(tl_h2d));
  tlul_rsp_intg_chk #(.EnableRspDataIntgCheck(1)) u_rsp_intg (
    .tl_i(tl_d2h), .err_o(d_intg_error)
  );
  assign a_ready = tl_d2h.a_ready;
  assign d_valid = tl_d2h.d_valid;
  assign d_data = tl_d2h.d_data;
  assign d_opcode = tl_d2h.d_opcode;
  assign d_source = tl_d2h.d_source;
  assign d_size = tl_d2h.d_size;
  assign d_error = tl_d2h.d_error;
  assign alert_active = alert_tx[0].alert_p;

  // Logical bus resolution matching the reused models' convention: 1 releases
  // the line. This models digital SDR transfers, not electrical contention or
  // pull-up timing. ctrl_scl/ctrl_sda carry the primary external peer of each test.
  // This is the Antmicro controller in target tests, the Antmicro target in controller
  // tests. Software enables only one DUT role per test. Multi-peer controller
  // tests add a second target model on peer2_sda; all SDA drivers resolve by AND.
  assign bus_scl = ctrl_scl & (dut_scl | ~dut_scl_en);
  assign bus_sda = ctrl_sda & peer2_sda & (dut_sda | ~dut_sda_en);
  assign dut_scl_o = dut_scl;
  assign dut_scl_en_o = dut_scl_en;
  assign dut_sda_o = dut_sda;
  assign dut_sda_en_o = dut_sda_en;

  i3c_part_primary #(.ClkFreq(50_000_000)) dut (
    .clk_i, .rst_ni, .clk_aon_i, .rst_aon_ni,
    .tl_i(tl_h2d), .tl_o(tl_d2h),
    .alert_rx_i({i3c_reg_pkg::NumAlerts{prim_alert_pkg::ALERT_RX_DEFAULT}}),
    .alert_tx_o(alert_tx),
    .racl_policies_i(top_racl_pkg::RACL_POLICY_VEC_DEFAULT), .racl_error_o(),
    .cio_scl_i(bus_scl), .cio_scl_o(dut_scl), .cio_scl_en_o(dut_scl_en),
    .cio_sda_i(bus_sda), .cio_sda_o(dut_sda), .cio_sda_en_o(dut_sda_en),
    .ctrl_scl_pu_en_o(), .cio_ctrl_sda_pu_o(), .cio_ctrl_sda_pu_en_o(),
    .scl_hk_en_o(), .sda_hk_en_o(),
    .rstdet_enable_o(), .rstdet_o(), .rstdet_i(i3c_pkg::I3C_RSTDET_RSP_DEFAULT),
    .intr_hci_o(intr_hci), .intr_targ_o(intr_targ),
    .ram_cfg_i(prim_ram_1p_pkg::RAM_1P_CFG_REQ_DEFAULT), .ram_cfg_o(),
    .dat_cfg_i(prim_ram_1p_pkg::RAM_1P_CFG_REQ_DEFAULT), .dat_cfg_o(),
    .dct_cfg_i(prim_ram_1p_pkg::RAM_1P_CFG_REQ_DEFAULT), .dct_cfg_o(),
    .mbist_en_i(1'b0), .scan_clk_i(1'b0), .scan_rst_ni(1'b1),
    .scanmode_i(prim_mubi_pkg::MuBi4False)
  );
endmodule
