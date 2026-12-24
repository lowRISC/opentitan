// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Binds of the clkmgr formal testbench for top_earlgrey.

// The testbench's own assumptions, checks and covers.
bind clkmgr_tb clkmgr_assert_fpv tb_i (
  .clk_i, .rst_ni, .aon_clk_i(clk_aon), .scanmode_i, .main_pd_aon_clk_en_i, .pwr_i, .pwr_o,
  .clocks_o, .clocks_secondary_o, .alert_rx_i, .alert_tx_o
);

// TLUL protocol checks on the register interface. Requests are assumed and answers are checked.
bind clkmgr_part_primary tlul_assert #(.EndpointType("Device")) tlul_assert_device (
  .clk_i, .rst_ni, .h2d(tl_i), .d2h(tl_o)
);

// CSR checks generated from data/clkmgr.hjson.
bind clkmgr_part_primary clkmgr_csr_assert_fpv csr_assert_i (
  .clk_i, .rst_ni, .h2d(tl_i), .d2h(tl_o)
);

// The block DV clock control checks from dv/sva, bound as dv/sva/clkmgr_bind.sv binds them. They
// check the root enables against the status to pwrmgr, the software gates, the clock gating
// indications, the division and the external clock. The always on cg_en check is left out, as it
// only checks the initial value.
//
// Not bound in V1, because they rely on how the DV sequences drive the inputs.
// - clkmgr_trans_sva_if, left to the V2 testpoint path_hint_gate.
// - clkmgr_lost_calib_regwen_sva_if and clkmgr_lost_calib_ctrl_en_sva_if, left to the V2
//   testpoint calib_loss.
bind clkmgr_part_primary clkmgr_pwrmgr_sva_if #(.IS_USB(0)) clkmgr_pwrmgr_main_sva_if (
  .clk_i,
  .rst_ni,
  .clk_en(intraip_s2p_i.main_ip_clk_en),
  .status(intraip_p2s_o.main_status)
);

bind clkmgr_part_primary clkmgr_pwrmgr_sva_if #(.IS_USB(0)) clkmgr_pwrmgr_io_sva_if (
  .clk_i,
  .rst_ni,
  .clk_en(intraip_s2p_i.io_ip_clk_en),
  .status(intraip_p2s_o.io_status)
);

bind clkmgr_part_primary clkmgr_pwrmgr_sva_if #(.IS_USB(1)) clkmgr_pwrmgr_usb_sva_if (
  .clk_i,
  .rst_ni,
  .clk_en(intraip_s2p_i.usb_ip_clk_en),
  .status(intraip_p2s_o.usb_status)
);

bind clkmgr_part_primary clkmgr_gated_clock_sva_if clkmgr_io_div4_peri_sva_if (
  .clk(clocks_o.clk_io_div4_powerup),
  .rst_n(rst_io_div4_ni),
  .ip_clk_en(intraip_s2p_i.io_ip_clk_en),
  .sw_clk_en(clk_io_div4_peri_sw_en),
  .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True),
  .gated_clk(clocks_o.clk_io_div4_peri)
);

bind clkmgr_part_primary clkmgr_gated_clock_sva_if clkmgr_io_peri_sva_if (
  .clk(clocks_o.clk_io_powerup),
  .rst_n(rst_io_ni),
  .ip_clk_en(intraip_s2p_i.io_ip_clk_en),
  .sw_clk_en(clk_io_peri_sw_en),
  .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True),
  .gated_clk(clocks_o.clk_io_peri)
);

bind clkmgr_part_primary clkmgr_gated_clock_sva_if clkmgr_usb_peri_sva_if (
  .clk(clocks_o.clk_usb_powerup),
  .rst_n(rst_usb_ni),
  .ip_clk_en(intraip_s2p_i.usb_ip_clk_en),
  .sw_clk_en(clk_usb_peri_sw_en),
  .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True),
  .gated_clk(clocks_o.clk_usb_peri)
);

bind clkmgr_part_primary clkmgr_gated_clock_sva_if clkmgr_io_spi_host1_sva_if (
  .clk(clocks_o.clk_io_powerup),
  .rst_n(rst_io_ni),
  .ip_clk_en(intraip_s2p_i.io_ip_clk_en),
  .sw_clk_en(clk_io_spi_host1_sw_en),
  .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True),
  .gated_clk(clocks_o.clk_io_spi_host1)
);

// The same gated clock check on each clock with only a root gate. The block DV does not bind these.
bind clkmgr_part_primary clkmgr_gated_clock_sva_if clkmgr_io_div4_infra_root_sva_if (
  .clk(clocks_o.clk_io_div4_powerup),
  .rst_n(rst_io_div4_ni),
  .ip_clk_en(intraip_s2p_i.io_ip_clk_en),
  .sw_clk_en(1'b1),
  .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True),
  .gated_clk(clocks_o.clk_io_div4_infra)
);

bind clkmgr_part_primary clkmgr_gated_clock_sva_if clkmgr_io_div4_secure_root_sva_if (
  .clk(clocks_o.clk_io_div4_powerup),
  .rst_n(rst_io_div4_ni),
  .ip_clk_en(intraip_s2p_i.io_ip_clk_en),
  .sw_clk_en(1'b1),
  .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True),
  .gated_clk(clocks_o.clk_io_div4_secure)
);

bind clkmgr_part_primary clkmgr_gated_clock_sva_if clkmgr_io_div4_timers_root_sva_if (
  .clk(clocks_o.clk_io_div4_powerup),
  .rst_n(rst_io_div4_ni),
  .ip_clk_en(intraip_s2p_i.io_ip_clk_en),
  .sw_clk_en(1'b1),
  .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True),
  .gated_clk(clocks_o.clk_io_div4_timers)
);

bind clkmgr_part_primary clkmgr_gated_clock_sva_if clkmgr_io_infra_root_sva_if (
  .clk(clocks_o.clk_io_powerup),
  .rst_n(rst_io_ni),
  .ip_clk_en(intraip_s2p_i.io_ip_clk_en),
  .sw_clk_en(1'b1),
  .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True),
  .gated_clk(clocks_o.clk_io_infra)
);

bind clkmgr_part_primary clkmgr_gated_clock_sva_if clkmgr_main_infra_root_sva_if (
  .clk(clocks_o.clk_main_powerup),
  .rst_n(rst_main_ni),
  .ip_clk_en(intraip_s2p_i.main_ip_clk_en),
  .sw_clk_en(1'b1),
  .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True),
  .gated_clk(clocks_o.clk_main_infra)
);

bind clkmgr_part_primary clkmgr_gated_clock_sva_if clkmgr_main_secure_root_sva_if (
  .clk(clocks_o.clk_main_powerup),
  .rst_n(rst_main_ni),
  .ip_clk_en(intraip_s2p_i.main_ip_clk_en),
  .sw_clk_en(1'b1),
  .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True),
  .gated_clk(clocks_o.clk_main_secure)
);

bind clkmgr_part_primary clkmgr_gated_clock_sva_if clkmgr_usb_infra_root_sva_if (
  .clk(clocks_o.clk_usb_powerup),
  .rst_n(rst_usb_ni),
  .ip_clk_en(intraip_s2p_i.usb_ip_clk_en),
  .sw_clk_en(1'b1),
  .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True),
  .gated_clk(clocks_o.clk_usb_infra)
);

bind clkmgr_part_primary clkmgr_extclk_sva_if clkmgr_extclk_sva_if (
  .clk_i,
  .rst_ni,
  .extclk_ctrl_sel(extclk_ctrl_sel),
  .extclk_ctrl_hi_speed_sel(extclk_ctrl_hi_speed_sel),
  .lc_hw_debug_en_i,
  .lc_clk_byp_req_i,
  .io_clk_byp_req_o,
  .all_clk_byp_req_o,
  .hi_speed_sel_o
);

bind clkmgr_part_primary clkmgr_div_sva_if #(
  .DIV(4)
) clkmgr_div4_sva_if (
  .clk(clocks_o.clk_io_powerup),
  .rst_n(rst_ni),
  .maybe_divided_clk(clocks_o.clk_io_div4_powerup),
  .div_step_down_req_i(div_step_down_req_i == prim_mubi_pkg::MuBi4True),
  .scanmode(intraip_s2p_i.scanmode == prim_mubi_pkg::MuBi4True)
);

bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_io_div4_infra (
  .clk(clk_io_div4),
  .rst_n(rst_io_div4_ni),
  .ip_clk_en(clk_io_div4_en),
  .sw_clk_en(1'b1),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.io_div4_infra == prim_mubi_pkg::MuBi4True)
);

bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_io_div4_secure (
  .clk(clk_io_div4),
  .rst_n(rst_io_div4_ni),
  .ip_clk_en(clk_io_div4_en),
  .sw_clk_en(1'b1),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.io_div4_secure == prim_mubi_pkg::MuBi4True)
);

bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_io_div4_timers (
  .clk(clk_io_div4),
  .rst_n(rst_io_div4_ni),
  .ip_clk_en(clk_io_div4_en),
  .sw_clk_en(1'b1),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.io_div4_timers == prim_mubi_pkg::MuBi4True)
);

bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_io_infra (
  .clk(clk_io),
  .rst_n(rst_io_ni),
  .ip_clk_en(clk_io_en),
  .sw_clk_en(1'b1),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.io_infra == prim_mubi_pkg::MuBi4True)
);

bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_main_infra (
  .clk(clk_main),
  .rst_n(rst_main_ni),
  .ip_clk_en(clk_main_en),
  .sw_clk_en(1'b1),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.main_infra == prim_mubi_pkg::MuBi4True)
);

bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_main_secure (
  .clk(clk_main),
  .rst_n(rst_main_ni),
  .ip_clk_en(clk_main_en),
  .sw_clk_en(1'b1),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.main_secure == prim_mubi_pkg::MuBi4True)
);

bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_usb_infra (
  .clk(clk_usb),
  .rst_n(rst_usb_ni),
  .ip_clk_en(clk_usb_en),
  .sw_clk_en(1'b1),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.usb_infra == prim_mubi_pkg::MuBi4True)
);

bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_io_div4_peri (
  .clk(clk_io_div4),
  .rst_n(rst_io_div4_ni),
  .ip_clk_en(clk_io_div4_en),
  .sw_clk_en(clk_io_div4_peri_sw_en),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.io_div4_peri == prim_mubi_pkg::MuBi4True)
);

bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_io_peri (
  .clk(clk_io),
  .rst_n(rst_io_ni),
  .ip_clk_en(clk_io_en),
  .sw_clk_en(clk_io_peri_sw_en),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.io_peri == prim_mubi_pkg::MuBi4True)
);

bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_usb_peri (
  .clk(clk_usb),
  .rst_n(rst_usb_ni),
  .ip_clk_en(clk_usb_en),
  .sw_clk_en(clk_usb_peri_sw_en),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.usb_peri == prim_mubi_pkg::MuBi4True)
);

bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_io_spi_host1 (
  .clk(clk_io),
  .rst_n(rst_io_ni),
  .ip_clk_en(clk_io_en),
  .sw_clk_en(clk_io_spi_host1_sw_en),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.io_spi_host1 == prim_mubi_pkg::MuBi4True)
);

bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_main_aes (
  .clk(clk_main_i),
  .rst_n(rst_main_ni),
  .ip_clk_en(clk_main_en),
  .sw_clk_en(u_clk_main_aes_trans.sw_hint_synced || !u_clk_main_aes_trans.idle_valid),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.main_aes == prim_mubi_pkg::MuBi4True)
);

bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_main_hmac (
  .clk(clk_main_i),
  .rst_n(rst_main_ni),
  .ip_clk_en(clk_main_en),
  .sw_clk_en(u_clk_main_hmac_trans.sw_hint_synced || !u_clk_main_hmac_trans.idle_valid),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.main_hmac == prim_mubi_pkg::MuBi4True)
);

bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_main_kmac (
  .clk(clk_main_i),
  .rst_n(rst_main_ni),
  .ip_clk_en(clk_main_en),
  .sw_clk_en(u_clk_main_kmac_trans.sw_hint_synced || !u_clk_main_kmac_trans.idle_valid),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.main_kmac == prim_mubi_pkg::MuBi4True)
);

bind clkmgr_part_primary clkmgr_cg_en_sva_if clkmgr_cg_main_otbn (
  .clk(clk_main_i),
  .rst_n(rst_main_ni),
  .ip_clk_en(clk_main_en),
  .sw_clk_en(u_clk_main_otbn_trans.sw_hint_synced || !u_clk_main_otbn_trans.idle_valid),
  .scanmode(prim_mubi_pkg::MuBi4False),
  .cg_en(cg_en_o.main_otbn == prim_mubi_pkg::MuBi4True)
);
