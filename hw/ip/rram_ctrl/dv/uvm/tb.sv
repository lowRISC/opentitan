// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
module tb;
  // Dep packages
  import uvm_pkg::*;
  import dv_utils_pkg::*;
  import rram_ctrl_env_pkg::*;
  import rram_ctrl_test_pkg::*;

  // Macro includes
  `include "uvm_macros.svh"
  `include "dv_macros.svh"
  `include "rram_ctrl_bkdr_util_hier.svh"

  `define RRAM_DATA_MEM_HIER tb.u_rram_macro.`RRAM_DATA_MEM_PATH
  `define RRAM_INFO_MEM_HIER tb.u_rram_macro.`RRAM_INFO_MEM_PATH

  wire                          clk;
  wire                          rst_n;
  wire                          clk_otp;
  wire                          rst_otp_n;
  wire [NUM_MAX_INTERRUPTS-1:0] interrupts;
  wire                          rram_test_analog;

  // Interfaces
  clk_rst_if                    clk_rst_if    (.clk(clk),     .rst_n(rst_n));
  clk_rst_if                    otp_clk_rst_if(.clk(clk_otp), .rst_n(rst_otp_n));
  tl_if                         tl_core_if    (.clk(clk),     .rst_n(rst_n));
  tl_if                         tl_host_if    (.clk(clk),     .rst_n(rst_n));
  tl_if                         tl_prim_if    (.clk(clk),     .rst_n(rst_n));
  nvm_otp_key_if                otp_key_if    (.clk_i(clk_otp), .rst_ni(rst_otp_n));
  pins_if #(NUM_MAX_INTERRUPTS) intr_if       (interrupts);

  rram_ctrl_pkg::rram_macro_req_t rram_req;
  rram_ctrl_pkg::rram_macro_rsp_t rram_rsp;

  // Like the AST, keep the RRAM powered down at power-up and release it during the first reset.
  // The RRAM is then powered up before the first reset release.
  logic rram_power_down_h;
  initial begin
    rram_power_down_h = 1'b1;
    wait (!rst_n);
    rram_power_down_h = 1'b0;
  end

  otp_ctrl_macro_pkg::otp_ctrl_macro_req_t otp_macro_req;
  otp_ctrl_macro_pkg::otp_ctrl_macro_rsp_t otp_macro_rsp;

  // Not driven by anything real yet - the DUT never sees a macro response.
  assign otp_macro_req = '{valid: 1'b0, cmd: otp_ctrl_macro_pkg::Init, default: '0};

  `DV_ALERT_IF_CONNECT()

  // Write/read FIFO depths, mirroring rram_ctrl's WrFifoDepth/RdFifoDepth RTL parameters.
  // Passed to the environment below via uvm_config_db.
  localparam int unsigned WrFifoDepth = 4;
  localparam int unsigned RdFifoDepth = 16;

  // DUT
  rram_ctrl #(
    .WrFifoDepth(WrFifoDepth),
    .RdFifoDepth(RdFifoDepth)
  ) dut (
    // main clock
    .clk_i (clk),
    .rst_ni(rst_n),
    // clocks for connections to otp_ctrl
    .clk_otp_i (clk_otp),
    .rst_otp_ni(rst_otp_n),

    // various tlul interfaces
    .core_tl_i(tl_core_if.h2d),
    .core_tl_o(tl_core_if.d2h),
    .host_tl_i(tl_host_if.h2d),
    .host_tl_o(tl_host_if.d2h),

    // otp interface
    .otp_macro_i(otp_macro_req),
    .otp_macro_o(otp_macro_rsp),
    .otp_key_i  (otp_key_if.rsp),
    .otp_key_o  (otp_key_if.req),

    // various life cycle decode signals - fixed, not exercised by any test yet
    .lc_creator_seed_sw_rw_en_i(lc_ctrl_pkg::On),
    .lc_owner_seed_sw_rw_en_i  (lc_ctrl_pkg::On),
    .lc_iso_part_sw_rd_en_i    (lc_ctrl_pkg::On),
    .lc_iso_part_sw_wr_en_i    (lc_ctrl_pkg::On),
    .lc_seed_hw_rd_en_i        (lc_ctrl_pkg::Off),
    .lc_escalate_en_i          (lc_ctrl_pkg::Off),

    // life cycle rma handling - fixed, not exercised by any test yet
    .rma_req_i (lc_ctrl_pkg::Off),
    .rma_seed_i(lc_ctrl_pkg::LC_NVM_RMA_SEED_DEFAULT),
    .rma_ack_o (),

    // seeds for keymgr_dpe
    .keymgr_creator_seed_o(),
    .keymgr_owner_seed_o(),

    // power manager indication
    .pwrmgr_o(),

    // alerts and interrupts
    .intr_wr_empty_o (interrupts[WrEmpty]),
    .intr_wr_lvl_o   (interrupts[WrLvl]),
    .intr_rd_full_o  (interrupts[RdFull]),
    .intr_rd_lvl_o   (interrupts[RdLvl]),
    .intr_op_done_o  (interrupts[OpDone]),
    .intr_corr1_err_o(interrupts[Corr1Err]),
    .intr_corr2_err_o(interrupts[Corr2Err]),
    .alert_rx_i      (alert_rx),
    .alert_tx_o      (alert_tx),

    .rram_macro_o(rram_req),
    .rram_macro_i(rram_rsp)
  );

  rram_macro #(
    .TotalDataPages(rram_ctrl_pkg::TotalDataPages),
    .DataWidth(rram_ctrl_pkg::DataWidth),
    .WordsPerPage(rram_ctrl_pkg::WordsPerPage),
    .TotalInfoPages(rram_ctrl_pkg::TotalInfoPages),
    .MaxWrWords(rram_ctrl_pkg::MaxWrWords)
  ) u_rram_macro (
    .clk_i               (clk),
    .rst_ni              (rst_n),
    .rram_macro_i        (rram_req),
    .rram_macro_o        (rram_rsp),
    .jtag_i              (jtag_pkg::JTAG_REQ_DEFAULT),
    .jtag_o              (),
    .lc_nvm_debug_en_i   (lc_ctrl_pkg::Off),
    .scanmode_i          (prim_mubi_pkg::MuBi4False),
    .scan_en_i           (1'b0),
    .scan_rst_ni         (1'b0),
    .rram_test_analog_io (rram_test_analog),
    .rram_power_down_h_i (rram_power_down_h),
    .rram_disable_i      (1'b0),
    .prim_tl_i           (tl_prim_if.h2d),
    .prim_tl_o           (tl_prim_if.d2h),
    .obs_ctrl_i          ('0),
    .rram_obs_o          ()
  );

  // TODO(#31287): connect to something meaningful
  assign (pull1, pull0) rram_test_analog = 1'b0;

  initial begin
    import rram_ctrl_bkdr_util_pkg::rram_ctrl_bkdr_util;

    // Array paths and sizes of the mapped rram_macro.
    static rram_ctrl_bkdr_util data_bkdr_util;
    static string data_bkdr_path = `DV_STRINGIFY(`RRAM_DATA_MEM_HIER);
    static int unsigned data_nwords = $size(`RRAM_DATA_MEM_HIER);
    static int unsigned data_nbits = $bits(`RRAM_DATA_MEM_HIER);

    static rram_ctrl_bkdr_util info_bkdr_util;
    static string info_bkdr_path = `DV_STRINGIFY(`RRAM_INFO_MEM_HIER);
    static int unsigned info_nwords = $size(`RRAM_INFO_MEM_HIER);
    static int unsigned info_nbits = $bits(`RRAM_INFO_MEM_HIER);

    data_bkdr_util = new("data_bkdr_util", data_bkdr_path, data_nwords, data_nbits,
                         mem_bkdr_util_pkg::ErrDetectionNone);
    info_bkdr_util = new("info_bkdr_util", info_bkdr_path, info_nwords, info_nbits,
                         mem_bkdr_util_pkg::ErrDetectionNone);

    otp_clk_rst_if.set_freq_mhz(OTP_CLK_FREQ_MHZ);
    clk_rst_if.set_active();
    otp_clk_rst_if.set_active();
    uvm_config_db#(virtual clk_rst_if)::set(null, "*.env", "clk_rst_vif", clk_rst_if);
    uvm_config_db#(virtual clk_rst_if)::set(null, "*.env", "otp_clk_rst_vif", otp_clk_rst_if);
    uvm_config_db#(virtual clk_rst_if)::set(
      null, "*.env", "clk_rst_vif_rram_ctrl_host_reg_block", clk_rst_if);
    uvm_config_db#(virtual clk_rst_if)::set(
      null, "*.env", "clk_rst_vif_rram_macro_prim_reg_block", clk_rst_if);
    uvm_config_db#(intr_vif)::set(null, "*.env", "intr_vif", intr_if);
    uvm_config_db#(virtual tl_if)::set(null, "*.env.m_tl_agent_*_core*", "vif", tl_core_if);
    uvm_config_db#(virtual tl_if)::set(null, "*.env.m_tl_agent_*_host*", "vif", tl_host_if);
    uvm_config_db#(virtual tl_if)::set(null, "*.env.m_tl_agent_*_prim*", "vif", tl_prim_if);
    uvm_config_db#(virtual nvm_otp_key_if)::set(null, "*.env", "otp_key_vif", otp_key_if);

    uvm_config_db#(rram_ctrl_bkdr_util)::set(null, "*.env", "data_bkdr_util", data_bkdr_util);
    uvm_config_db#(rram_ctrl_bkdr_util)::set(null, "*.env", "info_bkdr_util", info_bkdr_util);

    uvm_config_db#(int unsigned)::set(null, "*.env", "WrFifoDepth", WrFifoDepth);
    uvm_config_db#(int unsigned)::set(null, "*.env", "RdFifoDepth", RdFifoDepth);
    $timeformat(-12, 0, " ps", 12);
    run_test();
  end

  `undef RRAM_DATA_MEM_HIER
  `undef RRAM_INFO_MEM_HIER

endmodule : tb
