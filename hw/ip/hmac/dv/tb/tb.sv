// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
module tb;
  // dep packages
  import uvm_pkg::*;
  import dv_utils_pkg::*;
  import tl_agent_pkg::*;
  import hmac_env_pkg::*;
  import hmac_test_pkg::*;

  // macro includes
  `include "uvm_macros.svh"
  `include "dv_macros.svh"

  wire                          clk, rst_n;
  wire [NUM_MAX_INTERRUPTS-1:0] interrupts;
  wire tlul_pkg::tl_h2d_t       tl_h2d;
  wire tlul_pkg::tl_d2h_t       tl_d2h;

  wire intr_hmac_done;
  wire intr_fifo_empty;
  wire intr_hmac_err;

  // keymgr/hmac sideload wires
  keymgr_dpe_pkg::wide_hw_key_req_t hmac_sideload_key;

  // interfaces
  clk_rst_if clk_rst_if(.clk(clk), .rst_n(rst_n));
  pins_if #(NUM_MAX_INTERRUPTS) intr_if(.pins(interrupts));
  tl_if tl_if (
    .clk  (clk),
    .rst_n(rst_n),
    .h2d  (tl_h2d),
    .d2h  (tl_d2h)
  );
  hmac_if hmac_if(.clk_i(clk), .rst_ni(rst_n));

  key_sideload_if#(keymgr_dpe_pkg::wide_hw_key_req_t) sideload_if(
    .clk_i        (clk),
    .rst_ni       (rst_n),
    .sideload_key (hmac_sideload_key)
  );

  `DV_ALERT_IF_CONNECT()

  // dut
  hmac dut (
    .clk_i              ( clk            ),
    .rst_ni             ( rst_n          ),

    .tl_i               ( tl_h2d         ),
    .tl_o               ( tl_d2h         ),

    .alert_rx_i         ( alert_rx       ),
    .alert_tx_o         ( alert_tx       ),

    .keymgr_key_i       ( hmac_sideload_key),

    .intr_hmac_done_o   ( intr_hmac_done ),
    .intr_fifo_empty_o  ( intr_fifo_empty),
    .intr_hmac_err_o    ( intr_hmac_err  ),

    .idle_o             (hmac_if.idle)
  );

  assign interrupts[HmacDone]         = intr_hmac_done;
  assign interrupts[HmacMsgFifoEmpty] = intr_fifo_empty;
  assign interrupts[HmacErr]          = intr_hmac_err;

  initial begin
    // drive clk and rst_n from clk_if
    clk_rst_if.set_active();
    uvm_config_db#(virtual clk_rst_if)::set(null, "*.env", "clk_rst_vif", clk_rst_if);
    uvm_config_db#(intr_vif)::set(null, "*.env", "intr_vif", intr_if);
    uvm_config_db#(virtual tl_if)::set(null, "*.env.m_tl_agent*", "vif", tl_if);
    uvm_config_db#(virtual key_sideload_if#(keymgr_dpe_pkg::wide_hw_key_req_t))::set(
      null, "*.env.keymgr_sideload_agent*", "vif", sideload_if);
    uvm_config_db#(virtual hmac_if)::set(null, "*.env", "hmac_vif", hmac_if);
    $timeformat(-12, 0, " ps", 12);
    run_test();
  end

endmodule
