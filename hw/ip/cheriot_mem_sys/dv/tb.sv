// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
module tb;
  // dep packages
  import uvm_pkg::*;
  import dv_utils_pkg::*;
  import cheriot_mem_sys_env_pkg::*;
  import cheriot_mem_sys_test_pkg::*;

  // macro includes
  `include "uvm_macros.svh"
  `include "dv_macros.svh"

  wire                          clk, rst_n, rst_shadowed_n;
  wire [NUM_MAX_INTERRUPTS-1:0] interrupts;
  wire tlul_pkg::tl_h2d_t       tl_h2d;
  wire tlul_pkg::tl_d2h_t       tl_d2h;

  // interfaces
  clk_rst_if clk_rst_if(.clk(clk), .rst_n(rst_n));
  rst_shadowed_if rst_shad_if(.rst_n(rst_n), .rst_shadowed_n(rst_shadowed_n));
  tl_if tl_if (
    .clk  (clk),
    .rst_n(rst_n),
    .h2d  (tl_h2d),
    .d2h  (tl_d2h)
  );
  pins_if #(NUM_MAX_INTERRUPTS) intr_if(.pins(interrupts));

  `DV_ALERT_IF_CONNECT()

  // dut
  cheriot_mem_sys dut (
    .clk_i                (clk      ),
    .rst_ni               (rst_n    ),
    .rst_shadowed_ni      (rst_shadowed_n),

    // Scan mode off
    .scanmode_i           (prim_mubi_pkg::MuBi4False),
    .scan_rst_ni          (1'b1),

    // Bus interface (device) for CSRs
    .regs_tl_d_i          (tl_h2d),
    .regs_tl_d_o          (tl_d2h),

    // Interrupts
    .intr_tbre_done_o     (interrupts[0]),

    // Alerts
    .alert_rx_i           (alert_rx ),
    .alert_tx_o           (alert_tx ),

    // Execution mode
    .cheriot_ena_i        (prim_mubi_pkg::MuBi4False),
    .cheriot_ena_shadow_i (prim_mubi_pkg::MuBi4False),
    .cheriot_ena_cmp_i    (prim_mubi_pkg::MuBi4False),

    // Core data port with its capability tag sideband
    .cored_tl_d_i         (tlul_pkg::TL_H2D_DEFAULT),
    .cored_tag_h2d_i      (prim_mubi_pkg::MuBi4False),
    .cored_tl_d_o         (),
    .cored_tag_d2h_o      (),

    // Core revocation bitmap port
    .corerevbm_tl_i       (tlul_pkg::TL_H2D_DEFAULT),
    .corerevbm_tl_o       (),

    // System revocation bitmap window
    .revbm_tl_d_i         (tlul_pkg::TL_H2D_DEFAULT),
    .revbm_tl_d_o         (),

    // Host port towards the interconnect
    .cored_tl_h_o         (),
    .cored_tl_h_i         (tlul_pkg::TL_D2H_DEFAULT),
    // The revocation engine is not exercised in this environment yet
    .tbre_tl_h_o          (),
    .tbre_tl_h_i          (tlul_pkg::TL_D2H_DEFAULT),

    // Host port towards the meta SRAM
    .meta_sram_tl_o       (),
    .meta_sram_tl_i       (tlul_pkg::TL_D2H_DEFAULT)
  );

  initial begin
    // drive clk and rst_n from clk_if
    clk_rst_if.set_active();
    uvm_config_db#(virtual clk_rst_if)::set(null, "*.env", "clk_rst_vif", clk_rst_if);
    uvm_config_db#(virtual rst_shadowed_if)::set(null, "*.env", "rst_shadowed_vif", rst_shad_if);
    uvm_config_db#(virtual tl_if)::set(null, "*.env.m_tl_agent*", "vif", tl_if);
    uvm_config_db#(intr_vif)::set(null, "*.env", "intr_vif", intr_if);
    $timeformat(-12, 0, " ps", 12);
    run_test();
  end

endmodule
