// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
module tb;
  // Dep packages
  import uvm_pkg::*;
  import dv_utils_pkg::*;
  import ${module_instance_name}_env_pkg::*;
  import ${module_instance_name}_test_pkg::*;

  // Macro includes
  `include "uvm_macros.svh"
  `include "dv_macros.svh"

  wire                          clk;
  wire                          rst_n;
  wire [NUM_MAX_INTERRUPTS-1:0] interrupts;
  wire                          rst_shadowed_n;
  wire                          intr_deny_cnt_reached;

  wire tlul_pkg::tl_h2d_t       csr_tl_h2d, unfilt_tl_h2d, filt_tl_h2d;
  wire tlul_pkg::tl_d2h_t       csr_tl_d2h, unfilt_tl_d2h, filt_tl_d2h;

  // Interfaces
  pins_if #(NUM_MAX_INTERRUPTS) intr_if (interrupts);
  clk_rst_if                clk_rst_if    (.clk(clk), .rst_n(rst_n));
  rst_shadowed_if           rst_shad_if   (.rst_n(rst_n), .rst_shadowed_n(rst_shadowed_n));
  tl_if csr_tl_if (
    .clk  (clk),
    .rst_n(rst_n),
    .h2d  (csr_tl_h2d),
    .d2h  (csr_tl_d2h)
  );
  tl_if unfilt_tl_if (
    .clk  (clk),
    .rst_n(rst_n),
    .h2d  (unfilt_tl_h2d),
    .d2h  (unfilt_tl_d2h)
  );
  tl_if filt_tl_if (
    .clk  (clk),
    .rst_n(rst_n),
    .h2d  (filt_tl_h2d),
    .d2h  (filt_tl_d2h)
  );
  ${module_instance_name}_misc_io_if misc_if       ();

  `DV_ALERT_IF_CONNECT()

  // DUT
  ${module_instance_name} dut (
    .clk_i                    (clk                          ),
    .rst_ni                   (rst_n                        ),
    .rst_shadowed_ni          (rst_shadowed_n               ),
    // Alerts
    .alert_rx_i               (alert_rx                     ),
    .alert_tx_o               (alert_tx                     ),
    // RACL interface
    .racl_policies_i          (misc_if.racl_policies        ),
    .racl_error_o             (misc_if.racl_error           ),
    // Access range check interrupts
    .intr_deny_cnt_reached_o  (intr_deny_cnt_reached        ),
    // Bus interface
    .tl_i                     (csr_tl_h2d                   ),
    .tl_o                     (csr_tl_d2h                   ),
    // Inter module signals
    .range_check_overwrite_i  (misc_if.range_check_overwrite),
    // Incoming TLUL interface
    .ctn_tl_h2d_i             (unfilt_tl_h2d                ),
    .ctn_tl_d2h_o             (unfilt_tl_d2h                ),
    // Filtered outgoing TLUL interface to the target if request is not squashed
    .ctn_filtered_tl_h2d_o    (filt_tl_h2d                  ),
    .ctn_filtered_tl_d2h_i    (filt_tl_d2h                  )
  );

  assign interrupts[DenyCntReached] = intr_deny_cnt_reached;

  initial begin
    clk_rst_if.set_active();
    uvm_config_db#(virtual clk_rst_if)::set(null, "*.env", "clk_rst_vif", clk_rst_if);
    uvm_config_db#(virtual rst_shadowed_if)::set(null, "*.env", "rst_shadowed_vif", rst_shad_if);
    uvm_config_db#(intr_vif)::set(null, "*.env", "intr_vif", intr_if);
    uvm_config_db#(virtual tl_if)::set(null, "*.env.m_tl_agent*", "vif", csr_tl_if);
    uvm_config_db#(virtual tl_if)::set(null, "*.env.tl_unfilt_agt*", "vif", unfilt_tl_if);
    uvm_config_db#(virtual tl_if)::set(null, "*.env.tl_filt_agt*", "vif", filt_tl_if);
    uvm_config_db#(misc_vif_t)::set(null, "*.env", "misc_vif", misc_if);
    $timeformat(-12, 0, " ps", 12);
    run_test();
  end

endmodule
