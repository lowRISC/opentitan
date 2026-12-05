// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
module tb;
  // dep packages
  import uvm_pkg::*;
  import dv_utils_pkg::*;
  import ${module_instance_name}_env_pkg::*;
  import ${module_instance_name}_test_pkg::*;
  import pwm_monitor_pkg::*;

  // macro includes
  `include "uvm_macros.svh"
  `include "dv_macros.svh"
  `include "prim_assert.sv"

  // Core logic within the DUT.
  `define DUT_CORE dut.u_pwm_core

  localparam PWM_NUM_CHANNELS = ${module_instance_name}_reg_pkg::NOutputs;

  wire clk;
  wire rst_n;
  wire clk_core;
  wire rst_core_n;
  wire [PWM_NUM_CHANNELS-1:0] cio_pwm;
  wire [PWM_NUM_CHANNELS-1:0] cio_pwm_en;

  wire tlul_pkg::tl_h2d_t tl_h2d;
  wire tlul_pkg::tl_d2h_t tl_d2h;

  // interfaces
  clk_rst_if clk_rst_if(.clk(clk), .rst_n(rst_n));
  clk_rst_if clk_rst_core_if(.clk(clk_core), .rst_n(rst_core_n));
  tl_if tl_if (
    .clk  (clk),
    .rst_n(rst_n),
    .h2d  (tl_h2d),
    .d2h  (tl_d2h)
  );

  `DV_ALERT_IF_CONNECT()

  // dut
  ${module_instance_name} dut (
    .clk_i         (clk),
    .rst_ni        (rst_n),

    .clk_core_i    (clk_core),
    .rst_core_ni   (rst_core_n),

    .tl_i          (tl_h2d),
    .tl_o          (tl_d2h),

    .alert_rx_i    (alert_rx),
    .alert_tx_o    (alert_tx),

    .cio_pwm_o     (cio_pwm),
    .cio_pwm_en_o  (cio_pwm_en)
  );

  `ASSERT(PwmEnTiedHigh_A, cio_pwm_en == '1, clk, rst_n)

  for (genvar n = 0; n < PWM_NUM_CHANNELS; n++) begin: gen_pwm_if_conn
    // Unfortunately we need to know when the internal phase counter starts because a channel
    // becoming enabled has an arbitrary phase relationship to the shared phase counter within the
    // core logic.
    pwm_if pwm_if(.clk(clk_core), .rst_n(rst_core_n), .start_cntr(`DUT_CORE.clr_phase_cntr),
                  .pwm(cio_pwm[n]));

    initial begin
      uvm_config_db#(virtual pwm_if)::set(null, $sformatf("*.env.m_pwm_monitor%0d*", n), "vif",
                                          pwm_if);
    end
  end

  initial begin
    // drive clk and rst_n from clk_if
    clk_rst_if.set_active();
    clk_rst_core_if.set_active();
    uvm_config_db#(virtual clk_rst_if)::set(null, "*.env", "clk_rst_vif", clk_rst_if);
    uvm_config_db#(virtual clk_rst_if)::set(null, "*.env", "clk_rst_core_vif", clk_rst_core_if);
    uvm_config_db#(virtual tl_if)::set(null, "*.env.m_tl_agent*", "vif", tl_if);
    $timeformat(-12, 0, " ps", 12);
    run_test();
  end

endmodule
