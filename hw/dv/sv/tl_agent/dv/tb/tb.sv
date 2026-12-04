// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
module tb;
  // dep packages
  import uvm_pkg::*;
  import dv_utils_pkg::*;
  import tl_agent_pkg::*;
  import tl_agent_env_pkg::*;
  import tl_agent_test_pkg::*;
  import tlul_pkg::tl_h2d_t, tlul_pkg::tl_d2h_t;

  // macro includes
  `include "uvm_macros.svh"
  `include "dv_macros.svh"

  wire          clk, rst_n;
  wire tl_h2d_t h2d;
  wire tl_d2h_t d2h;

  clk_rst_if clk_rst_if(.clk, .rst_n);
  tl_if tl_host_if(.clk, .rst_n, .h2d, .d2h);
  tl_if tl_device_if(.clk, .rst_n, .h2d, .d2h);

  initial begin
    // drive clk and rst_n from clk_if
    clk_rst_if.set_active();
    uvm_config_db#(virtual clk_rst_if)::set(null, "*.env*", "clk_rst_vif", clk_rst_if);
    uvm_config_db#(virtual tl_if)::set(null, "*.env.host_agent*", "vif", tl_host_if);
    uvm_config_db#(virtual tl_if)::set(null, "*.env.device_agent*", "vif", tl_device_if);
    $timeformat(-12, 0, " ps", 12);
    run_test();
  end

endmodule
