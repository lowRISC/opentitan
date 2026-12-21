// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

module cheriot_mem_sys_core_if_test;
  import cheriot_mem_sys_core_agent_pkg::*;

  bit clk, rst_n;
  always #5 clk = ~clk;

  cheriot_mem_sys_core_if port(clk, rst_n);
  cheriot_mem_sys_core_item req;

  initial begin
    req = new("req");
    if (req.lanes(3, 0) != 4'b1000 || req.lanes(2, 1) != 4'b1100 ||
        req.lanes(0, 2) != 4'b1111) $fatal(1, "Unexpected byte lanes");

    port.d2h = '0;
    port.tag_d2h = 0;
    @(negedge clk);
    rst_n = 1;
    port.h2d.a_valid = 1;
    port.h2d.d_ready = 1;
    port.tag_h2d = 1;
    @(negedge clk);
    if (port.outstanding != 0) $fatal(1, "Counted a stalled request");
    port.d2h.a_ready = 1;
    @(negedge clk);
    if (port.outstanding != 1) $fatal(1, "Did not count the accepted request");
    port.h2d.a_valid = 0;
    port.d2h.d_valid = 1;
    @(negedge clk);
    if (port.outstanding != 0) $fatal(1, "Did not count the response");
    $display("Tagged port and byte lanes passed");
    $finish;
  end
endmodule
