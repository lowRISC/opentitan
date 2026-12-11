// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// The core's side of the memory subsystem: the core data port (TL-UL), the capability tag that
// travels with each request and each response, and the execution mode.
interface cheriot_mem_sys_core_if (input logic clk, input logic rst_n);

  tlul_pkg::tl_h2d_t     h2d;          // cored_tl_d_i
  tlul_pkg::tl_d2h_t     d2h;          // cored_tl_d_o
  logic                  tag_h2d;      // cored_tag_h2d_i: store tag, or capability-load hint
  logic                  tag_d2h;      // cored_tag_d2h_o: tag of a load's response
  prim_mubi_pkg::mubi4_t cheriot_ena;  // cheriot_ena_i

  prim_mubi_pkg::mubi4_t cheriot_ena_cmp = prim_mubi_pkg::MuBi4True;

  // The sequences control these protocol assertions during injected faults.
  bit wtrc_assert_en = 1'b1;
  bit shadow_assert_en = 1'b1;

  // Requests taken and not answered yet, counted from this port's handshakes.
  int unsigned outstanding;
  wire a_fire = h2d.a_valid && d2h.a_ready;
  wire d_fire = d2h.d_valid && h2d.d_ready;
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) outstanding <= 0;
    else case ({a_fire, d_fire})
      2'b10: outstanding <= outstanding + 1;
      2'b01: outstanding <= outstanding - 1;
      default: ;
    endcase
  end

  // The bench drives the request and tag. Check that its tag holds while the request waits.
  CoreTagStable_BenchAssumption_A: assert property (@(posedge clk) disable iff (!rst_n)
      h2d.a_valid && !d2h.a_ready |=> $stable(tag_h2d))
    else $error("CoreTagStable_BenchAssumption_A: request tag changed under backpressure");
  CoreResponseTagKnown_A: assert property (@(posedge clk) disable iff (!rst_n)
      d2h.d_valid |-> !$isunknown(tag_d2h))
    else $error("CoreResponseTagKnown_A: response tag is unknown");
  CoreModeKnown_A: assert property (@(posedge clk) !$isunknown(cheriot_ena))
    else $error("CoreModeKnown_A: execution mode is unknown");

  // The documents do not say what happens when cheriot_ena_i changes while an access is in
  // flight, so the bench never does it. This checks the stimulus, not the subsystem: the mode
  // holds from a request's presentation until the last response.
  CoreModeStable_BenchAssumption_A: assert property (@(posedge clk) disable iff (!rst_n)
      h2d.a_valid || outstanding != 0 |=> $stable(cheriot_ena))
    else $error("CoreModeStable_BenchAssumption_A: the stimulus changed the mode mid-access");

  // Show that the assertions above were exercised.
  CoreTagStall_C: cover property (@(posedge clk) disable iff (!rst_n)
      h2d.a_valid && !d2h.a_ready ##1 h2d.a_valid && d2h.a_ready);
  CoreResponse_C: cover property (@(posedge clk) disable iff (!rst_n) d2h.d_valid);
  CoreOutstanding_C: cover property (@(posedge clk) disable iff (!rst_n) outstanding != 0);

  clocking host_cb @(posedge clk);
    output h2d;
    output tag_h2d;
    input  d2h;
    input  tag_d2h;
  endclocking

  clocking mon_cb @(posedge clk);
    input h2d;
    input d2h;
    input tag_h2d;
    input tag_d2h;
    input cheriot_ena;
  endclocking

  initial begin
    h2d         = '0;
    tag_h2d     = 1'b0;
    cheriot_ena = prim_mubi_pkg::MuBi4False;
  end

endinterface
