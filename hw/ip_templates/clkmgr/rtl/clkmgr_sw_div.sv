// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Software controlled divide-by-1 or divide-by-2 of a root clock
//
// The divider is a clock gate that a 1-bit counter enables when it matches the divider value.
// With div_i = MuBi4False the gate is always open.
// With div_i = MuBi4True the gate opens every second cycle.
// The output then has half the frequency and a duty cycle of 25%.

module clkmgr_sw_div
  import prim_mubi_pkg::mubi4_t;
  import prim_mubi_pkg::mubi4_test_true_strict;
  import prim_mubi_pkg::mubi4_test_false_strict;
(
  // The undivided clock.
  input clk_i,
  // This must be a root (POR) reset.
  // Any other reset could change the gate enable asynchronously while the clock is running.
  input rst_ni,

  input mubi4_t scanmode_i,

  // Divider value. This input may be asynchronous to clk_i.
  // All four bits must come directly from flops.
  input mubi4_t div_i,

  output logic clk_o
);

  // Declared as size 1 packed array to avoid FPV warning.
  mubi4_t [0:0] scanmode;
  prim_mubi4_sync #(
    .NumCopies(1),
    .AsyncOn(0) // clock/reset below is only used for SVAs.
  ) u_scanmode_sync (
    .clk_i,
    .rst_ni,
    .mubi_i(scanmode_i),
    .mubi_o(scanmode)
  );

  // The stability check must stay off.
  // It would output the reset value for an unstable input, which selects the undivided clock.
  mubi4_t [0:0] div_sync;
  prim_mubi4_sync #(
    .NumCopies(1),
    .AsyncOn(1),
    .StabilityCheck(0),
    .ResetValue(prim_mubi_pkg::MuBi4False)
  ) u_div_sync (
    .clk_i,
    .rst_ni,
    .mubi_i(div_i),
    .mubi_o(div_sync)
  );

  // An invalid value does not change the divider.
  logic div_d, div_q;
  always_comb begin
    div_d = div_q;
    if (mubi4_test_true_strict(div_sync[0])) begin
      div_d = 1'b1;
    end else if (mubi4_test_false_strict(div_sync[0])) begin
      div_d = 1'b0;
    end
  end

  // If the divider value changes from 1 to 0 while the counter is 1, the counter wraps.
  // The gate then skips a single cycle.
  logic cnt_d, cnt_q;
  logic clk_en;
  assign clk_en = (cnt_q == div_q);
  assign cnt_d = clk_en ? 1'b0 : cnt_q + 1'b1;

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      div_q <= 1'b0;
      cnt_q <= 1'b0;
    end else begin
      div_q <= div_d;
      cnt_q <= cnt_d;
    end
  end

  prim_clock_gating u_cg (
    .clk_i,
    .en_i(clk_en),
    .test_en_i(mubi4_test_true_strict(scanmode[0])),
    .clk_o
  );

endmodule // clkmgr_sw_div
