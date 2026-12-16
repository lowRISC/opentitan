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
//
// The divider exists twice, with separate divider values, counters and clock gates.
// Only the first copy drives clk_o.
// Each copy also has a counter on its gated clock, and the two counters must always match.
// A skipped or an additional cycle in one of the copies causes a lasting mismatch.
//
// Both copies follow div_i, so the cycle counters do not detect a fault on div_i.
// The multibit encoding covers this case.
// The copies ignore invalid values, and an invalid value that lasts causes an error.

module clkmgr_sw_div
  import prim_mubi_pkg::mubi4_t;
  import prim_mubi_pkg::mubi4_test_true_strict;
  import prim_mubi_pkg::mubi4_test_false_strict;
(
  // The undivided clock.
  input clk_i,
  // This must be a root (POR) reset. It resets the dividers.
  // Any other reset could change the gate enable asynchronously while the clock is running.
  input rst_ni,
  // This is the reset of the registers. It resets the cycle counters and the errors.
  // A reset of the chip therefore clears the errors.
  input rst_chk_ni,

  input mubi4_t scanmode_i,

  // Divider value. This input may be asynchronous to clk_i.
  // All four bits must come directly from flops.
  input mubi4_t div_i,

  output logic clk_o,

  // These errors are on clk_i. They stay set until rst_chk_ni.
  // The two copies of the divider did not generate the same number of cycles.
  output logic cycle_err_o,
  // The divider value was invalid for more than MaxInvalidCycles cycles.
  output logic value_err_o
);

  localparam int unsigned NumCopies = 2;
  localparam int unsigned CycleCntWidth = 4;

  // The bits of div_i can pass the synchronizer in different cycles.
  // The value is then invalid for a short time, and this is not an error.
  localparam int unsigned MaxInvalidCycles = 4;
  localparam int unsigned InvalidCntWidth = prim_util_pkg::vbits(MaxInvalidCycles + 1);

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

  // There is a single synchronizer, so that both copies of the divider always switch together.
  // The stability check must stay off.
  // It would output the reset value for an unstable input, which selects the undivided clock.
  mubi4_t [NumCopies:0] div_sync;
  prim_mubi4_sync #(
    .NumCopies(NumCopies + 1),
    .AsyncOn(1),
    .StabilityCheck(0),
    .ResetValue(prim_mubi_pkg::MuBi4False)
  ) u_div_sync (
    .clk_i,
    .rst_ni,
    .mubi_i(div_i),
    .mubi_o(div_sync)
  );

  ////////////////////////
  // Duplicated divider //
  ////////////////////////

  logic [NumCopies-1:0] clk_div;
  logic [NumCopies-1:0][CycleCntWidth-1:0] cycle_cnt;

  for (genvar k = 0; k < NumCopies; k++) begin : gen_copies
    // An invalid value does not change the divider.
    logic div_d, div_q;
    always_comb begin
      div_d = div_q;
      if (mubi4_test_true_strict(div_sync[k])) begin
        div_d = 1'b1;
      end else if (mubi4_test_false_strict(div_sync[k])) begin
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
      .clk_o(clk_div[k])
    );

    logic clk_cycle_cnt;
    assign clk_cycle_cnt = clk_div[k];

    logic [CycleCntWidth-1:0] cycle_cnt_q;
    always_ff @(posedge clk_cycle_cnt or negedge rst_chk_ni) begin
      if (!rst_chk_ni) begin
        cycle_cnt_q <= '0;
      end else begin
        cycle_cnt_q <= cycle_cnt_q + 1'b1;
      end
    end
    assign cycle_cnt[k] = cycle_cnt_q;
  end

  assign clk_o = clk_div[0];

  ////////////
  // Checks //
  ////////////

  // The comparison runs on the undivided clock, so it also works if a gate is stuck.
  logic cycle_err_q;
  always_ff @(posedge clk_i or negedge rst_chk_ni) begin
    if (!rst_chk_ni) begin
      cycle_err_q <= 1'b0;
    end else if (cycle_cnt[0] != cycle_cnt[1]) begin
      cycle_err_q <= 1'b1;
    end
  end
  assign cycle_err_o = cycle_err_q;

  logic div_invalid;
  assign div_invalid = !mubi4_test_true_strict(div_sync[NumCopies]) &&
                       !mubi4_test_false_strict(div_sync[NumCopies]);

  logic [InvalidCntWidth-1:0] invalid_cnt_q;
  logic value_err_q;
  always_ff @(posedge clk_i or negedge rst_chk_ni) begin
    if (!rst_chk_ni) begin
      invalid_cnt_q <= '0;
      value_err_q   <= 1'b0;
    end else if (!div_invalid) begin
      invalid_cnt_q <= '0;
    end else if (invalid_cnt_q == InvalidCntWidth'(MaxInvalidCycles)) begin
      value_err_q   <= 1'b1;
    end else begin
      invalid_cnt_q <= invalid_cnt_q + 1'b1;
    end
  end
  assign value_err_o = value_err_q;

endmodule // clkmgr_sw_div
