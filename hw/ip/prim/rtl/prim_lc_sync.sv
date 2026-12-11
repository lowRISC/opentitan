// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Double-synchronizer flop for life cycle control signals with additional
// output buffers and life-cycle specific assertions.
//
// Should be used exactly as recommended in the life cycle controller spec:
// https://opentitan.org/book/hw/ip/lc_ctrl/doc/interfaces.html#control-signal-propagation

`include "prim_assert.sv"

module prim_lc_sync #(
  // Number of separately buffered output signals.
  // The buffer cells have a don't touch constraint
  // on them such that synthesis tools won't collapse
  // all copies into one signal.
  parameter int NumCopies = 1,
  // This instantiates the synchronizer flops if set to 1.
  // In special cases where the receiver is in the same clock domain as the sender,
  // this can be set to 0. However, it is recommended to leave this at 1.
  parameter bit AsyncOn = 1,
  // 0: reset value is lc_ctrl_pkg::Off
  // 1: reset value is lc_ctrl_pkg::On
  parameter bit ResetValueIsOn = 0,
  // The bits are synchronized independently, so the output can be invalid for one cycle during a
  // transition.
  // If set to 1, a third flop stage is added and the output is lc_ctrl_pkg::Off while the last two
  // samples differ or the sampled value is invalid.
  // Only use this for signals where all values other than On are interpreted as Off.
  // It must not be used for ESCALATE_EN and HW_DEBUG_CLR, and it requires AsyncOn.
  parameter bit StabilityCheck = 0
) (
  input                                       clk_i,
  input                                       rst_ni,
  input  lc_ctrl_pkg::lc_tx_t                 lc_en_i,
  output lc_ctrl_pkg::lc_tx_t [NumCopies-1:0] lc_en_o
);

  localparam lc_ctrl_pkg::lc_tx_t LcResetValue = (ResetValueIsOn) ? lc_ctrl_pkg::On :
                                                                  lc_ctrl_pkg::Off;

  `ASSERT_INIT(NumCopiesMustBeGreaterZero_A, NumCopies > 0)
  `ASSERT_INIT(StabilityCheckNeedsAsyncOn_A, !StabilityCheck || AsyncOn)
  `ASSERT_INIT(StabilityCheckNeedsResetOff_A, !StabilityCheck || !ResetValueIsOn)

  logic [lc_ctrl_pkg::TxWidth-1:0] lc_en;
  if (AsyncOn) begin : gen_flops
    logic [lc_ctrl_pkg::TxWidth-1:0] lc_en_sync;
    prim_flop_2sync #(
      .Width(lc_ctrl_pkg::TxWidth),
      .ResetValue(lc_ctrl_pkg::TxWidth'(LcResetValue))
    ) u_prim_flop_2sync (
      .clk_i,
      .rst_ni,
      .d_i(lc_en_i),
      .q_o(lc_en_sync)
    );

    if (StabilityCheck) begin : gen_stable_chks
      logic [lc_ctrl_pkg::TxWidth-1:0] lc_en_q;
      prim_flop #(
        .Width(lc_ctrl_pkg::TxWidth),
        .ResetValue(lc_ctrl_pkg::TxWidth'(LcResetValue))
      ) u_prim_flop_3rd_stage (
        .clk_i,
        .rst_ni,
        .d_i(lc_en_sync),
        .q_o(lc_en_q)
      );

      logic unstable;
      assign unstable = (lc_en_sync != lc_en_q) ||
                        lc_ctrl_pkg::lc_tx_test_invalid(lc_ctrl_pkg::lc_tx_t'(lc_en_q));
      assign lc_en = unstable ? lc_ctrl_pkg::TxWidth'(lc_ctrl_pkg::Off) : lc_en_q;

`ifdef INC_ASSERT
      `ASSERT(OutputValid_A, lc_en_o inside {{NumCopies{lc_ctrl_pkg::On}},
                                             {NumCopies{lc_ctrl_pkg::Off}}})
      `ASSERT(OutputOffIfUnstable_A, unstable |-> lc_en_o == {NumCopies{lc_ctrl_pkg::Off}})
`endif
    end else begin : gen_no_stable_chks
      assign lc_en = lc_en_sync;
    end

// Note regarding SVA below:
//
// 1) Without the sampled rst_ni pre-condition, this may cause false assertion failures right after
// a reset release, since the "disable iff" condition with the rst_ni is sampled in the "observed"
// SV scheduler region after all assignments have been evaluated (see also LRM section 16.12, page
// 423). This is a simulation artifact due to reset synchronization in RTL, which releases rst_ni
// on the active clock edge. This causes the assertion to evaluate although the reset was actually
// 0 when entering this simulation cycle.
//
// 2) Similarly to 1) there can be sampling mismatches of the lc_en_i signal since that signal may
// originate from a different clock domain. I.e., in cases where the lc_en_i signal changes exactly
// at the same time that the clk_i signal rises, the SVA will not pick up that change in that clock
// cycle, whereas RTL will because SVAs sample values in the "preponed" region. To that end we make
// use of an RTL helper variable to sample the lc_en_i signal, hence ensuring that there are no
// sampling mismatches.
`ifdef INC_ASSERT
      lc_ctrl_pkg::lc_tx_t lc_en_in_sva_q;
      always_ff @(posedge clk_i) begin
        lc_en_in_sva_q <= lc_en_i;
      end
    if (StabilityCheck) begin : gen_stable_delay_sva
      // The output is Off or the input one cycle later than without the stability check.
      // The older value covers the extra delay of the CDC instrumentation.
      `ASSERT(OutputDelay_A,
              rst_ni |-> ##4 lc_en_o == {NumCopies{lc_ctrl_pkg::Off}} ||
                             lc_en_o == {NumCopies{$past(lc_en_in_sva_q, 2)}} ||
                             lc_en_o == {NumCopies{$past(lc_en_in_sva_q, 3)}})
    end else begin : gen_delay_sva
      `ASSERT(OutputDelay_A,
              rst_ni |-> ##3 lc_en_o == {NumCopies{$past(lc_en_in_sva_q, 2)}} ||
                             ($past(lc_en_in_sva_q, 2) != $past(lc_en_in_sva_q, 1)))
    end
`endif
  end else begin : gen_no_flops
    //VCS coverage off
    // pragma coverage off

    // This unused companion logic helps remove lint errors
    // for modules where clock and reset are used for assertions only
    // or nothing at all.
    // This logic will be removed for sythesis since it is unloaded.
    lc_ctrl_pkg::lc_tx_t unused_logic;
    always_ff @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni) begin
         unused_logic <= lc_ctrl_pkg::Off;
      end else begin
         unused_logic <= lc_en_i;
      end
    end
    //VCS coverage on
    // pragma coverage on

    assign lc_en = lc_en_i;

    `ASSERT(OutputDelay_A, lc_en_o == {NumCopies{lc_en_i}})
  end

  for (genvar j = 0; j < NumCopies; j++) begin : gen_buffs
    logic [lc_ctrl_pkg::TxWidth-1:0] lc_en_out;
    for (genvar k = 0; k < lc_ctrl_pkg::TxWidth; k++) begin : gen_bits
      prim_sec_anchor_buf u_prim_buf (
        .in_i(lc_en[k]),
        .out_o(lc_en_out[k])
      );
    end
    assign lc_en_o[j] = lc_ctrl_pkg::lc_tx_t'(lc_en_out);
  end

  ////////////////
  // Assertions //
  ////////////////

  // The outputs should be known at all times.
  `ASSERT_KNOWN(OutputsKnown_A, lc_en_o)

endmodule : prim_lc_sync
