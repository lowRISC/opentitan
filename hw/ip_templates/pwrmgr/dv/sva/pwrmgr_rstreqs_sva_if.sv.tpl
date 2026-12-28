// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// This has some assertions that check the pwrmgr rstreqs and reset_cause output is set per the
// reset requests the pwrmgr receives or generates.
interface pwrmgr_rstreqs_sva_if
  import pwrmgr_pkg::*, pwrmgr_reg_pkg::*;
(
  input logic                    clk_i,
  input logic                    rst_ni,
  input logic                    clk_slow_i,
  input logic                    rst_slow_ni,

   // Input causes resets.
  input logic [ NumRstReqs-1:0]  rstreqs_i,
  input logic [ NumRstReqs-1:0]  reset_en,
  input logic                    sw_rst_req_i,
  input logic                    main_rst_req_i,
  input logic                    esc_rst_req_i,
  input logic                    ndm_rst_req_i,
  // outputs
  input logic                    main_pd_n,
  input reset_cause_e            reset_cause,
  input logic [HwResetWidth-1:0] rstreqs
);

  // output reset cycle with a clk enable disable
  //
  // The hardware reset checks below are clocked by clk_slow_i and have to cover the fast FSM's
  // whole reset sequence up to FastPwrStateRomCheckDone, where reset_cause is cleared: the reset
  // and clock handshakes with rstmgr and clkmgr, OTP init and LC init. Most of that is fast-clock
  // work, so its duration does not shrink with the slow clock period.
  localparam int MinMainRstCycles = 0;
% if topname == "darjeeling":
  // 400 cycles of the 62.5 MHz slow clock would be 6.4 us, which the sequence exceeds. Use the
  // same 2 ms budget as Earlgrey's 400 cycles at 200 kHz.
  localparam int MaxMainRstCycles = 125_000;
% else:
  localparam int MaxMainRstCycles = 400;
% endif
  `define MAIN_RST_CYCLES ##[MinMainRstCycles:MaxMainRstCycles]

  // Software reset requests only have to reach FastPwrStateResetPrep and are checked on clk_i,
  // so they keep a fast-clock bound of their own.
  localparam int MinSwRstCycles = 0;
  localparam int MaxSwRstCycles = 400;
  `define SW_RST_CYCLES ##[MinSwRstCycles:MaxSwRstCycles]

  // The timing of the escalation reset is determined by the slow clock, but will not propagate if
  // the non-slow clock is off. We use the regular clock and multiply the clock cycles times the
  // clock ratio.
% if topname in ["earlgrey", "englishbreakfast"]:
  localparam int FastToSlowFreqRatio = 120;
% elif topname == "darjeeling":
  // Darjeeling has a 16x clock ratio between the slow and fast clocks. (1GHz / 62.5MHz = 16)
  localparam int FastToSlowFreqRatio = 16;
% else:
<% assert False, f"Unsupported top: {topname}" %>\
% endif

  localparam int MinEscRstCycles = 0;
  localparam int MaxEscRstCycles = 4 * FastToSlowFreqRatio;
  `define ESC_RST_CYCLES ##[MinEscRstCycles:MaxEscRstCycles]

  bit disable_sva;
  bit reset_or_disable;

  always_comb reset_or_disable = !rst_ni || !rst_slow_ni || disable_sva;

  // Reset ins to outs.
  for (genvar rst = 0; rst < NumRstReqs; ++rst) begin : gen_hw_resets
    `ASSERT(HwResetOn_A,
            $rose(
                rstreqs_i[rst] && reset_en[rst]
            ) |-> `MAIN_RST_CYCLES rstreqs[rst] && reset_cause == HwReq, clk_slow_i,
            reset_or_disable)
    `ASSERT(HwResetOff_A,
            $fell(
                rstreqs_i[rst] && reset_en[rst]
            ) |-> `MAIN_RST_CYCLES !rstreqs[rst] && reset_cause != HwReq, clk_slow_i,
            reset_or_disable)
  end

  // This is used to ignore main_rst_req_i (wired to rst_main_n) if it happens during low power,
  // since as part of deep sleep rst_main_n will trigger and not because of a power glitch.
  logic rst_main_n_ignored_for_main_pwr_rst;
  always_ff @(posedge clk_slow_i or negedge rst_slow_ni) begin
    if (!rst_slow_ni) begin
      rst_main_n_ignored_for_main_pwr_rst <= 0;
    end else if (!main_pd_n && reset_cause == LowPwrEntry) begin
      rst_main_n_ignored_for_main_pwr_rst <= 1;
    end else if (reset_cause != LowPwrEntry) begin
      rst_main_n_ignored_for_main_pwr_rst <= 0;
    end
  end

  `ASSERT(MainPwrRstOn_A,
          $rose(
              main_rst_req_i && !rst_main_n_ignored_for_main_pwr_rst
          ) |-> `MAIN_RST_CYCLES rstreqs[ResetMainPwrIdx], clk_slow_i,
          reset_or_disable)
  `ASSERT(MainPwrRstOff_A,
          $fell(
              main_rst_req_i
          ) |-> `MAIN_RST_CYCLES !rstreqs[ResetMainPwrIdx], clk_slow_i,
          reset_or_disable)

   // Signals in EscRstOn_A and EscRstOff_A are sampled with slow and fast clock.
   // Since fast clock can be gated, use fast clock to evaluate cycle delay
   // to avoid spurious failure.
  `ASSERT(EscRstOn_A,
          $rose(
              esc_rst_req_i
          ) |-> `ESC_RST_CYCLES rstreqs[ResetEscIdx], clk_i, reset_or_disable)
  `ASSERT(EscRstOff_A,
          $fell(
              esc_rst_req_i
          ) |-> `ESC_RST_CYCLES !rstreqs[ResetEscIdx], clk_i, reset_or_disable)

  // Software initiated resets do not affect rstreqs since rstmgr generates them.
  // A request is served at once, unless a sleep entry starts first.
  `ASSERT(SwResetSetCause_A,
          $rose(sw_rst_req_i) |-> `SW_RST_CYCLES (reset_cause inside {HwReq, LowPwrEntry}), clk_i,
          reset_or_disable)

  // Set by a request, even if clk_i is stopped, and cleared only by the reset.
  logic sw_rst_pending;
  always_ff @(posedge clk_i or posedge sw_rst_req_i or posedge reset_or_disable) begin
    if (reset_or_disable) sw_rst_pending <= 1'b0;
    else if (reset_cause == HwReq) sw_rst_pending <= 1'b0;
    else if (sw_rst_req_i) sw_rst_pending <= 1'b1;
  end
  // A request that a sleep entry overtakes wakes the chip and is served after the wakeup.
  `ASSERT(SwResetServed_A,
          $rose(sw_rst_pending) |-> `MAIN_RST_CYCLES !sw_rst_pending, clk_slow_i, reset_or_disable)

endinterface
