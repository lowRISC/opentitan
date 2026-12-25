// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// This contains SVA assertions for the software controlled clock divider.

interface clkmgr_sw_div_sva_if (
  input logic clk,
  input logic rst_n,
  input logic div,
  input logic div_invalid,
  input logic divided_clk,
  input logic scanmode
);

  // An assertion samples the values just before its clock edge.
  // So the falling edge samples the high phase, and the rising edge samples the low phase.

  // Without division there is a pulse in every cycle.
  `ASSERT(Div1Pulse_A, !div [*3] |-> divided_clk, !clk, !rst_n || scanmode)
  // With division there is a pulse in every second cycle.
  `ASSERT(Div2Pulse_A, div [*3] |-> divided_clk != $past(divided_clk), !clk, !rst_n || scanmode)
  // The divided clock is low while the undivided clock is low.
  `ASSERT(LowPhase_A, !divided_clk, clk, !rst_n)
  // An invalid value does not change the divider.
  `ASSERT(InvalidHold_A, div_invalid |=> $stable(div), clk, !rst_n)
endinterface
