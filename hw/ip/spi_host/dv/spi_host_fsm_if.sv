// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Interface used to have the SPI host FSM decrement the counter by more than 1 unit by
// forcing a decrement in the FSM counter
// This is used currently on tests running VSEQ `spi_host_upper_range_clkdiv_vseq`
// with the purpose of making simulations take less time for longer tests
interface spi_host_fsm_if ();

  // Knob to be enabled in UVM VSEQs whenever we want the decrement signal to be
  // greater than 1 (currently hardcoded at 16 when in fast_mode)
  bit fast_mode;

  // Force on negedges, so that it can't race with the counter flop. Stop forcing below 16, so that
  // the counter can reach 0 and reload.
  always @(negedge u_fsm.clk_i) begin
    if (u_fsm.rst_ni && fast_mode && !u_fsm.sw_rst_i && u_fsm.clk_cntr_en &&
        !u_fsm.new_command && !u_fsm.is_idle && u_fsm.clk_cntr_q >= 16) begin
      force u_fsm.clk_cntr_d = u_fsm.clk_cntr_q - 16;
    end else begin
      release u_fsm.clk_cntr_d;
    end
  end
endinterface
