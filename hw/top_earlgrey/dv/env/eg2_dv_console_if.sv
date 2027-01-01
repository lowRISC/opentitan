// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// The Earl Grey 2 test console's DV channel: one write per character to SW_DV_EG2_CONSOLE_ADDR,
// bits 7:0 the character and bits 11:8 the line's UVM verbosity.
interface eg2_dv_console_if #(
  parameter int AddrWidth = 32
) (
  input logic                 clk_i,
  input logic                 rst_ni,
  input logic                 wr_valid,  // A qualified full-word write to the sim SRAM.
  input logic [AddrWidth-1:0] addr,
  input logic [         31:0] data
);
  // Set by the sequence; until then no write matches.
  logic [AddrWidth-1:0] console_addr;

  // Every console word in order, until the sequence takes it.
  logic [31:0] words[$];

  always @(posedge clk_i) begin
    if (rst_ni && wr_valid && addr === console_addr) words.push_back(data);
  end
endinterface
