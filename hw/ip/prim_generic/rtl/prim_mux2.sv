// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

module prim_mux2 #(
  parameter int Width = 1
) (
  input        [Width-1:0] in0_i,
  input        [Width-1:0] in1_i,
  input                    sel_i,
  output logic [Width-1:0] out_o
);

  // We model the mux with logic operations for GTECH runs.
  assign out_o = ({Width{sel_i}} & in1_i) | ({Width{~sel_i}} & in0_i);

endmodule
