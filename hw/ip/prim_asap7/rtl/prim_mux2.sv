// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

module prim_mux2 #(
  parameter int Width = 1
) (
  input  logic [Width-1:0] in0_i,
  input  logic [Width-1:0] in1_i,
  input  logic             sel_i,
  output logic [Width-1:0] out_o
);

  // There is no specific mux cell available in this technology. An AO cell with the
  // functionality Y=(A1&A2)|(B1&B2) is used instead. This is not ideal and a limitation
  // of this technology.
  for (genvar idx = 0; idx < Width; idx++) begin : gen_bits
    AO22x1_ASAP7_75t_R u_size_only_ao22 (
      .A1(in0_i[idx]),
      .A2(~sel_i),
      .B1(in1_i[idx]),
      .B2(sel_i),
      .Y (out_o[idx])
    );
  end

endmodule
