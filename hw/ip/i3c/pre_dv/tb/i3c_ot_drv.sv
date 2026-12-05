// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Model of OpenTitan I3C I/O drivers.
// - proper Push-Pull and Open Drain drivers not yet.

module i3c_ot_drv #(
  parameter int unsigned NumSDALanes = 1
) (
  // High-keeper enables.
  input                   scl_hk_en_i,
  input                   sda_hk_en_i,

  // Pull-up enables.
  //
  // Note: The pull-up resistances need to be quite small so it may be more appropriate to drive
  // the enables off-chip such that the PHY is not concerned with pull-ups.
  input                   scl_pu_en_i,
  input                   sda_pu_en_i,

  // SCL signal from IP block.
  input                   scl_i,
  // SCL driver enable.
  input                   scl_en_i,
  // SDA signal from IP block.
  input [NumSDALanes-1:0] sda_i,
  // SDA driver enable.
  input [NumSDALanes-1:0] sda_en_i,

  // I3C I/O signals.
  inout                   scl_io,
  inout [NumSDALanes-1:0] sda_io
);

  `ifdef VERILATOR
    /* This is not yet implemented; whether it's possible...
    // Serial CLock output.
    assign scl_io = scl_pp_en_i ? scl_i : (scl_pu_en_i ? 1'b1 : 1'bZ);
    // Serial DA output.
    for (genvar d = 0; d < NumSDALanes; d++) begin : gen_sda_vlt
      assign sda_io[d] = sda_pp_en_i ? sda_i[d] :
          ((sda_od_en_i & !sda_i[d]) ? 1'b0 :
                        (sda_pu_en_i ? 1'b1 : 1'bZ));
    end
    */
  `else
    assign (strong0, pull1) scl_io = scl_en_i ? scl_i : 1'bZ;
    // Open drain drivers.
    for (genvar d = 0; d < NumSDALanes; d++) begin : gen_sda
      assign (strong0, pull1) sda_io[d] = sda_en_i[d] ? sda_i[d] : 1'bZ;
    end
    // Pull-ups for open drain operation.
    assign (weak0, pull1) scl_io = scl_pu_en_i ? 1'b1 : 1'bZ;
    assign (weak0, pull1) sda_io = sda_pu_en_i ?   '1 :   'Z;
    // High-keepers.
    assign (weak0, weak1) scl_io = scl_hk_en_i ? 1'b1 : 1'bZ;
    assign (weak0, weak1) sda_io = sda_hk_en_i ?   '1 :   'Z;
  `endif

endmodule
