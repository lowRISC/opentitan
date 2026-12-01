// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// The secondary partition of pinmux. This partition can be powered off in deep sleep, so it only
// contains muxing logic for signals only used/driven by peripherals which are in the same domain.

module pinmux_part_secondary
  import pinmux_pkg::*;
  import pinmux_reg_pkg::*;
(
  // clk and rst are unused but topgen requires each partition to have a clock and reset.
  input clk_i,
  input rst_ni,

  // Muxed Peripheral side
  input        [NMioPeriphOut-1:0] periph_to_mio_i,
  input        [NMioPeriphOut-1:0] periph_to_mio_oe_i,
  output logic [NMioPeriphIn-1:0]  mio_to_periph_o,
  // Dedicated Peripheral side
  input        [NDioPads-1:0]      periph_to_dio_i,
  input        [NDioPads-1:0]      periph_to_dio_oe_i,
  output logic [NDioPads-1:0]      dio_to_periph_o
);

  /////////////////////
  // MIO Input Muxes //
  /////////////////////
  // No peripheral input is muxed in this partition yet.
  assign mio_to_periph_o = '0;

  //////////////////////
  // MIO Output Muxes //
  //////////////////////
  // No pad output is muxed in this partition yet.
  logic unused_periph_to_mio;
  assign unused_periph_to_mio = ^{periph_to_mio_i, periph_to_mio_oe_i};

  /////////////////////
  // DIO connections //
  /////////////////////
  // No DIO is handled in this partition yet.
  assign dio_to_periph_o = '0;

  logic unused_periph_to_dio;
  assign unused_periph_to_dio = ^{periph_to_dio_i, periph_to_dio_oe_i};

  logic unused_clk;
  logic unused_rst_n;
  assign unused_clk   = clk_i;
  assign unused_rst_n = rst_ni;

endmodule
