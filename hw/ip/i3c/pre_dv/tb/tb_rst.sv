// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Simple module test bench for fuzzing the Target Reset Detector to check that it responds only
// to a complete Target Reset signal and nothing else.

module tb;
  import i3c_pkg::*;
  import prim_mubi_pkg::*;

  logic rst_aon_ni, clk_aon_i;
  logic scl, sda;

  typedef enum logic [4:0] {
    SCLSetup,
    SDA0Low,
    SDA0High,
    SDA1Low,
    SDA1High,
    SDA2Low,
    SDA2High,
    SDA3Low,
    SDA3High,
    SDA4Low,
    SDA4High,
    SDA5Low,
    SDA5High,
    SDA6Low,
    SDA6High,
    SRHigh,
    SRLow,
    PLow,
    PHigh
  } state_e;

  state_e state;
  logic stvalid;

  initial begin
    clk_aon_i  = 1'b0;
    rst_aon_ni = 1'b0;
    #50
    rst_aon_ni = 1'b1;
  end
  always #2500 clk_aon_i = ~clk_aon_i;

  initial begin
    scl = 1'b0;
    sda = 1'b0;
    stvalid = 1'b0;
  end
  always #100 begin
    casez ($urandom & 6'h3f)
      6'b00000?: begin
        stvalid = 1'b0;
        scl = $urandom;
        sda = $urandom;
      end
      default: begin
        // Remember: blocking assignments, so scl/sda are determined by the new 'state'.
        state = stvalid ? ((state == PHigh) ? PHigh : state_e'(state + 'b1))
                        : SCLSetup;
        scl = state inside {SRHigh, SRLow, PLow, PHigh};
        sda = state inside {SCLSetup, SDA0High, SDA1High, SDA2High, SDA3High,
                            SDA4High, SDA5High, SDA6High, SRHigh, PHigh};
        stvalid = 1'b1;
      end
    endcase
  end

  i3c_rstdet_req_t req;
  i3c_rstdet_rsp_t rsp;

  assign req = '{
    activate:   1'b1,
    deep_sleep: 1'b0,
    rst_periph: 1'b0,
    rst_target: 1'b1
  };

  i3c_reset_detector u_dut (
    .clk_aon_i,
    .rst_aon_ni,

    .enable_i      (1'b1),

    .req_i         (req),
    .rsp_o         (rsp),

    .scl_i         (scl),
    .sda_i         (sda),

    .wake_up_o     (),
    .target_reset_o(),
    .chip_reset_o  (),

    .scan_clk_i    (1'b0),
    .scanmode_i    ('0)
  );

endmodule
