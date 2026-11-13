// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Interface for DOE interrupt signals driven by mbx.

interface doe_intr_if(input clk, input rst_n);
  import uvm_pkg::*;

  // A config signal that is driven high if the interrupt is currently enabled.
  logic enabled;

  // The active-high interrupt request line
  logic intr;

  clocking mon_cb @(posedge clk);
    input enabled;
    input intr;
  endclocking : mon_cb

endinterface : doe_intr_if
