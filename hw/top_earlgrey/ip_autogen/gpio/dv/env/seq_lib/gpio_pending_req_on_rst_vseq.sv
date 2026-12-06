// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// class : gpio_pending_req_on_rst_vseq
// Directed test for the TL agent's pending_req_on_rst_cg covergroup.
//
// The covergroup samples, on every reset entry, whether a TL request was
// pending (A channel accepted, D response not yet arrived). Random
// regressions never hit the values[0x1] bin because the reset has to land
// inside the few-cycle A->D round-trip window of a fast register block.
// This sequence forces it: it issues a non-blocking TL read and then
// asserts reset a few clocks later, sweeping the reset delay over several
// attempts so that at least one reset lands while the request is pending.
// The TL host driver completes a request killed by reset with
// rsp_completed = 0, so the killed access can neither hang the sequence
// nor fail the test.
class gpio_pending_req_on_rst_vseq extends gpio_base_vseq;
  `uvm_object_utils(gpio_pending_req_on_rst_vseq)

  `uvm_object_new

  task body();
    bit [TL_DW-1:0] data;
    bit [TL_DW-1:0] rd_val;

    // Sweep the reset delay: the A handshake lands ~1 clock after the
    // non-blocking access is issued and the D response follows ~2-3 clocks
    // later, so one of these delays puts the reset entry inside the window.
    for (int delay_clks = 0; delay_clks < 6; delay_clks++) begin
      `uvm_info(`gfn, $sformatf("attempt %0d: TL read issued, reset after %0d clks",
                                 delay_clks, delay_clks), UVM_LOW)
      // Non-blocking TL read of DIRECT_OUT. The background thread is
      // completed by the TL host driver when reset is asserted, so it
      // cannot hang the test.
      tl_access(.addr(ral.direct_out.get_address()), .write(1'b0), .data(data),
                .blocking(1'b0));
      cfg.clk_rst_vif.wait_clks(delay_clks);
      // Assert reset while the request is (for some delays) still pending.
      cfg.clk_rst_vif.drive_rst_pin(1'b0);
      cfg.clk_rst_vif.wait_clks(5);
      cfg.clk_rst_vif.drive_rst_pin(1'b1);
      // Let the DUT come out of reset before the next attempt.
      cfg.clk_rst_vif.wait_clks(10);
    end

    // Confirm the DUT recovered: a normal blocking read must complete.
    csr_rd(.ptr(ral.data_in), .value(rd_val));
  endtask : body
endclass : gpio_pending_req_on_rst_vseq
