// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
// Description:
// This test asserts global escalation reset to dut
// and check global escalation request is handled by
// dut properly.
class pwrmgr_global_esc_vseq extends pwrmgr_base_vseq;
  `uvm_object_utils(pwrmgr_global_esc_vseq)

  `uvm_object_new

  int trans_cnt = 0;
  constraint num_trans_c {num_trans inside {[1 : 5]};}

  virtual task body();
    // The escalation request drops soon after rst_lc_n asserts, so don't delay the status read.
    cfg.m_tl_agent_cfg.a_valid_delay_max = 0;
    fork
      send_esc();
      check_rst_req();
    join
  endtask : body

  task send_esc();
    int cycle;
    for (int i = 0; i < num_trans; ++i) begin
      wait_for_fast_fsm(FastFsmActive);
      cycle = $urandom_range(50, 300);
      send_escalation_reset();
      repeat (cycle) @(cfg.clk_rst_vif.cb);
      clear_escalation_reset();
    end
  endtask : send_esc

  task check_rst_req();
    bit dut_init_done = -1;
    uvm_reg_data_t esc_status;

    while (trans_cnt < num_trans) begin
      @(cfg.clk_rst_vif.cb);
      wait(cfg.pwrmgr_vif.fast_state != pwrmgr_pkg::FastPwrStateActive &&
           cfg.pwrmgr_vif.pwr_rst_req.rstreqs[pwrmgr_reg_pkg::ResetEscIdx] == 1'b1);
      trans_cnt++;

      // Compare by hand: csr_rd_check skips its compare once rst_lc_req marks the block under
      // reset, which can happen during this read.
      csr_rd(.ptr(ral.escalate_reset_status), .value(esc_status));
      `DV_CHECK_EQ(esc_status, 1, "ESCALATE_RESET_STATUS not set by an escalation")

      // Make sure previous dut_init is done
      if (dut_init_done > -1) begin
        wait(dut_init_done == 1);
      end
      // Spawning dut_init thread then go to
      // wait reset state
      fork
        begin
          dut_init_done = 0;
          dut_init();
          dut_init_done = 1;
        end
        begin
          cfg.clk_rst_vif.wait_clks(10);
        end
      join_any
    end
    wait(dut_init_done == 1);
  endtask : check_rst_req

endclass
