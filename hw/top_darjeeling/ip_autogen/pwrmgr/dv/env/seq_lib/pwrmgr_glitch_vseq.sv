// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
// Description:
// This test asserts glitch to power_reset and see
// dut can recover gracefully.
class pwrmgr_glitch_vseq extends pwrmgr_base_vseq;
  `uvm_object_utils(pwrmgr_glitch_vseq)

  `uvm_object_new

  int trans_cnt = 0;
  constraint num_trans_c {num_trans inside {[1 : 5]};}

  virtual task body();
    uvm_reg_data_t esc_status;
    expect_fatal_alerts = 1;
    for (int i = 0; i < num_trans; ++i) begin
      wait_for_rom_and_active();
      cfg.clk_rst_vif.wait_clks(4);

      fork
        send_power_glitch();
        begin
          cfg.pwrmgr_vif.update_ast_main_pok(0);
          cfg.slow_clk_rst_vif.wait_clks(2);
          cfg.pwrmgr_vif.update_ast_main_pok(1);
        end
      join

      cfg.clk_rst_vif.wait_clks(cycles_before_reset);

      `DV_SPINWAIT(wait(cfg.pwrmgr_vif.fast_state == pwrmgr_pkg::FastPwrStateResetPrep &&
                        cfg.pwrmgr_vif.pwr_rst_req.rstreqs[pwrmgr_reg_pkg::ResetMainPwrIdx] == 1);,
                   $sformatf("checker timeout : fast_state %s, pwr_rst_req 0x%x",
                             cfg.pwrmgr_vif.fast_state.name,
                             cfg.pwrmgr_vif.pwr_rst_req.rstreqs[pwrmgr_reg_pkg::ResetMainPwrIdx]),
                   10000)

      // ESCALATE_RESET_STATUS must stay 0 while the glitch request is up. Compare by hand:
      // csr_rd_check skips its compare once rst_lc_req marks the block under reset.
      csr_rd(.ptr(ral.escalate_reset_status), .value(esc_status));
      `DV_CHECK_EQ(esc_status, 0, "ESCALATE_RESET_STATUS set by a main power glitch")

      dut_init();
    end
  endtask : body
endclass
