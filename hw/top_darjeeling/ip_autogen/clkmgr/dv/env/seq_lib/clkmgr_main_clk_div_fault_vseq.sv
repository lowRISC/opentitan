// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Injects faults into the software controlled divider of the main clock.
class clkmgr_main_clk_div_fault_vseq extends clkmgr_main_clk_div_vseq;
  `uvm_object_utils(clkmgr_main_clk_div_fault_vseq)

  `uvm_object_new

  local task check_fatal_err(bit exp_cycle_err, bit exp_value_err, int prior_alert_count);
    int alert_count;
    uvm_reg_data_t exp = '0;
    exp |= uvm_reg_data_t'(exp_cycle_err) << ral.fatal_err_code.main_clk_div_cycle_err.get_lsb_pos();
    exp |= uvm_reg_data_t'(exp_value_err) << ral.fatal_err_code.main_clk_div_value_err.get_lsb_pos();
    // This covers the synchronizers and an alert handshake.
    cfg.clk_rst_vif.wait_clks(50);
    csr_rd_check(.ptr(ral.fatal_err_code), .compare_value(exp));
    alert_count = cfg.scoreboard.get_alert_count("fatal_fault");
    if (exp_cycle_err || exp_value_err) begin
      `DV_CHECK_GT(alert_count, prior_alert_count)
    end else begin
      `DV_CHECK_EQ(alert_count, prior_alert_count)
    end
  endtask

  // A reset that is not a power-on reset must clear the errors and turn the divider off.
  local task recover();
    int alert_count;
    dut_init("WARM");
    alert_count = cfg.scoreboard.get_alert_count("fatal_fault");
    check_fatal_err(.exp_cycle_err(0), .exp_value_err(0), .prior_alert_count(alert_count));
    check_ratio(0);
  endtask

  // A fault in one copy of the divider causes a cycle error.
  local task test_copy_fault(bit div, int copy, main_clk_div_fault_e fault);
    int alert_count = cfg.scoreboard.get_alert_count("fatal_fault");
    `uvm_info(`gfn, $sformatf("Injecting %0s in copy %0d, div=%0d", fault.name, copy, div),
              UVM_MEDIUM)
    set_div(div);
    // The pulse assertions do not expect this fault.
    cfg.clkmgr_vif.control_main_clk_div_assert(0);
    // Checks that have already started must finish before the fault.
    cfg.main_clk_rst_vif.wait_clks($urandom_range(5, 20));
    cfg.clkmgr_vif.inject_main_clk_div_copy_fault(copy, fault);
    check_fatal_err(.exp_cycle_err(1), .exp_value_err(0), .prior_alert_count(alert_count));
    cfg.clkmgr_vif.control_main_clk_div_assert(1);
    recover();
  endtask

  // A short fault in one to three bits of the divider value has no effect.
  local task test_short_value_fault(bit div);
    bit [3:0] mask;
    int alert_count = cfg.scoreboard.get_alert_count("fatal_fault");
    `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(mask, !(mask inside {4'h0, 4'hf});)
    `uvm_info(`gfn, $sformatf("Injecting a short fault with mask 0x%0x, div=%0d", mask, div),
              UVM_MEDIUM)
    set_div(div);
    cfg.main_clk_rst_vif.wait_clks($urandom_range(0, 20));
    cfg.clkmgr_vif.force_main_clk_div_value(mask);
    cfg.main_clk_rst_vif.wait_clks($urandom_range(1, 3));
    cfg.clkmgr_vif.release_main_clk_div_value();
    check_ratio(div);
    check_fatal_err(.exp_cycle_err(0), .exp_value_err(0), .prior_alert_count(alert_count));
  endtask

  // A lasting fault in one to three bits of the divider value causes a value error.
  // The same is true if software writes an invalid value.
  local task test_lasting_value_fault(bit div);
    bit [3:0] mask;
    bit use_csr;
    int alert_count = cfg.scoreboard.get_alert_count("fatal_fault");
    `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(mask, !(mask inside {4'h0, 4'hf});)
    `DV_CHECK_STD_RANDOMIZE_FATAL(use_csr)
    `uvm_info(`gfn, $sformatf("Injecting a lasting fault with mask 0x%0x, div=%0d, use_csr=%0d",
                              mask, div, use_csr), UVM_MEDIUM)
    set_div(div);
    if (use_csr) begin
      csr_wr(.ptr(ral.main_clk_div), .value((div ? MuBi4True : MuBi4False) ^ mask));
    end else begin
      cfg.clkmgr_vif.force_main_clk_div_value(mask);
    end
    check_fatal_err(.exp_cycle_err(0), .exp_value_err(1), .prior_alert_count(alert_count));
    // The divider keeps its value.
    check_ratio(div);
    if (!use_csr) cfg.clkmgr_vif.release_main_clk_div_value();
    recover();
  endtask

  // If all bits of the divider value flip, both copies follow.
  // Only the clock measurement detects this.
  local task test_full_value_fault(bit div);
    int fatal_count = cfg.scoreboard.get_alert_count("fatal_fault");
    int recov_count;
    int prior_recov_count;
    `uvm_info(`gfn, $sformatf("Flipping all bits of the divider value, div=%0d", div), UVM_MEDIUM)
    set_div(div);
    enable_main_measurement(div);
    check_measure_err(.exp_err(0));
    prior_recov_count = cfg.scoreboard.get_alert_count("recov_fault");
    cfg.clkmgr_vif.force_main_clk_div_value(4'hf);
    check_measure_err(.exp_err(1));
    recov_count = cfg.scoreboard.get_alert_count("recov_fault");
    `DV_CHECK_GT(recov_count, prior_recov_count)
    check_fatal_err(.exp_cycle_err(0), .exp_value_err(0), .prior_alert_count(fatal_count));
    check_ratio(!div);
    // The resets of the main and the aon clock do not start together.
    // A running measurement would see this as an unexpected pulse.
    disable_main_measurement();
    cfg.clkmgr_vif.release_main_clk_div_value();
    recover();
  endtask

  task body();
    prepare();
    for (int div = 0; div < 2; ++div) begin
      for (int copy = 0; copy < 2; ++copy) begin
        test_copy_fault(div, copy, MainClkDivSkipCycle);
        // Without division there is already a pulse in every cycle.
        if (div) test_copy_fault(div, copy, MainClkDivExtraCycle);
        test_copy_fault(div, copy, MainClkDivFlipValue);
      end
      repeat (5) test_short_value_fault(div);
      repeat (2) test_lasting_value_fault(div);
      test_full_value_fault(div);
    end
  endtask

endclass
