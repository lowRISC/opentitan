// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Locks an invalid CHERIoT mode selection and checks that Ibex sets FATAL_CORE_ERR and stops.
class chip_sw_cheriot_switch_error_vseq extends chip_sw_base_vseq;
  `uvm_object_utils(chip_sw_cheriot_switch_error_vseq)

  `uvm_object_new

  // CPU cycles after reading ERR_STATUS in which the software must not report back.
  localparam uint FetchStopCycles = 20_000;

  // Values for CHERIOT_ENA and CHERIOT_ENA_BAR.
  rand bit [3:0] ena;
  rand bit [3:0] ena_bar;

  // Half of the pairs select a valid mode, but with a wrong complement.
  constraint ena_c {
    ena dist {prim_mubi_pkg::MuBi4True :/ 1, prim_mubi_pkg::MuBi4False :/ 1, [0:15] :/ 2};
  }

  constraint invalid_pair_c {
    !(ena inside {prim_mubi_pkg::MuBi4True, prim_mubi_pkg::MuBi4False} && ena_bar == ~ena);
  }

  virtual task cpu_init();
    bit [7:0] ena_data[] = '{8'(ena)};
    bit [7:0] ena_bar_data[] = '{8'(ena_bar)};

    super.cpu_init();
    sw_symbol_backdoor_overwrite("cheriot_ena_dv", ena_data);
    sw_symbol_backdoor_overwrite("cheriot_ena_bar_dv", ena_bar_data);
  endtask

  // Waits until the given alert fires.
  task wait_alert(string alert_name);
    `DV_SPINWAIT(
      while (!cfg.m_alert_agent_cfgs[alert_name].vif.get_alert()) begin
        cfg.chip_vif.cpu_clk_rst_if.wait_clks(1);
      end,
      $sformatf("Timed out waiting for alert %s", alert_name))
    `uvm_info(`gfn, $sformatf("Alert %s has been seen", alert_name), UVM_LOW)
  endtask

  // ERR_STATUS is read through the system bus access of the debug module.
  virtual task pre_start();
    cfg.chip_vif.tap_straps_if.drive(JtagTapRvDm);
    super.pre_start();
  endtask

  virtual task body();
    bit [TL_DW-1:0] err_status;
    jtag_riscv_dm_activation_seq jtag_dm_activation_seq =
        jtag_riscv_dm_activation_seq::type_id::create("jtag_dm_activation_seq");

    super.body();
    `uvm_info(`gfn, $sformatf("Locking CHERIOT_ENA = 0x%0h, CHERIOT_ENA_BAR = 0x%0h",
                              ena, ena_bar), UVM_LOW)

    `DV_WAIT(cfg.sw_test_status_vif.sw_test_status == SwTestStatusInTest,
             "Timed out waiting for the software test", cfg.sw_test_timeout_ns)
    jtag_dm_activation_seq.start(p_sequencer.jtag_sequencer_h);
    cfg.m_jtag_riscv_agent_cfg.is_rv_dm = 1;

    `DV_WAIT(cfg.sw_logger_vif.printed_log == "Locking an invalid mode selection",
             "Timed out waiting for the software to lock", cfg.sw_test_timeout_ns)
    wait_alert("rv_core_ibex_fatal_hw_err");
    wait_alert("cheriot_mem_sys_fatal_fault");

    jtag_riscv_agent_pkg::jtag_read_csr(top_earlgrey_pkg::TOP_EARLGREY_RV_CORE_IBEX_CFG_BASE_ADDR +
                                        ral.rv_core_ibex_cfg.err_status.get_offset(),
                                        p_sequencer.jtag_sequencer_h, err_status);
    `uvm_info(`gfn, $sformatf("ERR_STATUS = 0x%0h", err_status), UVM_LOW)
    `DV_CHECK_EQ(dv_base_reg_pkg::get_field_val(ral.rv_core_ibex_cfg.err_status.fatal_core_err,
                                                err_status), 1)

    // The software reports a failure if Ibex runs on after the lock.
    cfg.chip_vif.cpu_clk_rst_if.wait_clks(FetchStopCycles);
    `DV_CHECK(!cfg.sw_test_status_vif.sw_test_done, "Ibex ran on after the switch error")
    override_test_status_and_finish(.passed(1'b1));
  endtask

endclass : chip_sw_cheriot_switch_error_vseq
