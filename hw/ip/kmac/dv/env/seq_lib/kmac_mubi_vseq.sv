// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Fault the SHA3 done and absorbed signals with invalid MuBi values before each hash
//
// A SW session carries on with the fault, which the DUT only reports through its registers. An app
// session that meets the fault enters the terminal error state ("SHA3 engine internal error" in the
// theory of operation), so the vseq stops the hashes there and checks the fatal alert and the
// lock-out.
class kmac_mubi_vseq extends kmac_app_vseq;

  `uvm_object_utils(kmac_mubi_vseq)
  `uvm_object_new

  // Set by kmac_init() when it initialises an app iteration, whose session will meet the fault
  bit app_session_faulted;

  // An app session ends the test, so keep it rare enough for SW sessions to run first. A parent
  // that needs the DUT afterwards clears can_end_with_fatal_alert and gets SW sessions only.
  constraint en_app_c {
    !can_end_with_fatal_alert -> en_app == 0;
    en_app dist {
      0 :/ 4,
      1 :/ 1
    };
  }

  virtual task kmac_init(bit wait_init = 1, bit keymgr_app_intf = 0);
    super.kmac_init(wait_init, keymgr_app_intf);
    // kmac_base_vseq removes the fault before each reset, so add none while a reset is under way
    if (!cfg.clk_rst_vif.rst_n) return;
    // kmac_sw_lock_check() initialises the DUT again after the terminal error, with no new fault
    if (expect_fatal_alerts) begin
      return;
    end
    // Setting the SHA3 done signal to a non MuBi value can trigger a SHA3 SW ctrl error.
    cfg.expect_sha3_sw_ctrl_err = 1;
    cfg.sha3_mubi_fault_deposited = 1;
    // Randomly deposit mubi values to values other than mubi_true.
    `DV_CHECK_FATAL(
        uvm_hdl_deposit(SHA3_DONE_PATH, get_rand_mubi4_val(.t_weight(0), .f_weight(0))))
    `DV_CHECK_FATAL(
        uvm_hdl_deposit(SHA3_ABSORBED_PATH, get_rand_mubi4_val(.t_weight(0), .f_weight(0))))
    if (en_app) begin
      app_session_faulted = 1;
    end
  endtask : kmac_init

  virtual task body();
    fork begin : isolation_fork
      fork
        begin : run_hashes
          super.body();
        end : run_hashes
        begin : wait_for_faulted_app_session
          wait (app_session_faulted);
          wait (cfg.m_kmac_app_agent_cfg[app_mode].vif.mon_cb.req_valid);
          `uvm_info(`gfn,
                    $sformatf("App %0s session meets the MuBi fault, expecting a fatal alert",
                              app_mode.name()),
                    UVM_LOW)
          // The session goes to the terminal error state, which the scoreboard does not model, and
          // the fatal alert is now expected
          cfg.en_scb = 0;
          expect_fatal_alerts = 1;
        end : wait_for_faulted_app_session
      join_any
      wait_no_outstanding_access();
      disable fork;
    end : isolation_fork join

    if (expect_fatal_alerts) begin
      check_fatal_alert_nonblocking("fatal_fault_err");
      // Give the terminal error a few cycles to reach STATUS, as kmac_lc_escalation_vseq does
      cfg.clk_rst_vif.wait_clks($urandom_range(5, 100));
      // The terminal error state lasts until reset, so remove the fault before checking it
      clear_sha3_mubi_fault();
      check_terminal_error_status();
      // Pick a new SW configuration for the SW lock check
      `DV_CHECK_RANDOMIZE_FATAL(this)
      kmac_sw_lock_check();
      kmac_app_lock_check();
    end
  endtask : body

endclass : kmac_mubi_vseq
