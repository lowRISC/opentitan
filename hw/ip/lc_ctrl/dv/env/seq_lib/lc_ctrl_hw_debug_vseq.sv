// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// From states where lc_hw_debug_en_o is On, turn it Off through a reset, a transition or a state
// error. A transition to SCRAP is followed by an initialization into SCRAP.
class lc_ctrl_hw_debug_vseq extends lc_ctrl_smoke_vseq;
  `uvm_object_utils(lc_ctrl_hw_debug_vseq)

  // The last transition was to SCRAP, so the next initialization is into SCRAP
  local bit init_in_scrap;

  function new(string name = "");
    super.new(name);
  endfunction

  virtual task drive_otp_i(bit rand_otp_i = 1);
    if (init_in_scrap) begin
      lc_state = LcStScrap;
      init_in_scrap = 0;
    end else begin
      `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(lc_state,
          lc_state inside {LcStTestUnlocked0, LcStTestUnlocked1, LcStTestUnlocked2,
                           LcStTestUnlocked3, LcStTestUnlocked4, LcStTestUnlocked5,
                           LcStTestUnlocked6, LcStTestUnlocked7, LcStDev, LcStRma};)
    end
    `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(lc_cnt, lc_cnt != LcCnt0;)

    cfg.lc_ctrl_vif.init(.lc_state(lc_state), .lc_cnt(lc_cnt), .otp_device_id(cfg.otp_device_id),
                         .otp_manuf_state(cfg.otp_manuf_state),
                         .otp_vendor_test_status(cfg.otp_vendor_test_status));
  endtask

  virtual task dut_init(string reset_kind = "HARD");
    super.dut_init(reset_kind);
    `DV_ASSERT_CTRL_REQ("StateRegs_A", !cfg.err_inj.state_backdoor_err)
  endtask

  virtual task body();
    fork
      run_clk_byp_rsp(1'b0);
      run_nvm_rma_rsp(1'b0);
    join_none

    for (int i = 0; i < num_trans; i++) begin
      // pre_start has already initialized lc_ctrl for the first iteration
      if (i > 0) begin
        // The scoreboard reads err_inj at initialization, to know whether to expect an alert
        cfg.err_inj.state_backdoor_err = !init_in_scrap && ($urandom_range(0, 2) == 0);
        dut_init();
      end
      // The scoreboard checks the outputs half a cycle after initialization
      cfg.clk_rst_vif.wait_clks($urandom_range(2, 10));

      // Nothing leaves SCRAP except a reset
      if (lc_state == LcStScrap) continue;

      if (cfg.lc_ctrl_vif.lc_hw_debug_en_o != On) begin
        `uvm_error(`gfn, $sformatf("lc_hw_debug_en_o is %0s in %0s, expected On",
                                   cfg.lc_ctrl_vif.lc_hw_debug_en_o.name, lc_state.name))
      end

      // Turn lc_hw_debug_en_o Off through a state error or a transition. If neither happens, the
      // next dut_init resets lc_ctrl while it is still On.
      if (cfg.err_inj.state_backdoor_err) begin
        inject_state_error();
      end else if ($urandom_range(0, 1)) begin
        do_transition();
        init_in_scrap = (next_lc_state == DecLcStScrap);
      end
    end

    // Leave the state that the last iteration ended in
    cfg.err_inj.state_backdoor_err = 0;
    dut_init();
  endtask

  // Request a valid transition from lc_state, which leaves lc_ctrl in POST_TRANSITION
  local task do_transition();
    lc_ctrl_state_pkg::lc_token_t token_val = get_random_token();
    randomize_next_lc_state(dec_lc_state(lc_state));
    set_hashed_token();
    cfg.set_test_phase(LcCtrlWaitTransition);
    sw_transition_req(next_lc_state, token_val);
    cfg.set_test_phase(LcCtrlTransitionComplete);
  endtask

  // Corrupt the life cycle state register, which moves lc_ctrl to INVALID
  local task inject_state_error();
    sec_cm_base_if_proxy if_proxy =
        sec_cm_pkg::find_sec_cm_if_proxy("tb.dut.u_lc_ctrl_fsm.u_state_regs");

    if_proxy.inject_fault();
    wait_alert_trigger("fatal_state_error", .wait_complete(1));
    if (cfg.lc_ctrl_vif.lc_hw_debug_clr_o != On) begin
      `uvm_error(`gfn, $sformatf("lc_hw_debug_clr_o is %0s after a state error, expected On",
                                 cfg.lc_ctrl_vif.lc_hw_debug_clr_o.name))
    end
  endtask
endclass : lc_ctrl_hw_debug_vseq
