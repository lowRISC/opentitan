// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class rv_dm_base_vseq extends cip_base_vseq #(
    .RAL_T               (rv_dm_regs_reg_block),
    .CFG_T               (rv_dm_env_cfg),
    .COV_T               (rv_dm_env_cov),
    .VIRTUAL_SEQUENCER_T (rv_dm_virtual_sequencer)
  );
  `uvm_object_utils(rv_dm_base_vseq)
  `uvm_object_new

  // Configuration for running sequences
  rv_dm_mode_sequencer m_mode_sequencer;

  // Debugging is allowed in the TEST_UNLOCKED* and the RMA lifecycle states. It might also be
  // allowed in the DEV lifecycle state, which is called "late debug".
  //
  // This is enabled if either or both of the following are true:
  //
  //    - The otp_dis_rv_dm_late_debug_i pin (which is controlled by OTP) is MuBi8True.
  //    - The LATE_DEBUG_ENABLE register (controlled by SW) is MuBi32True.
  //
  // The variables below are designed to try out both ways for it to be enabled. The
  // late_debug_enable variable represents the OR of the other two.
  rand bit late_debug_enable;
  rand bit pin_disable_late_debug;
  rand bit reg_late_debug_enable;

  // This flag controls whether the pinmux_hw_debug_en_i signal is set to On. This determines
  // whether the JTAG interface is connected.
  rand bit pinmux_hw_debug_en;

  // This flag controls whether the lc_init_done_i signal is set to On.
  rand bit lc_init_done;

  // This flag controls whether the lc_hw_debug_clr_i signal is set to On.
  rand bit lc_hw_debug_clr;

  // This flag controls whether the lc_hw_debug_en_i signal is set to On. When late debug mode is
  // enabled (controlled by late_debug_enable), this controls whether debug is enabled.
  rand bit lc_hw_debug_en;

  // This flag controls whether the lc_dft_en_i signal is set to On. When late debug mode is
  // disabled (controlled by late_debug_enable), this controls whether debug is enabled.
  rand bit lc_dft_en;

  // This flag controls whether the scanmode_i signal is set to On, putting the JTAG TAP in the
  // debug module into testmode and controlling TCK and TRST_N with the system clock and reset,
  // instead of the signals in jtag_if
  rand bit scanmode;

  // This flag controls whether cheriot_ena_i selects the CHERIoT debug ROM and abstract commands.
  rand bit cheriot_ena;

  rand logic [NUM_HARTS-1:0]  unavailable;

  rand int unsigned tck_period_ps;

  constraint tck_period_ps_c {
    tck_period_ps dist {
      [100_000:200_000] :/ 1,  // 5-10MHz
      [200_001:420_000] :/ 1,  // 2.4-5MHz
      [420_001:1000_000] :/ 1  // 1-2.4MHz
    };
  }

  // A copy of cfg.get_en_scb_model() that is taken in pre_randomize() and used in some constraints
  local bit en_scb_model;

  // A constraint that disables scanmode. This is generally needed because scan mode breaks JTAG
  // access for the usual jtag_driver: the driver sees a different clock from the TAP and everything
  // quickly gets out of sync.
  //
  // A vseq that actually wants to exercise scanmode should override this constraint and turn it
  // back on.
  constraint no_scanmode_c {
    scanmode == 1'b0;
  }

  // A constraint that keeps the debug module in RV32I mode. CHERIoT vseqs override it.
  constraint no_cheriot_ena_c {
    cheriot_ena == 1'b0;
  }

  // A constraint that ensures debug is enabled. We will have sequences that wish to disable debug,
  // but they can do so by either disabling it in the middle of the sequence or by overriding this
  // constraint.
  constraint debug_enabled_c {
    lc_hw_debug_clr == 1'b0;
    lc_hw_debug_en == 1'b1;
    lc_init_done == 1'b1;
  }

  // A constraint that asserts pinmux_hw_debug_en_i will be On. Similarly to how it uses the
  // debug_enable_c constraint, rv_dm_base_vseq constrains pinmux_hw_debug_en so that JTAG is
  // connected. To see the disconnected case, a subclass can override this constraint.
  constraint pinmux_hw_debug_en_c {
    pinmux_hw_debug_en == 1'b1;
  }

  // TODO(#23096): Currently, the dft enable (used when late debug is enable is false) is hard-coded
  //               to match lc_hw_debug_en. This eventually needs to be separately controlled.
  constraint lc_dft_en_c {
    lc_dft_en == lc_hw_debug_en;
  }

  // TODO(#23096): We don't currently test the situation where late debug enable is false. We
  // should.
  constraint late_debug_enable_c {
    late_debug_enable == 1;
  }

  // If we are running without a scoreboard model then avoid setting the late_debug_enable register
  // to a value other than the default (false). The reason is that we have standard CSR check
  // sequences that, when there is no scoreboard, assert the value matches the reset value. This
  // doesn't work if we call set_late_debug_enable_with_reg(1) from dut_init.
  constraint no_reg_late_debug_enable_when_no_scb_c {
    en_scb_model == 1'b0 -> reg_late_debug_enable == 1'b0;
  }

  // A constraint to make sure that pin_disable_late_debug and reg_late_debug_enable correctly
  // implement the intent in the late_debug_enable bit.
  constraint late_debug_enable_split_c {
    late_debug_enable == pin_disable_late_debug || reg_late_debug_enable;
  }

  // SBA TL device sequence. Class member for more controllability.
  protected cip_tl_device_seq m_tl_sba_device_seq;

  // Handles for convenience.
  jtag_dtm_reg_block jtag_dtm_ral;
  jtag_dmi_reg_block jtag_dmi_ral;
  rv_dm_mem_reg_block tl_mem_ral;
  dv_base_reg_block dv_base_ral;

  function void pre_randomize();
    super.pre_randomize();
    en_scb_model = cfg.get_en_scb_model();
  endfunction

  virtual function void set_handles();
    super.set_handles();
    jtag_dtm_ral = cfg.m_jtag_dtm_ral;
    jtag_dmi_ral = cfg.jtag_dmi_ral;
    dv_base_ral = cfg.ral_models["rv_dm_mem_reg_block"];
    `downcast(tl_mem_ral,dv_base_ral);
  endfunction

  task pre_start();
    rv_dm_mode_seq mode_seq;
    bit strap_en = 1'b0;

    // Before starting, check that the virtual sequence has been configured
    if (m_mode_sequencer == null) `uvm_fatal(get_name(), "m_mode_sequencer not configured.")

`ifdef USE_DMI_INTERFACE
    // TODO: revisit this. In order to operate in DMI mode we need to assert `strap_en`.
    strap_en = 1'b1;
`endif

    mode_seq = rv_dm_mode_seq::type_id::create("mode_seq");
    mode_seq.m_has_lc_ctrl_signals = 1'b1;
    mode_seq.m_has_pinmux_signals = 1'b1;
    mode_seq.m_has_pwrmgr_signals = 1'b1;
    mode_seq.m_has_otp_ctrl_signals = 1'b1;
    mode_seq.m_has_scanmode = 1'b1;
    mode_seq.m_has_cheriot_ena = 1'b1;

    if (!mode_seq.randomize() with {
          // Signals from lc_ctrl //////////////////////////////////////////////////////////////////
          //
          // The lc_hw_debug_clr signal in the item is always given a valid lc_tx_t encoding that
          // match the bit value in the vseq.
          m_lc_hw_debug_clr == local::lc_hw_debug_clr;
          m_lc_hw_debug_clr_valid == 1;

          // We don't need to specify validity of the encoding for lc_hw_debug_en, lc_dft_en or
          // lc_init_done. The sequence will choose On for its items if the signal is true and an
          // arbitrary value other than On otherwise.
           m_lc_hw_debug_en == local::lc_hw_debug_en;
           m_lc_dft_en      == local::lc_dft_en;
           m_lc_init_done   == local::lc_init_done;

           // Set lc_escalate_en and lc_check_byp_en to Off. (Don't escalate; Don't claim a
           // life-cycle transition in rv_dm_dmi_gate)
           m_lc_escalate_en  == 1'b0;
           m_lc_check_byp_en == 1'b0;

           m_strap_en_override == 1'b0;

          // Signals from pinmux ///////////////////////////////////////////////////////////////////
          //
          // The sequence will choose On for the item's m_pinmux_hw_debug_en if the signal is true
          // and an arbitrary value other than On otherwise.
           m_pinmux_hw_debug_en == local::pinmux_hw_debug_en;

          // Signals from pwrmgr ///////////////////////////////////////////////////////////////////
           m_strap_en == local::strap_en;

          // Signals from otp_ctrl /////////////////////////////////////////////////////////////////
          //
          // The sequence will choose MuBi8True for m_otp_dis_rv_dm_late_debug in the generated
          // sequence item if the sequence variable is true and an arbitrary value other than
          // MuBi8True otherwise.
           m_otp_dis_rv_dm_late_debug == local::pin_disable_late_debug;

           // Scanmode signal
           //
           // The sequence will choose MuBi4True for m_scanmode if the signal is true and an
           // arbitrary value other than MuBi4True otherwise.
           m_scanmode == local::scanmode;

           // CHERIoT mode signal (same encoding as scanmode)
           m_cheriot_ena == local::cheriot_ena;
         }) begin
      `uvm_fatal(get_name(), "Failed to randomize mode sequence.")
    end

    mode_seq.start(m_mode_sequencer);

    cfg.rv_dm_vif.cb.unavailable <= unavailable;

    super.pre_start();
  endtask

  virtual task dut_init(string reset_kind = "HARD");
    super.dut_init();

    // If JTAG is connected, it might be that it was previously disconnected and we need to tell the
    // jtag driver (which monitors its internal state) to start again.
    //
    // Note that we also want to do this at the start of the simulation. If this doesn't happen, you
    // can end up in a situation where jtag_driver sees the posedge on trst_n (not yet connected)
    // and starts to run reset_internal_state. After a few cycles, the pinmux_hw_debug_en_i signal
    // makes it through u_pm_en_sync and the jtag interface gets connected to the DAP... for the
    // second half of the reset sequence.
    if (pinmux_hw_debug_en) begin
      cfg.m_jtag_agent_cfg.jtag_if_connected.trigger();
    end

    // Write the late debug enable register with the value that we chose in pre_start when
    // randomizing. If there is no scoreboard, check that reg_late_debug_enable is false (so we can
    // leave the register at its default value) and skip this step. See the note above
    // no_reg_late_debug_enable_when_no_scb_c for an explanation.
    if (!cfg.get_en_scb_model()) begin
      `DV_CHECK(!reg_late_debug_enable)
    end else begin
      set_late_debug_enable_with_reg(reg_late_debug_enable);
    end

    // TODO: Randomize the contents of the debug ROM & the program buffer once out of reset.
    if (pinmux_hw_debug_en) begin
      // We would like to do a DMI transaction here. If this vseq is the first with debug enabled,
      // the "enable" signal will need to make it through the a prim_lc_sync in the design before it
      // takes effect. Fortunately, we can see that this has happened by looking at the trst_n
      // signal: it will go high once everything has been connected. *That* signal is exposed
      // through jtag_mon_if in the tb, which is visible through the jtag agent's mon_vif interface.
      // Exit early if a system reset appears in the meantime.
`ifndef USE_DMI_INTERFACE
      fork begin : isolation_fork
        fork
          wait(cfg.m_jtag_agent_cfg.mon_vif.trst_n);
          wait(!cfg.clk_rst_vif.rst_n);
        join_any
        disable fork;
      end join
      if (!cfg.clk_rst_vif.rst_n) return;
`endif

      // "Activate" the DM to facilitate ease of testing, but only if not in scanmode (where the
      // JTAG driver won't work properly). This will exit early if there is a JTAG reset.
      if (!scanmode) begin
        csr_wr(.ptr(jtag_dmi_ral.dmcontrol.dmactive), .value(1), .blocking(1), .predict(1));
      end
    end
    // Start the SBA TL device seq.
    sba_tl_device_seq_start();
  endtask

  // Have scan reset also applied at the start.
  virtual task apply_reset(string kind = "HARD");
    cfg.m_jtag_agent_cfg.vif.set_tck_period_ps(tck_period_ps);
    fork
      if (kind inside {"HARD", "TRST"}) begin
        cfg.m_jtag_agent_cfg.vif.do_trst_n();
      end
      if (kind inside {"HARD", "SCAN"}) apply_scan_reset();
      cfg.clk_lc_rst_vif.apply_reset();
      super.apply_reset(kind);
    join
  endtask

  // Apply scan reset.
  virtual task apply_scan_reset();
    uint delay;
    `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(delay, delay inside {[0:1000]};) // ns
    #(delay * 1ns);
    cfg.rv_dm_vif.scan_rst_n_internal <= 1'b0;
    // Wait for core clock cycles.
    `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(delay, delay inside {[2:50]};) // cycles
    cfg.clk_rst_vif.wait_clks(delay);
    `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(delay, delay inside {[0:1000]};) // ns
    cfg.rv_dm_vif.scan_rst_n_internal <= 1'b1;
  endtask

  virtual task apply_resets_concurrently(int reset_duration_ps = 0);
    int trst_n_duration_ps = cfg.m_jtag_agent_cfg.vif.get_tck_period_ps() * $urandom_range(5, 20);
    cfg.rv_dm_vif.scan_rst_n_internal <= 1'b0;
    cfg.m_jtag_agent_cfg.vif.assert_test_reset();
    super.apply_resets_concurrently(dv_utils_pkg::max2(reset_duration_ps, trst_n_duration_ps));
    cfg.m_jtag_agent_cfg.vif.clear_test_reset();
    cfg.rv_dm_vif.scan_rst_n_internal <= 1'b1;
  endtask

  virtual task dut_shutdown();
    sba_tl_device_seq_stop();
  endtask

  // Spawns off a thread to auto-respond to incoming TL accesses on the SBA host interface.
  virtual task sba_tl_device_seq_start(int min_rsp_delay = 0,
                                       int max_rsp_delay = 80,
                                       int rsp_abort_pct = 25,
                                       int d_error_pct = 0,
                                       int d_chan_intg_err_pct = 0);
    m_tl_sba_device_seq = cip_tl_device_seq::type_id::create("m_tl_sba_device_seq");
    m_tl_sba_device_seq.min_rsp_delay = min_rsp_delay;
    m_tl_sba_device_seq.max_rsp_delay = max_rsp_delay;
    m_tl_sba_device_seq.rsp_abort_pct = rsp_abort_pct;
    m_tl_sba_device_seq.d_error_pct = d_error_pct;
    m_tl_sba_device_seq.d_chan_intg_err_pct = d_chan_intg_err_pct;
    `DV_CHECK_RANDOMIZE_FATAL(m_tl_sba_device_seq)
    `uvm_info(`gfn, "Started running m_tl_sba_device_seq", UVM_MEDIUM)
    fork m_tl_sba_device_seq.start(p_sequencer.tl_sba_sequencer_h); join_none
    // To ensure the seq above starts executing before the code following it starts executing.
    #0;
    // TODO: sba_tl_device_seq_disable_tlul_assert_host_sba_resp_svas();
  endtask

  // Stop running the m_tl_sba_device_seq seq.
  //
  // This is a no-op if the sequence is actually null (because we never completed dut_init, which
  // would have constructed the object),
  virtual task sba_tl_device_seq_stop();
    if (m_tl_sba_device_seq != null) begin
      m_tl_sba_device_seq.seq_stop();
      `uvm_info(`gfn, "Stopped running m_tl_sba_device_seq", UVM_MEDIUM)
    end
  endtask

  // Task forked off to disable TLUL host SBA assertions when injecting intg errors on the response
  // channel.
  virtual task sba_tl_device_seq_disable_tlul_assert_host_sba_resp_svas();
    fork
      begin: isolation_thread
        fork
          forever @m_tl_sba_device_seq.inject_d_chan_intg_err begin
            cfg.rv_dm_vif.disable_tlul_assert_host_sba_resp_svas =
                m_tl_sba_device_seq.inject_d_chan_intg_err;
          end
          m_tl_sba_device_seq.wait_for_sequence_state(UVM_FINISHED);
        join_any
        disable fork;
      end
    join_none
  endtask

  task read_dmcontrol(input bit backdoor, output dmcontrol_t value);
    uvm_reg_data_t raw;
    csr_rd(.ptr(jtag_dmi_ral.dmcontrol), .value(raw));
    value = dmcontrol_t'(raw);
  endtask

  // Tell rv_dm to request a halt, then "acknowledge" its forwarded request as the CPU after a few
  // cycles (hartsel=0 give a hart ID of 0 as we only have one hart).
  task request_halt();
    // The TLUL connection gets blocked by u_tlul_lc_gate_rom if there is an ndmreset signal. This
    // is confusing to debug, so use a backdoor read to check that it isn't currently set.
    dmcontrol_t dmcontrol_val;
    read_dmcontrol(.backdoor(1), .value(dmcontrol_val));
    if (!cfg.clk_rst_vif.rst_n) return;
    `DV_CHECK(!dmcontrol_val.ndmreset);

    csr_wr(.ptr(jtag_dmi_ral.dmcontrol.haltreq), .value(1));
    if (!cfg.clk_rst_vif.rst_n) return;
    `DV_CHECK_EQ(cfg.rv_dm_vif.cb.debug_req, 1)

    // Wait a short time (up to 10 cycles, but stopping early if there's a reset)
    fork begin : isolation_fork
      fork
        cfg.clk_rst_vif.wait_clks($urandom_range(0, 10));
        wait(!cfg.clk_rst_vif.rst_n);
      join_any
      disable fork;
    end join
    if (!cfg.clk_rst_vif.rst_n) return;

    csr_wr(.ptr(tl_mem_ral.halted), .value(0));
  endtask

  // Look to see whether we are currently in reset. If so, return immediately. If not, check whether
  // cfg.will_reset is set (showing that a higher-level sequence would like to inject a reset). If
  // so, allow the reset to be injected by pausing for a while without sending any CSR requests.
  //
  // In either reset situation, write 1 to the should_stop output argument so that a caller can
  // choose to stop afterwards.
  task spot_resets(output bit should_stop);
    should_stop = 1'b0;
    if (!cfg.clk_rst_vif.rst_n) begin
      should_stop = 1'b1;
      return;
    end
    if (cfg.stop_transaction_generators()) begin
      cfg.clk_rst_vif.wait_clks(CyclesWithNoAccessesThreshold * 2);
      should_stop = 1'b1;
    end
  endtask

  // Read the abstractcs register over DMI
  task read_abstractcs(output abstractcs_t value);
    uvm_reg_data_t raw;
    csr_rd(.ptr(jtag_dmi_ral.abstractcs), .value(raw));
    value = abstractcs_t'(raw);
  endtask

  function bit [31:0] bool_to_something(bit bool_val, int unsigned width, bit [31:0] true_val);
    bit [31:0] val;
    if (bool_val) begin
      val = true_val;
    end else begin
      `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(val, val != true_val; val >> width == 32'h0;)
    end
    return val;
  endfunction

  function prim_mubi_pkg::mubi32_t bool_to_mubi32_t(bit bool_val);
    return prim_mubi_pkg::mubi32_t'(bool_to_something(bool_val, 32, prim_mubi_pkg::MuBi32True));
  endfunction

  // Write to the late_debug_enable register with a t/f value matching bool_val.
  virtual task set_late_debug_enable_with_reg(bit bool_val);
    csr_wr(.ptr(ral.late_debug_enable), .value(bool_to_mubi32_t(bool_val)));
  endtask

  // Read the dtmcs register and check the dmistat field has the expected value, skipping the check
  // if the system is in reset.
  task check_dmistat(bit [1:0] expected_dmistat);
    uvm_reg_data_t rdata;
    bit [1:0]      dmistat_seen;

    csr_rd(.ptr(jtag_dtm_ral.dtmcs), .value(rdata));
    if (!cfg.clk_rst_vif.rst_n) return;

    dmistat_seen = get_field_val(jtag_dtm_ral.dtmcs.dmistat, rdata);
    if (dmistat_seen != expected_dmistat) begin
      `uvm_error(get_name(),
                 $sformatf("Unexpected dtmcs.dmistat. Was expecting b%02b but saw b%02b.",
                           expected_dmistat, dmistat_seen))
    end
  endtask

  // Check that the cmderr field in abstractcs is as expected, skipping the check if the system is
  // in reset.
  task check_cmderr(cmderr_e cmderr_exp);
    abstractcs_t abstractcs;
    read_abstractcs(abstractcs);
    if (cfg.clk_rst_vif.rst_n) `DV_CHECK_EQ(abstractcs.cmderr, cmderr_exp);
  endtask

  // Clear the cmderr field of abstractcs.
  task clear_cmderr();
    // To clear the field, we use uvm_reg_field.predict() to convince the model that it has an error
    // that needs clearing, then call uvm_reg_field.set() with 3'b111 to set desired value to zero
    // (passing 3'b111 rather than zero because the field is R/W1C), then finally call update.
    uvm_status_e status;

    `DV_CHECK_FATAL(jtag_dmi_ral.abstractcs.cmderr.predict(3'b111));
    jtag_dmi_ral.abstractcs.cmderr.set(3'b111);
    jtag_dmi_ral.abstractcs.update(.status(status));
    if (cfg.clk_rst_vif.rst_n) `DV_CHECK_EQ(status, UVM_IS_OK);
  endtask

  // Generate an abstract command that tries to read the specified register
  function command_t gen_read_register_cmd(bit [15:0] regno);
    command_t cmd;
    ac_ar_cmd_t ar_cmd = '0;

    ar_cmd.aarsize = 2; // Access lower 32 bits
    ar_cmd.aarpostincrement = 0;
    ar_cmd.postexec = 0;
    ar_cmd.transfer = 0;
    ar_cmd.write = 0;
    ar_cmd.regno = regno;

    cmd.cmdtype = AccessRegister;
    cmd.control = ar_cmd;
    return cmd;
  endfunction

  // Read the value of the ndmreset_pending_q flag.
  task get_ndmreset_pending(output bit rvalue);
    uvm_reg_data_t val;
    string path = "tb.dut.ndmreset_pending_q";

    `DV_CHECK(uvm_hdl_read(path, val));
    rvalue = val[0];
  endtask

  // Check that the ndmreset_pending_q signal in the design has the value we expect. If we are in
  // reset, this returns immediately.
  task check_ndmreset_pending(bit expected_value);
    bit seen_value;
    get_ndmreset_pending(seen_value);
    if (!cfg.clk_rst_vif.rst_n) return;
    `DV_CHECK_EQ(seen_value, expected_value);
  endtask

  // Clear the ndmreset_pending_q flag if it is currently set.
  task clear_pending_ndmreset();
    bit ndmreset_pending;
    get_ndmreset_pending(ndmreset_pending);
    if (!ndmreset_pending) return;

    // If rv_dm currently thinks an ndmreset is pending, it probably means that we're following a
    // vseq that set the ndmreset field in dmcontrol. To clear this, we need to set the ndmreset_ack
    // signal, which happens in response to a reset through rst_lc_ni. We add short waits after
    // changes to rst_lc_ni so that the signal can flow through some synchronisers. Skip this wait
    // if there is a system reset.
    fork begin : isolation_fork
      fork
        wait (!cfg.clk_rst_vif.rst_n);
        begin
          cfg.clk_lc_rst_vif.drive_rst_pin(1'b0);
          cfg.clk_rst_vif.wait_clks(8);
          cfg.clk_lc_rst_vif.drive_rst_pin(1'b1);
          cfg.clk_rst_vif.wait_clks(8);
        end
      join_any
      disable fork;
    end join
    if (!cfg.clk_rst_vif.rst_n) return;

    // This should now have cleared the pending reset flag. Make sure it is clear.
    check_ndmreset_pending(1'b0);
  endtask

  protected task upd_lc_hw_debug_en();
    rv_dm_mode_seq mode_seq = rv_dm_mode_seq::type_id::create("mode_seq");
    mode_seq.m_has_lc_ctrl_signals = 1'b1;

    if (!mode_seq.randomize() with {
          m_lc_hw_debug_clr == local::lc_hw_debug_clr;
          m_lc_hw_debug_clr_valid == 1;
          m_lc_hw_debug_en == local::lc_hw_debug_en;
          m_lc_dft_en == local::lc_dft_en;
          m_lc_init_done == local::lc_init_done;
          m_lc_check_byp_en == 1'b0;
          m_lc_escalate_en == 1'b0;
          m_strap_en_override == 1'b0;
        }) begin
      `uvm_fatal(get_name(), "Failed to randomize mode sequence.")
    end

    mode_seq.start(m_mode_sequencer);
  endtask

  protected task upd_pinmux_hw_debug_en();
    rv_dm_mode_seq mode_seq = rv_dm_mode_seq::type_id::create("mode_seq");
    mode_seq.m_has_pinmux_signals = 1'b1;

    if (!mode_seq.randomize() with {
           m_pinmux_hw_debug_en == local::pinmux_hw_debug_en;
         }) begin
      `uvm_fatal(get_name(), "Failed to randomize mode sequence.")
    end

    mode_seq.start(m_mode_sequencer);
  endtask


  // Set sequencers in the child vseq to match the ones used in this virtual sequence
  //
  // This extends a function from cip_base_vseq
  protected function void configure_child_vseq(uvm_sequence child_vseq);
    rv_dm_base_vseq rv_dm_child_vseq;

    super.configure_child_vseq(child_vseq);

    if (!$cast(rv_dm_child_vseq, child_vseq)) begin
      `uvm_fatal(get_full_name(), "Cannot configure child that is not an rv_dm_base_vseq.")
    end

    rv_dm_child_vseq.m_mode_sequencer = m_mode_sequencer;
  endfunction

endclass : rv_dm_base_vseq
