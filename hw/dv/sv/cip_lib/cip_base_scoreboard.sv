// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class cip_base_scoreboard #(type RAL_T = dv_base_reg_block,
                            type CFG_T = cip_base_env_cfg,
                            type COV_T = cip_base_env_cov)
                            extends dv_base_scoreboard #(RAL_T, CFG_T, COV_T);
  `uvm_component_param_utils(cip_base_scoreboard #(RAL_T, CFG_T, COV_T))

  // TLM fifos to pick up the packets
  uvm_tlm_analysis_fifo #(tl_channels_e) tl_dir_fifos[string];
  uvm_tlm_analysis_fifo #(tl_seq_item)   tl_a_chan_fifos[string];
  uvm_tlm_analysis_fifo #(tl_seq_item)   tl_d_chan_fifos[string];

  // Alert_fifo to notify scb if DUT sends an alert
  uvm_tlm_analysis_fifo #(alert_seq_item) alert_fifos[string];

  // EDN fifo
  uvm_tlm_analysis_fifo #(push_pull_item#(.DeviceDataWidth(EDN_DATA_WIDTH))) edn_fifos[];

  mem_model#() exp_mem[string];

  // Holds the information related to expected alerts.
  typedef struct packed {
    bit expected;
    bit is_fatal;
    int max_delay;
  } expected_alert_t;

  // This holds alerts to be added to the expected_alert array: incoming expectations
  // are placed in this queue before going into the expected_alert since we would need
  // to fork a thread within a function since there needs to be a wait before determining
  // how they need to be handled. A fork with delays within a function has given some
  // trouble so it is best to avoid it.
  //
  // This queue holds alerts since they are received in set_exp_alert and when they are handled
  // in process_set_exp_alerts.
  expected_alert_t exp_alert_q[string][$];

  // This event is used to notify process_set_exp_alerts there are alerts to be handled.
  event new_exp_alert;
  bit ignore_exp_alert = 0;

  // alert checking related parameters
  bit do_alert_check = 1;
  bit check_alert_sig_int_err = 1;

  // A map from alert name to a flag that says the alert is currently in the middle of a handshake.
  //
  // This gets asserted when the scoreboard sees a sequence item that reports the start of an alert
  // (after alert_p goes high). Synchronisation in alert_if means that this is delayed by three
  // cycles from the time an alert sender asserts its alert_p output.
  //
  // The flag gets cleared again after ack_p drops (reported by a sequence item sent to
  // process_alert), after fixing up the timing with the wait_for_ending_alert_handshakes task. The
  // flag gets cleared on the first cycle that the FSM is in Pause0. This is the cycle after the
  // final cycle in AlertHsPhase2, when any pending alert in the sender would be cleared.
  protected bit under_alert_handshake[string];

  // A map from alert name to the extra time to wait after seeing ack_p drop before we expect the
  // corresponding prim_alert_sender FSM to get to the Pause0 state. Set this with the
  // set_alert_ack_to_pause0_cycles() function. If this has not been set, the scoreboard will use
  // std_alert_ack_to_pause0_cycles, which has been calculated for the most common case: an
  // asynchronous alert.
  local int unsigned m_alert_ack_to_pause0_cycles[string];

  // When a sequence item is seen in process_alert to report a drop in ack_p, it arrives three
  // cycles after the raw ack_p signal has dropped on the interface (because the signal is monitored
  // through the interface's monitor_cb which itself is fed by the signal delayed by two cycles).
  //
  // The prim_alert_sender for alert decodes the differential signal with an instance of
  // prim_diff_decode, which injects two cycles of delay. As such, the sequence item is seen on the
  // third cycle after the ack_p drop, which is the last cycle that the FSM's state_q is
  // AlertHsPhase2.
  //
  // The default value (0) means that under_alert_handshake is cleared at the next negedge, so a
  // write to ALERT_TEST from the first cycle in Pause0 onwards is expected to trigger an alert.
  localparam int unsigned std_alert_ack_to_pause0_cycles = 0;

  // A map from alert name to a cycle count of the time until the alert's value in
  // under_alert_handshake should be cleared. This gets set in process_alert when it sees ack_p drop
  // then is decremented and then cleared by wait_for_ending_alert_handshake_between_resets().
  local int unsigned m_cycles_before_alert_sender_idle[string];

  // An event that is triggered by process_alert when it sees the ack_p signal drop. This triggers
  // wait_for_ending_alert_handshake_between_resets() if that task is currently idle.
  local event        m_alert_saw_ack_drop;

  expected_alert_t expected_alert[string];
  int alert_count[string];

  // intg check
  bit en_d_user_intg_chk = 1;

  // ecc error expected
  bit ecc_error_addr[bit [AddrWidth - 1 : 0]];

  // covergroups
  tl_errors_cg_wrap   tl_errors_cgs_wrap[string];
  tl_intg_err_cg_wrap tl_intg_err_cgs_wrap[string];
  tl_intg_err_mem_subword_cg_wrap tl_intg_err_mem_subword_cgs_wrap[string];

  `uvm_component_new

  virtual function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    foreach (cfg.m_tl_agent_cfgs[i]) begin
      tl_a_chan_fifos[i] = new({"tl_a_chan_fifo_", i}, this);
      tl_d_chan_fifos[i] = new({"tl_d_chan_fifo_", i}, this);
      tl_dir_fifos[i] = new({"tl_dir_fifo_", i}, this);
    end
    foreach(cfg.list_of_alerts[i]) begin
      string alert_name = cfg.list_of_alerts[i];
      alert_fifos[alert_name] = new($sformatf("alert_fifo[%s]", alert_name), this);
    end
    edn_fifos = new[cfg.num_edn];
    foreach (cfg.m_edn_pull_agent_cfgs[i]) begin
      edn_fifos[i] = new($sformatf("edn_fifos[%0d]", i), this);
    end
    foreach (cfg.m_tl_agent_cfgs[i]) begin
      exp_mem[i] = mem_model#()::type_id::create({"exp_mem_", i}, this);
    end

    foreach (cfg.ral_models[ral_name]) begin
      bit has_unmapped  = (cfg.ral_models[ral_name].unmapped_addr_ranges.size > 0);
      bit has_csr       = cfg.ral_models[ral_name].has_csrs();
      bit has_mem       = (cfg.ral_models[ral_name].get_num_memories() > 0);
      bit has_mem_byte_access_err;
      bit has_wo_mem;
      bit has_ro_mem;

      if (has_mem) begin
        get_all_mem_attrs(cfg.ral_models[ral_name], has_mem_byte_access_err, has_wo_mem,
                          has_ro_mem);
      end
      if (cfg.en_tl_err_cov) begin
        tl_errors_cgs_wrap[ral_name] = new($sformatf("tl_errors_cgs_wrap[%0s]", ral_name));
        if (!has_csr) begin
          tl_errors_cgs_wrap[ral_name].tl_errors_cg.cp_csr_size_err.option.weight = 0;
          tl_errors_cgs_wrap[ral_name].tl_errors_cg.cp_csr_size_err.option.at_least = 0;
        end
        if (!has_unmapped) begin
          tl_errors_cgs_wrap[ral_name].tl_errors_cg.cp_unmapped_err.option.weight = 0;
          tl_errors_cgs_wrap[ral_name].tl_errors_cg.cp_unmapped_err.option.at_least = 0;
        end
        if (!has_mem_byte_access_err) begin
          tl_errors_cgs_wrap[ral_name].tl_errors_cg.cp_mem_byte_access_err.option.weight = 0;
          tl_errors_cgs_wrap[ral_name].tl_errors_cg.cp_mem_byte_access_err.option.at_least = 0;
        end
        if (!has_wo_mem) begin
          tl_errors_cgs_wrap[ral_name].tl_errors_cg.cp_mem_wo_err.option.weight = 0;
          tl_errors_cgs_wrap[ral_name].tl_errors_cg.cp_mem_wo_err.option.at_least = 0;
        end
        if (!has_ro_mem) begin
          tl_errors_cgs_wrap[ral_name].tl_errors_cg.cp_mem_ro_err.option.weight = 0;
          tl_errors_cgs_wrap[ral_name].tl_errors_cg.cp_mem_ro_err.option.at_least = 0;
        end

      end
      if (cfg.en_tl_intg_err_cov) begin
        if (has_mem) begin
          tl_intg_err_mem_subword_cgs_wrap[ral_name] = new(
              $sformatf("tl_intg_err_mem_subword_cgs_wrap[%0s]", ral_name));
        end

        tl_intg_err_cgs_wrap[ral_name] = new($sformatf("tl_intg_err_cgs_wrap[%0s]", ral_name));
        if (!has_mem || !has_csr) begin
          tl_intg_err_cgs_wrap[ral_name].tl_intg_err_cg.cp_is_mem.option.weight = 0;
          tl_intg_err_cgs_wrap[ral_name].tl_intg_err_cg.cp_is_mem.option.at_least = 0;
        end
      end
    end
  endfunction

  virtual task run_phase(uvm_phase phase);
    super.run_phase(phase);
    fork
      process_tl_fifos();
      if (cfg.list_of_alerts.size()) process_alert_fifos();
      if (cfg.list_of_alerts.size()) check_alerts();
      if (cfg.list_of_alerts.size()) process_set_exp_alerts();
      if (cfg.list_of_alerts.size()) wait_for_ending_alert_handshakes();
    join_none
  endtask

  task process_tl_fifos();
    foreach (cfg.m_tl_agent_cfgs[i]) begin
      automatic string ral_name = i;
      process_tl_fifo(i, tl_dir_fifos[i], tl_a_chan_fifos[i], tl_d_chan_fifos[i]);
    end
  endtask

  task process_tl_fifo(string ral_name,
                       uvm_tlm_analysis_fifo #(tl_channels_e) dir_fifo,
                       uvm_tlm_analysis_fifo #(tl_seq_item) a_chan_fifo,
                       uvm_tlm_analysis_fifo #(tl_seq_item) d_chan_fifo);
    tl_channels_e dir;
    tl_seq_item   item;

    fork
      forever begin
        dir_fifo.get(dir);
        case (dir)
          AddrChannel: begin
            `DV_CHECK_FATAL(a_chan_fifo.try_get(item),
                            "dir_fifo pointed at A channel, but a_chan_fifo empty")
            process_tl_a_item(ral_name, item);
          end

          DataChannel: begin
            `DV_CHECK_FATAL(d_chan_fifo.try_get(item),
                            "dir_fifo pointed at D channel, but d_chan_fifo empty")
            process_tl_d_item(ral_name, item);
          end

          default: `uvm_fatal(`gfn, "Invalid entry in dir_fifo")
        endcase
      end
    join_none
  endtask

  task process_tl_a_item(string ral_name, tl_seq_item item);
    `uvm_info(`gfn, $sformatf("received tl a_chan item: %0s", item.convert2string()), UVM_HIGH)

    if (cfg.en_scb_tl_err_chk) begin
      if (predict_tl_err(item, AddrChannel, ral_name)) return;
    end
    if (!cfg.get_en_scb_model()) return;

    process_tl_access(item, AddrChannel, ral_name);
  endtask

  task process_tl_d_item(string ral_name, tl_seq_item item);
    `uvm_info(`gfn, $sformatf("received tl d_chan item: %0s", item.convert2string()), UVM_HIGH)

    if (cfg.en_scb_tl_err_chk) begin
      // check tl packet integrity
      if (!item.is_ok()) begin
        `uvm_error(`gfn,
                   $sformatf("a_source: 0x%0h & d_source: 0x%0h mismatch",
                             item.a_source, item.d_source))
      end
      if (predict_tl_err(item, DataChannel, ral_name)) return;
    end
    if (cfg.en_scb_mem_chk && is_mem_addr(item.a_addr, cfg.ral_models[ral_name])) begin
      if (item.is_write()) begin
        process_mem_write(item, ral_name);
      end else begin
        process_mem_read(item, ral_name);
      end
    end

    if (!cfg.get_en_scb_model()) return;

    if (!item.is_write()) begin
      uvm_reg_map map = cfg.ral_models[ral_name].get_default_map().get_root_map();
      uvm_reg csr = map.get_reg_by_offset(item.a_addr);
      if (csr != null) begin
        dv_base_reg dv_reg;
        `downcast(dv_reg, csr)
        do_read_check(dv_reg, item);
      end
    end
    process_tl_access(item, DataChannel, ral_name);
  endtask

  // This function implements the generic read checks, any TB can override this method to
  // expand the checks further
  virtual function void do_read_check(dv_base_reg dv_reg, tl_seq_item item);
    uvm_reg_data_t pred_mask = dv_reg.get_predicted_mask();
    `DV_CHECK_EQ(dv_reg.get_mirrored_value() & pred_mask,
                 item.d_data & pred_mask,
                 $sformatf("Register read data for %0s (qualified by prediction mask %0h)",
                           dv_reg.get_full_name(),
                           pred_mask))
  endfunction

  virtual task process_alert_fifos();
    foreach (alert_fifos[i]) begin
      automatic string alert_name = i;
      fork
        forever begin
          alert_seq_item item;
          alert_fifos[alert_name].get(item);
          `uvm_info("alert_item",
                    $sformatf("[cfg.get_en_scb_model()=%0d] - Received alert_item: \n%0s",
                              cfg.get_en_scb_model(), item.sprint),
                    UVM_DEBUG)
          if (!cfg.get_en_scb_model()) continue;
          if (item.m_trans_type == AlertSigTrans && !item.m_ping_timeout &&
              item.m_alert_handshake_sta inside {AlertReceived, AlertAckComplete}) begin
            process_alert(alert_name, item);
          // IP level alert protocol does not drive any sig_int_err or ping response.
          // However, `lpg_en` or `alert_init` will trigger signal integrity error, user can
          // disable signal integrity checking via `check_alert_sig_int_err` flag.
          end else if (check_alert_sig_int_err && item.m_trans_type == AlertIntFail) begin
            `uvm_error("alert_item",
                       $sformatf("alert %s has unexpected signal int error", alert_name))
          end else if (item.m_ping_timeout && cfg.en_scb_ping_chk == 1) begin
            `uvm_error("alert_item",
                       $sformatf("alert %s has unexpected timeout error", alert_name))
          end
        end
      join_none
    end
  endtask

  // Called at the start of each alert handshake. The default implementation depends on the
  // do_alert_check flag. If that is set, it checks that an alert is expected (by checking
  // expected_alert[alert_name].expected).
  virtual function void on_alert(string alert_name, alert_seq_item item);
    if (do_alert_check) begin
      `DV_CHECK_EQ(expected_alert[alert_name].expected, 1,
                   $sformatf("alert %0s triggered unexpectedly", alert_name))
    end
  endfunction

  // this function check if the triggered alert is expected
  // to turn off this check, user can set `do_alert_check` to 0
  virtual function void process_alert(string alert_name, alert_seq_item item);
    if (!(alert_name inside {cfg.list_of_alerts})) begin
      `uvm_fatal(`gfn, $sformatf("alert_name %0s is not in cfg.list_of_alerts!", alert_name))
    end

    `uvm_info("seen_alert_item",
              $sformatf("alert %0s detected, alert_status is %s",
                        alert_name, item.m_alert_handshake_sta.name()),
              UVM_DEBUG)
    if (item.m_alert_handshake_sta == AlertReceived) begin
      under_alert_handshake[alert_name] = 1;
      on_alert(alert_name, item);
      ++alert_count[alert_name];
    end else begin
      int unsigned cycle_delay;

      if (!cfg.under_reset && under_alert_handshake[alert_name] == 0) begin
        `uvm_error(`gfn, $sformatf("alert %0s is not received!", alert_name))
      end

      // Compute the number of cycles that should be added before dropping under_alert_handshake.
      if (m_alert_ack_to_pause0_cycles.exists(alert_name)) begin
        cycle_delay = m_alert_ack_to_pause0_cycles[alert_name];
      end else begin
        cycle_delay = std_alert_ack_to_pause0_cycles;
      end

      // Queue up a delay of cycle_delay cycles, starting at the next negative edge of the clock.
      // Note that this is a positive amount of time even if cycle_delay=0 (because we're currently
      // at the positive edge of the clock).
      //
      // This timing ensures that the under_alert_handshake flag changes strictly between the times
      // it is sampled (in e.g. scoreboards that want to know whether a write to ALERT_TEST will
      // trigger an alert).
      m_cycles_before_alert_sender_idle[alert_name] = cycle_delay;
      ->m_alert_saw_ack_drop;
    end
  endfunction

  // Maintain the m_cycles_before_alert_sender_idle map for an alert that we are tracking and clear
  // under_alert_handshake[alert_name] as necessary.
  //
  // This task expects to run between resets and be killed when a reset is asserted.
  //
  // Arguments:
  //
  //   alert_name: The name of the alert, which is also the key into the various associative arrays
  //               for different alerts.
  //
  //   alert_vif:  The virtual interface for the alert
  local task wait_for_ending_alert_handshake_between_resets(string  alert_name,
                                                            virtual alert_if alert_vif);
    forever begin
      // If we aren't currently tracking cycles for alert_name, wait until m_alert_saw_ack_drop
      // gets triggered (immediately after process_alert has set a value in that map).
      if (!m_cycles_before_alert_sender_idle.exists(alert_name)) begin
        @m_alert_saw_ack_drop;
        if (m_cycles_before_alert_sender_idle.size() == 0) begin
          `uvm_fatal("empty_alert_list", "m_alert_saw_ack_drop event triggered when map empty.")
        end

        // Is there now an entry for alert_name? If not, go back around the loop (which will wait
        // for m_alert_saw_ack_drop again)
        if (!m_cycles_before_alert_sender_idle.exists(alert_name)) continue;

        // Since there is now an entry for alert_name, that alert has just been seen. This means
        // that process_alert was called, because an item has been pushed onto the corresponding
        // alert fifo. *That* happens on the posedge of the clock (which is the time that the
        // monitor reports the alert).
        //
        // In this task, we work on the negedge of the clock. This avoids any races and lets us
        // guarantee that under_alert_handshake[alert_name] will have the correct value when read on
        // any posedge of the clock.
        @(negedge alert_vif.clk);
      end

      // At this point, we are at the negedge of the clock. If the alert we are tracking has an
      // entry in m_cycles_before_alert_sender_idle, we need to reason about the alert.
      if (m_cycles_before_alert_sender_idle.exists(alert_name)) begin
        int unsigned old_value = m_cycles_before_alert_sender_idle[alert_name];
        int unsigned new_value = old_value - 1;

        if (old_value == 0) begin
          // If old_value is zero then there is no more time to wait. Clear the
          // under_alert_handshake flag and remove alert_name from
          // m_cycles_before_alert_sender_idle.
          under_alert_handshake[alert_name] = 0;
          m_cycles_before_alert_sender_idle.delete(alert_name);
        end else begin
          // If old_value is positive, decrement the value to represent the time that is about to
          // elapse up to the next negedge.
          m_cycles_before_alert_sender_idle[alert_name] = new_value;
        end
      end

      // Consume one cycle of time by waiting until the next negedge on the alert interface.
      @(negedge alert_vif.clk);
    end
  endtask

  // Maintain the m_cycles_before_alert_sender_idle map for all alerts, clearing values in
  // under_alert_handshake as appropriate.
  //
  // This task expects to run between resets and be killed when a reset is asserted. It is only run
  // when there is at least one alert agent.
  local task wait_for_all_ending_alert_handshakes_between_resets();
    fork : isolation_fork begin
      foreach (cfg.m_alert_agent_cfgs[alert_name]) begin
        automatic string alert_name_ = alert_name;
        automatic virtual alert_if alert_vif_ = cfg.m_alert_agent_cfgs[alert_name].vif;
        fork wait_for_ending_alert_handshake_between_resets(alert_name_, alert_vif_); join_none
      end
      wait fork;
    end join
  endtask

  // Maintain the m_cycles_before_alert_sender_idle for all alerts, clearing values in
  // under_alert_handshake as appropriate.
  //
  // If there is not at least one alert agent, this task will return immediately.
  local task wait_for_ending_alert_handshakes();
    if (!cfg.m_alert_agent_cfgs.size()) return;
    forever begin
      fork : isolation_fork begin
        fork
          wait_for_all_ending_alert_handshakes_between_resets();
          wait(cfg.under_reset);
        join_any
        disable fork;
      end join
      wait(!cfg.under_reset);
    end
  endtask

  virtual function int get_alert_count(string alert_name);
    return alert_count[alert_name];
  endfunction

  // This task checks if expected alert is triggered within certain clock cycles.
  // If alert is fatal it will expect alert handshakes until reset, otherwise it will clear
  // expected_alert's expected flag when check is finished.
  virtual task check_alerts();
    foreach (cfg.list_of_alerts[i]) begin
      automatic string alert_name = cfg.list_of_alerts[i];
      fork
        forever begin
          alert_agent_cfg agent_cfg = cfg.m_alert_agent_cfgs[alert_name];

          // The alert_due_to_ping variable will be set by check_alert_triggered if an alert it sees
          // is a ping response. When handling a non-fatal alert, the scoreboard should clear
          // expected_alert[alert_name].expected when it sees an alert that is not a ping response.
          bit alert_due_to_ping;

          // The seen_reset variable will be set by check_alert_triggered if the task finishes
          // early because it detects a reset.
          bit seen_reset;

          // When expected_alert[alert_name] becomes high, we want to wait for an alert to come out.
          // This only makes sense when neither the block nor the alert interface is in reset.
          // Check the reset pins as well as cfg.under_reset, which only follows them later:
          // check_alert_triggered returns at once while either pin is low.
          wait(expected_alert[alert_name].expected == 1 &&
               !cfg.under_reset &&
               cfg.clk_rst_vif.rst_n &&
               agent_cfg.vif.rst_n);

          if (expected_alert[alert_name].is_fatal) begin
            // Because this alert is fatal, we expect it to re-trigger forever until reset is
            // asserted.
            forever begin
              // Wait for an alert to be reported, or a reset to be seen. The value of the
              // alert_due_to_ping output variable isn't actually used for fatal alerts: we won't be
              // clearing the expected alert either way.
              check_alert_triggered(alert_name, alert_due_to_ping, seen_reset);

              // If check_alert_triggered returned because of a reset for the interface or the
              // block, break from the forever loop. We'll end up waiting for both resets to be
              // cleared at the start of the next iteration of the outer loop.
              if (seen_reset) break;

              // Wait for the alert handshake to finish (this takes an ack from the alert receiver,
              // and then for each side to drop their signals in turn)
              //
              // Drop out early if the block or interface goes into reset.
              wait(under_alert_handshake[alert_name] == 0 ||
                   cfg.under_reset || !cfg.clk_rst_vif.rst_n || !agent_cfg.vif.rst_n);

              // If the block or interface has gone into reset, break from the forever loop. As with
              // the break statement above, this will go to the next iteration of the outer loop,
              // which will start by waiting for the end of both resets.
              if (cfg.under_reset || !cfg.clk_rst_vif.rst_n || !agent_cfg.vif.rst_n) break;
            end
          end else begin
            // Wait for an alert to be reported or a reset to be seen.
            check_alert_triggered(alert_name, alert_due_to_ping, seen_reset);

            if (!seen_reset) begin
              // If a reset has not been seen, an alert has been reported. Was it a ping response?
              if (!alert_due_to_ping) begin
                // Since the alert is not a ping response, we should clear the expected flag for
                // expected_alert[alert_name]: we've now seen that (non-fatal) alert.
                expected_alert[alert_name].expected = 0;
              end else begin
                // Since the alert *is* due to a ping, we need to wait until the ping finishes. We
                // won't clear the expected flag: the genuine alert is still expected.
                wait (!agent_cfg.active_ping);
              end
            end
          end
        end
      join_none
    end
  endtask

  // Wait for count negative edges of each clock (waiting for the slower of the two). This returns
  // after that many clocks have been seen or if the reset is asserted on either interface.
  //
  // This task is safe to kill at any time.
  task wait_slower_n_cycles(int unsigned         count,
                            virtual clk_rst_if   clk_rst_vif,
                            virtual alert_if     alert_vif);
    fork : isolation_fork begin
      fork
        // This is the main process of the task: it waits count clocks on each interface, using
        // fork/join to wait until the slower one is finished.
        fork
          clk_rst_vif.wait_n_clks(count);
          repeat (count) @(negedge alert_vif.clk);
        join
        // These two processes wait for a reset to be asserted on one of the interfaces
        wait (!clk_rst_vif.rst_n);
        wait (!alert_vif.rst_n);
      join_any

      // At this point, there have either been count negative edges of each clock or one of the
      // resets has been asserted. Kill the other processes that are waiting.
      disable fork;
    end join
  endtask

  // Check that an alert is actually triggered in the expected time.
  //
  // This exits early (setting seen_reset) if it sees a reset on either the main clock interface or
  // the alert interface.
  //
  //   - alert_name:        The alert to check
  //
  //   - alert_due_to_ping: This output variable is set if the alert was triggered to respond to a
  //                        ping (so caller shouldn't clear expected_alert[alert_name].expected).
  //
  //   - seen_reset:        This output variable is set if we see a reset on either the main clock
  //                        interface or on the alert interface.
  local task check_alert_triggered(string     alert_name,
                                   output bit alert_due_to_ping,
                                   output bit seen_reset);
    alert_agent_cfg agent_cfg = cfg.m_alert_agent_cfgs[alert_name];

    // A snapshot of the number of ping requests that have been seen when this task starts.
    int unsigned ping_count = agent_cfg.ping_count;

    // The maximum number of cycles that are allowed to elapse before the agent sees the alert.
    //
    // - ALERT_B2B_DELAY is the idle time between two back-to-back alert handshakes on the
    //   interface.
    //
    // - max_delay is the maximum time between the event that caused this task to be started and the
    //   alert being handed to the prim_alert_sender.
    //
    // - Finally, the +1 is to give one extra negedge clock to avoid historically seen race
    //   conditions.
    int unsigned max_cycles_til_alert = (alert_agent_pkg::ALERT_B2B_DELAY +
                                         expected_alert[alert_name].max_delay +
                                         1);

    // If the alert happens when we are in the middle of a ping handshake, wait until we are out of
    // ping.
    wait(!agent_cfg.under_ping_handshake && !agent_cfg.under_ping_handshake_ph_2);

    // Wait up to max_cycles_til_alert. On every cycle of the alert interface (which may not be
    // synchronised to cfg.clk_rst_vif), check whether an alert has been asserted. If so, drop out
    // and kill the waiting thread.
    fork : isolation_fork begin
      fork
        begin
          wait_slower_n_cycles(max_cycles_til_alert,
                               cfg.clk_rst_vif,
                               agent_cfg.vif);
          seen_reset = !(cfg.clk_rst_vif.rst_n && agent_cfg.vif.rst_n);
        end
        forever begin
          @(negedge agent_cfg.vif.clk);
          if (under_alert_handshake[alert_name]) break;
        end
      join_any
      disable fork;
    end join

    // Is the agent under an alert handshake? If so, it was asserted in time
    if (under_alert_handshake[alert_name]) return;

    // If either the agent's interface or clk_rst_vif is under reset, return immediately. (This will
    // be reflected in cfg.under_reset, but we are accessing signals directly, so there are race
    // conditions if we assume that has already been updated).
    if (!cfg.clk_rst_vif.rst_n || !agent_cfg.vif.rst_n) return;

    // Ignore the alert if it's due to a ping by checking if there's been a ping since the
    // check started
    if (ping_count != agent_cfg.ping_count) begin
      alert_due_to_ping = 1;
      return;
    end

    // Ignore the alert if the scoreboard is disabled or if the alert is not fatal and the ignore
    // alert bit is set.
    if (!cfg.get_en_scb_model() || (ignore_exp_alert && !expected_alert[alert_name].is_fatal)) return;

    `uvm_error(get_full_name(),
               $sformatf({"Waited %0d cycles but did not see alert %0s. ",
                          "(Max wait calculated ALERT_B2B_DELAY + max_delay + 1 = %0d + %0d + 1)"},
                         max_cycles_til_alert,
                         alert_name,
                         alert_agent_pkg::ALERT_B2B_DELAY,
                         expected_alert[alert_name].max_delay))
  endtask

  // This function is used for individual IPs to set when they expect certain alert to trigger
  // - Input alert_name is the full name of the alert listed in LIST_OF_ALERTS.
  // - Input is_fatal, if set, expects to continuously trigger alert request until reset is
  //   asserted.
  // - Input max_delay can be used when user could not predict the exact time when alert triggered.
  //   This input allows alert to trigger anytime between 0 to `max_delay` clock cycles. However,
  //   please do not use this variable if there is any ongoing alert handshake, because if using
  //   max_delay, we cannot accurately predict if two alerts are merged or not.
  virtual function void set_exp_alert(string alert_name, bit is_fatal = 0, int max_delay = 4);
    if (!(alert_name inside {cfg.list_of_alerts})) begin
      `uvm_fatal(`gfn, $sformatf("alert_name %0s is not in cfg.list_of_alerts!", alert_name))
    end
    `uvm_info(`gfn, $sformatf("Pushing expected alert with: is_fatal=%0d | max_delay=%0d",
                              is_fatal, max_delay), UVM_DEBUG)
    exp_alert_q[alert_name].push_back(expected_alert_t'{1, is_fatal, max_delay});
    // Notify process_set_exp_alerts there is work to do.
    ->new_exp_alert;
  endfunction

  // Handle incoming expected alerts.
  virtual task process_set_exp_alerts();
    forever begin
      int num_alerts = 0;
      @new_exp_alert;
      @cfg.clk_rst_vif.cbn;
      foreach (exp_alert_q[alert_name]) begin
        while (exp_alert_q[alert_name].size() > 0) begin
          expected_alert_t exp_alert = exp_alert_q[alert_name].pop_front();
          ++num_alerts;
          if (under_alert_handshake[alert_name] || expected_alert[alert_name].expected) begin
            `uvm_info(`gfn, $sformatf(
                      {"Current %0s status: under_alert_handshake=%0b, exp_alert=%0b, ",
                       "request ignored"},
                      alert_name,
                      under_alert_handshake[alert_name],
                      expected_alert[alert_name].expected
                      ), UVM_MEDIUM)
          end else begin
            `uvm_info(`gfn, $sformatf(
                      "alert %0s is expected to trigger, fatal=%0d, delay %0d", alert_name,
                       exp_alert.is_fatal, exp_alert.max_delay), UVM_MEDIUM)
            expected_alert[alert_name] = '{1, exp_alert.is_fatal, exp_alert.max_delay};
          end
        end
      end
      `DV_CHECK_NE(num_alerts, 0, "Expected some alerts received")
    end
  endtask

  // task to process tl access
  virtual task process_tl_access(tl_seq_item item, tl_channels_e channel, string ral_name);
    `uvm_fatal(`gfn, "this method is not supposed to be called directly!")
  endtask

  virtual task process_mem_write(tl_seq_item item, string ral_name);
    uvm_reg_addr_t addr = cfg.ral_models[ral_name].get_normalized_addr(item.a_addr);
    if (!cfg.under_reset)  exp_mem[ral_name].write(addr, item.a_data, item.a_mask);
  endtask

  // Return a dv_base_mem for a memory at addr in block (with the default map's root map)
  //
  // Note that this doesn't normalise addr (on the basis that the caller probably wants the
  // normalised address too).
  //
  // This function will always return a dv_base_mem handle and only returns null if it has just
  // generated a uvm_error.
  protected function dv_base_mem get_mem_at_addr(dv_base_reg_block block, uvm_reg_addr_t addr);
    uvm_mem     raw_mem = block.get_default_map().get_root_map().get_mem_by_offset(addr);
    dv_base_mem mem;

    if (raw_mem == null) begin
      `uvm_error("no_mem",
                 $sformatf("Cannot find memory at offset 0x%0h in register block '%0s'.",
                           addr, block.get_name()))
      return null;
    end

    if (!$cast(mem, raw_mem)) begin
      `uvm_error("base_mem",
                 $sformatf({"The memory at offset 0x%0h ",
                            "in register block '%0s' is not a dv_base_mem."},
                           addr, block.get_name()))
      return null;
    end

    return mem;
  endfunction

  virtual task process_mem_read(tl_seq_item item, string ral_name);
    dv_base_reg_block block;
    uvm_reg_addr_t    norm_addr;
    dv_base_mem       mem;

    if (cfg.under_reset) return;

    block     = cfg.ral_models[ral_name];
    norm_addr = block.get_normalized_addr(item.a_addr);
    mem       = get_mem_at_addr(block, norm_addr);

    // Return gracefully if mem is null. get_mem_at_addr() will have just generated a uvm_error.
    if (mem == null) return;

    if (mem.get_access() == "RW") begin
      mem_compare(ral_name, norm_addr, item);
    end
  endtask

  virtual function void mem_compare(string ral_name, uvm_reg_addr_t addr, tl_seq_item item);
    exp_mem[ral_name].compare(addr, item.d_data, item.a_mask);
  endfunction

  // Return true if the normalised version of addr is a memory address in the given reg block.
  protected virtual function bit is_mem_addr(bit [AddrWidth-1:0] addr, dv_base_reg_block block);
    uvm_reg_addr_t norm_addr = block.get_normalized_addr(addr);
    addr_range_t   loc_mem_ranges[$];

    block.get_mem_ranges(loc_mem_ranges);

    foreach (loc_mem_ranges[i]) begin
      if (norm_addr inside {[loc_mem_ranges[i].start_addr : loc_mem_ranges[i].end_addr]}) begin
        return 1;
      end
    end
    return 0;
  endfunction

  // Return true if item is a fetch from a register in the given block and the register's parent
  // (which may be a sub-block of the block argument) doesn't allow CSR fetches.
  protected function bit bad_csr_fetch(tl_seq_item item, dv_base_reg_block block);
    cip_tl_seq_item   cip_item;
    uvm_reg           tgt_reg;
    uvm_reg_block     base_parent_block;
    dv_base_reg_block parent_block;
    uvm_reg_addr_t    aligned_addr;

    `downcast(cip_item, item)

    // If this isn't a fetch, return false.
    if (!(item.a_opcode == tlul_pkg::Get && cip_item.get_instr_type() == MuBi4True)) begin
      return 1'b0;
    end

    // Does this address a register? If not, return false.
    //
    // The look-up should be performed with read=1 (which is also the default), because this is a
    // Get transaction.
    aligned_addr = block.get_word_aligned_addr(item.a_addr);
    tgt_reg = block.get_default_map().get_root_map().get_reg_by_offset(aligned_addr, 1);
    if (tgt_reg == null) begin
      return 1'b0;
    end

    // If this *does* address a register, check with dv_base_reg_block::reg_allows_fetch. This will
    // walk up the hierarchy from the register, checking whether any of the blocks above allows a
    // fetch.
    return !dv_base_reg_block::reg_allows_fetch(tgt_reg);
  endfunction

  // Return whether an A-channel access was invalid and check any D-channel response.
  //
  // Arguments:
  //
  //    item:     A tl_seq_item representing the transaction. If channel points at the A channel,
  //              this item will contain all of the "a_* fields* of the request. If channel points
  //              at the D channel, the item will also contain the "d_* fields" of the response.
  //
  //    channel:  The channel from which item was constructed (A or D)
  //
  //    ral_name: A string naming the interface (used to get a RAL model)
  //
  //
  // If the channel argument points at the D channel the function checks that the item's D channel
  // integrity is correct (because the DUT should never inject errors). If the A-channel access was
  // invalid, the function also checks that d_error=1 and that d_data has been blanked.
  //
  // Looking at the A channel transaction, any of the following problems makes the access invalid:
  //
  //    - Unmapped address
  //    - Write address isn't word-aligned
  //    - Partial writes to a bus that does not support it
  //    - Memory write isn't a full word
  //    - Register write size is less than actual register width
  //    - TL protocol violation
  protected virtual function bit predict_tl_err(tl_seq_item   item,
                                                tl_channels_e channel,
                                                string        ral_name);
    dv_base_reg_block block = cfg.ral_models[ral_name];

    bit unmapped_err  = !is_tl_access_mapped_addr(item.a_addr, block);
    bit bus_intg_err  = !item.is_a_chan_intg_ok(.throw_error(0));
    bit byte_wr_err   = is_tl_access_unsupported_byte_wr(item, block);
    bit csr_size_err  = !is_tl_csr_write_size_gte_csr_width(item, block);
    bit tl_item_err   = item.get_exp_d_error();
    bit csr_fetch_err = bad_csr_fetch(item, block);

    bit mem_access_err, mem_byte_access_err, mem_wo_err, mem_ro_err, custom_err;

    cip_tl_seq_item cip_item;
    tl_intg_err_e   tl_intg_err_type;
    logic           cmd_intg_err, data_intg_err;
    bit             write_w_instr_type_err, instr_type_err;

    mem_access_err = !is_tl_mem_access_allowed(item, block, mem_byte_access_err, mem_wo_err,
                                               mem_ro_err, custom_err);

    `downcast(cip_item, item)
    cip_item.get_a_chan_err_info(tl_intg_err_type, cmd_intg_err, data_intg_err,
                                 write_w_instr_type_err, instr_type_err);

    if (bus_intg_err) begin
      // On bus integrity error, update the mirrored value of bus integrity alert CSR fields.
      update_tl_alert_field_prediction();
    end

    if (channel == DataChannel) begin
      bit exp_d_error = 1'b0;

      // For flash, address has to be 8-byte aligned.
      bit ecc_err = ecc_error_addr.exists({item.a_addr[AddrWidth-1:3], 3'b0});

      // Predict an error if this is not a mapped address and the block doesn't allow unmapped
      // accesses.
      exp_d_error |= unmapped_err && !block.get_unmapped_access_ok();

      if (mem_access_err) begin
        // Some memory implementations may not return an error response on invalid accesses.
        exp_d_error |= mem_byte_access_err | mem_wo_err | mem_ro_err | custom_err;
      end

      if (is_mem_addr(item.a_addr, block)) begin
        exp_d_error |= cfg.tl_mem_access_gated;
      end

      exp_d_error |= byte_wr_err | bus_intg_err | csr_size_err | tl_item_err |
                     write_w_instr_type_err | instr_type_err |
                     ecc_err | csr_fetch_err;

      // integrity at d_user is from DUT, which should be always correct, except data integrity for
      // passthru memory
      void'(item.is_d_chan_intg_ok(
            .en_data_intg_chk(!is_data_intg_passthru_mem(item, block) ||
                              !cfg.disable_d_user_data_intg_check_for_passthru_mem),
            .throw_error(cfg.m_tl_agent_cfgs[ral_name].check_tl_errs)));

      // sample covergroup
      if (cfg.en_tl_intg_err_cov) begin
        tl_intg_err_cgs_wrap[ral_name].sample(tl_intg_err_type, cmd_intg_err, data_intg_err,
                                              is_mem_addr(item.a_addr, block));

        if (tl_intg_err_mem_subword_cgs_wrap.exists(ral_name)) begin
          tl_intg_err_mem_subword_cgs_wrap[ral_name].sample(
              .tl_intg_err_type(tl_intg_err_type),
              .write(item.a_opcode != tlul_pkg::Get),
              .num_enable_bytes($countones(item.a_mask)));
        end
      end

      if (item.d_error != exp_d_error) begin
        string reasons[$];

        if (exp_d_error) begin
          if (unmapped_err && !block.get_unmapped_access_ok()) begin
            reasons.push_back("Unmapped address");
          end
          if (mem_access_err) begin
            if (mem_byte_access_err) reasons.push_back("Unsupported partial write");
            if (mem_wo_err) reasons.push_back("Read of write-only memory");
            if (mem_ro_err) reasons.push_back("Write to read-only memory");
            if (custom_err) reasons.push_back("'custom' error");
          end
          if (is_mem_addr(item.a_addr, block) && cfg.tl_mem_access_gated) begin
            reasons.push_back("Access to gated memory");
          end
          if (byte_wr_err) reasons.push_back("Byte write to interface that doesn't support it");
          if (bus_intg_err) reasons.push_back("Bad A channel integrity");
          if (csr_size_err) reasons.push_back("Over-wide CSR write");
          if (tl_item_err) reasons.push_back("A-channel item should trigger error");
          if (write_w_instr_type_err) reasons.push_back("Write when instr-type is set");
          if (instr_type_err) reasons.push_back("MuBi error in instr-type");
          if (ecc_err) reasons.push_back("Access to address with known-bad ECC");
          if (csr_fetch_err) reasons.push_back("Fetch from CSR");
        end

        `uvm_error(get_full_name(),
                   $sformatf({"On interface %0s, item had unexpected d_error value",
                              "(predicted %0d, but saw %0d).\n",
                              " TL item was: %0s",
                              " Reasons for predicted error: %0p."},
                             ral_name, exp_d_error, item.d_error,
                             item.sprint(uvm_default_line_printer),
                             reasons))
      end

      // In data read phase, check d_data when d_error = 1.
      if (item.d_error && (item.d_opcode == tlul_pkg::AccessAckData)) begin
        check_tl_read_value_after_error(item, block);
      end

      // we don't have cross coverage for simultaneous errors because 1) they're not important,
      // 2) there are so many errors and combinations, 3) if we do cross them, we need to take
      // out many invalid combinations.
      // these errors all have the same outcome. Only sample coverages when there is just one
      // error, so that we know the error actually triggers the outcome
      if (cfg.en_tl_err_cov && $onehot0({unmapped_err, mem_byte_access_err, mem_wo_err, mem_ro_err,
                                         bus_intg_err, byte_wr_err, csr_size_err, tl_item_err,
                                         instr_type_err})) begin
        tl_errors_cgs_wrap[ral_name].sample(.unmapped_err(unmapped_err),
                                            .csr_size_err(csr_size_err),
                                            .mem_byte_access_err(mem_byte_access_err),
                                            .mem_wo_err(mem_wo_err),
                                            .mem_ro_err(mem_ro_err),
                                            .tl_protocol_err(tl_item_err),
                                            .write_w_instr_type_err(write_w_instr_type_err),
                                            .instr_type_err(instr_type_err));
      end
    end

    return (unmapped_err | mem_access_err | bus_intg_err | csr_size_err | tl_item_err |
            write_w_instr_type_err | instr_type_err | cfg.tl_mem_access_gated | csr_fetch_err);
  endfunction

  // Return true if accessing size_bytes bytes starting at addr will address at least one register
  // in block when using the default map.
  local function bit touches_register(uvm_reg_addr_t    addr,
                                      int unsigned      size_bytes,
                                      dv_base_reg_block block);
    uvm_reg_addr_t hi_addr = addr + size_bytes - 1;
    uvm_reg_addr_t aligned_lo = block.get_word_aligned_addr(addr);
    uvm_reg_addr_t aligned_hi = block.get_word_aligned_addr(hi_addr);

    for (uvm_reg_addr_t a = aligned_lo; a <= aligned_hi; a++) begin
      // We pass read=0 here because the implementation of uvm_reg_map means that this will also
      // find write-only registers.
      uvm_reg_map map = block.get_default_map().get_root_map();
      if (map.get_reg_by_offset(a, 1'b0) != null) return 1'b1;
    end

    return 1'b0;
  endfunction

  protected function void check_tl_read_value_after_error(tl_seq_item item,
                                                          dv_base_reg_block block);
    bit [DataWidth-1:0] exp_data;
    tlul_pkg::tl_a_user_t a_user = tlul_pkg::tl_a_user_t'(item.a_user);

    // Determine expected data.
    // When the access target was a CSR, tlul_adapter_reg always returns a '1.
    // When the access target was the memory, tlul_adapter_sram either returns
    // DataWhenInstrError ('1) or DataWhenError ('0) depending whether it was a
    // instruction type access or not.
    if (touches_register(item.a_addr, 1 << item.a_size, block)) begin
      exp_data = '1;
    end else begin
      // if error occurs when it's an instruction, return all 0 since it's an illegal instruction
      if (a_user.instr_type == prim_mubi_pkg::MuBi4True) exp_data = 0;
      else                                               exp_data = '1;
    end

    `DV_CHECK_EQ(item.d_data, exp_data, "d_data mismatch when d_error = 1")
  endfunction

  // Return true if addr points at a register or inside a memory with the default reg_map for this
  // block.
  local function bit is_tl_access_mapped_addr(bit [AddrWidth-1:0] addr, dv_base_reg_block block);
    uvm_reg_map map = block.get_default_map().get_root_map();
    uvm_reg_addr_t norm_addr = block.get_normalized_addr(addr);

    // Check if it's a memory or register adddress. Passning read=0 to get_reg_by_offset means that
    // the code in uvm_reg_map will report write-only registers too.
    return is_mem_addr(norm_addr, block) || (map.get_reg_by_offset(norm_addr, 1'b0) != null);
  endfunction

  // check if tl mem access will trigger error or not
  // `custom_err` is not set by this base class method. It can be set by the extended class
  // scoreboard to indicate additional, implementation specific errors.
  protected virtual function bit is_tl_mem_access_allowed(tl_seq_item       item,
                                                          dv_base_reg_block block,
                                                          output bit        mem_byte_access_err,
                                                          output bit        mem_wo_err,
                                                          output bit        mem_ro_err,
                                                          output bit        custom_err);
    if (is_mem_addr(item.a_addr, block)) begin
      dv_base_mem mem;
      string      mem_access;
      bit         invalid_access;

      mem = get_mem_at_addr(block, block.get_normalized_addr(item.a_addr));

      // Fail gracefully if get_mem_at_addr returns null: we will have just generated a uvm_error
      // anyway.
      if (mem == null) return 1;

      mem_access = mem.get_access();

      // Check if write isn't full word for mem that doesn't allow byte access.
      if (!mem.get_mem_partial_write_support() &&
          (item.a_size != 2 || item.a_mask != '1) &&
          item.a_opcode inside {tlul_pkg::PutFullData, tlul_pkg::PutPartialData}) begin
        invalid_access = 1;
        mem_byte_access_err = 1;
      end

      // check if mem read happens while mem doesn't allow read (WO)
      if ((mem_access == "WO") && (item.a_opcode == tlul_pkg::Get)) begin
        invalid_access = 1;
        mem_wo_err = 1;
      end

      // check if mem write happens while mem is RO
      if ((mem_access == "RO") && (item.a_opcode != tlul_pkg::Get)) begin
        invalid_access = 1;
        mem_ro_err = 1;
      end

      if (invalid_access) begin
        `uvm_info(`gfn, $sformatf("mem_byte_access_err = %0d, mem_wo_err = %0d, mem_ro_err = %0d",
                                  mem_byte_access_err, mem_wo_err, mem_ro_err), UVM_HIGH)
        return 0;
      end
    end
    return 1;
  endfunction

  // Returns true on encountering a byte write on a TL interface that does not support it, else
  // false.
  //
  // Typically, this is a TLUL adapter SRAM feature, which means it applies to a memory element
  // within the RAL (the is_tl_mem_access_allowed() method above already does this), not to the
  // entire TL interface. We however have an example in rv_dm where the OpenTitan codebase
  // exposes a 'window' (a.k.a. a memory region) accessed via a TLUL adapter SRAM instance, but
  // in reality, behind it is a full set of CSRs, ROM and SRAM, which are not specified within
  // our comportable framework. We custom-build the RAL model for this region by writing the Hjson
  // file specifically for DV purposes, using an externally sourced specification as reference
  // (third party 'vendored-in' code). The end result is - the TL adapter prevents non-word writes
  // to the entire region. See issue #10765 for more details.
  local function bit is_tl_access_unsupported_byte_wr(tl_seq_item item, dv_base_reg_block block);
    // TODO: We should infer byte enable support from the adapter attached to the interface (i.e.
    // the map) instead. To do that, more extensive changes may be needed, because we do not know
    // which map to pick - we only know the register block. For now,
    // dv_base_reg_block::supports_byte_enable serves this need.
    return (!block.get_supports_byte_enable() &&
            item.a_opcode inside {tlul_pkg::PutFullData, tlul_pkg::PutPartialData} &&
            (item.a_size != 2 || item.a_mask != '1));
  endfunction

  // Return true if item addresses a memory with data_intg_passthru.
  //
  // This returns false if the item addresses a memory without data_intg_passthru, but also if it
  // doesn't address a memory at all.
  local function bit is_data_intg_passthru_mem(tl_seq_item item, dv_base_reg_block block);
    uvm_reg_addr_t addr = block.get_normalized_addr(item.a_addr);
    uvm_mem mem = block.default_map.get_root_map().get_mem_by_offset(addr);

    if (mem == null) begin
      return 0;
    end else begin
      dv_base_mem dv_mem;
      `downcast(dv_mem, mem)
      return dv_mem.get_data_intg_passthru();
    end
  endfunction

  // Return true unless this is a write operation on a register block (potentially a sub-block of
  // the block argument) where sub-word writes are not allowed but a_mask only hits part of a
  // register.
  local function bit is_tl_csr_write_size_gte_csr_width(tl_seq_item item, dv_base_reg_block block);
    uvm_reg_addr_t    addr;
    uvm_reg           base_reg;
    dv_base_reg       csr;
    dv_base_reg_block sub_blk;
    int unsigned      num_byte_lanes, req_byte_lanes, missing_lanes;

    if (!item.is_write()) return 1;

    // If the address is not mapped, this cannot hit part of a register (it won't hit anything).
    // Similarly, this won't be part of a register if it is actually a memory address.
    if (!is_tl_access_mapped_addr(item.a_addr, block) || is_mem_addr(item.a_addr, block)) return 1;

    // The RAL may be composed of sub-blocks each with its own settings. Find the sub-block to which
    // this address belongs. If that sub-block supports subword writes, return 1 (even if this is a
    // sub-word write, that's ok).
    addr = block.get_normalized_addr(item.a_addr);

    base_reg = block.default_map.get_root_map().get_reg_by_offset(addr);

    if (base_reg == null) begin
      // We can't find a register at addr. In particular, this means we aren't doing a sub-word
      // write to a register at that address.
      return 1;
    end

    if (!$cast(csr, base_reg)) begin
      `uvm_error(get_full_name(),
                 $sformatf("Cannot cast register (%0s) to a dv_base_reg.", base_reg.get_name()))
      return 1;
    end

    if (!$cast(sub_blk, csr.get_parent())) begin
      `uvm_error(get_full_name(),
                 $sformatf("Cannot cast the block (%0s) with register %0s to a dv_base_reg_block.",
                           csr.get_parent().get_name(), csr.get_name()))
      return 1;
    end

    if (sub_blk.get_supports_sub_word_csr_writes()) return 1;

    // We are writing to a register block that doesn't support subword writes. Check that a_mask
    // hits all the byte lanes of the register. Do this by making a bitmask which is true for all
    // required byte lanes. Clear the bits in a_mask. If the result is nonzero, there is a byte lane
    // that wasn't written to.
    num_byte_lanes = 1 + csr.get_msb_pos() / 8;
    req_byte_lanes = (1 << num_byte_lanes) - 1;
    missing_lanes = req_byte_lanes & ~item.a_mask;
    return ~|missing_lanes;
  endfunction

  protected virtual function void reset_alert_state();
    foreach (cfg.list_of_alerts[i]) begin
      string alert_name = cfg.list_of_alerts[i];

      alert_fifos[alert_name].flush();
      expected_alert[alert_name] = '0;
      under_alert_handshake[alert_name] = 0;
    end

    m_cycles_before_alert_sender_idle.delete();
  endfunction

  virtual function void reset(string kind = "HARD");
    super.reset(kind);
    foreach (tl_a_chan_fifos[i]) tl_a_chan_fifos[i].flush();
    foreach (tl_d_chan_fifos[i]) tl_d_chan_fifos[i].flush();
    foreach (edn_fifos[i]) edn_fifos[i].flush();
    reset_alert_state();
    cfg.tl_mem_access_gated = 0;
  endfunction

  virtual task sample_resets();
    if (cfg.num_edn && cfg.en_cov) begin
      // Discard the first resets
      wait(cfg.clk_rst_vif.rst_n && cfg.edn_clk_rst_vif.rst_n);
      forever begin
        @(cfg.clk_rst_vif.rst_n or cfg.edn_clk_rst_vif.rst_n);
        cov.resets_cg.sample({cfg.clk_rst_vif.rst_n, cfg.edn_clk_rst_vif.rst_n});
      end
    end
  endtask

  virtual function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    foreach (tl_a_chan_fifos[i]) `DV_EOT_PRINT_TLM_FIFO_CONTENTS(tl_seq_item, tl_a_chan_fifos[i])
    foreach (tl_d_chan_fifos[i]) `DV_EOT_PRINT_TLM_FIFO_CONTENTS(tl_seq_item, tl_d_chan_fifos[i])
  endfunction

  virtual function void update_tl_alert_field_prediction();
    foreach (cfg.tl_intg_alert_fields[field]) begin
      uvm_reg_data_t value = cfg.tl_intg_alert_fields[field];
      `DV_CHECK_FATAL(field, "field is Null in tl_intg_alert_fields")

      // Set the field
      `DV_CHECK_FATAL(field.predict(.value(value), .kind(UVM_PREDICT_READ)));
    end
  endfunction

  // Set a value in m_alert_ack_to_pause0_cycles, which can be used to configure the time from when
  // the alert_agent reports the drop in ack_p to when a corresponding prim_alert_sender is
  // responsive to the ALERT_TEST register.
  function void set_alert_ack_to_pause0_cycles(string       alert_name,
                                               int unsigned num_cycles);
    m_alert_ack_to_pause0_cycles[alert_name] = num_cycles;
  endfunction
endclass
