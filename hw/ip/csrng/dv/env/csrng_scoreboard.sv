// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class csrng_scoreboard extends cip_base_scoreboard #(
    .CFG_T(csrng_env_cfg),
    .RAL_T(csrng_reg_block),
    .COV_T(csrng_env_cov)
  );
  `uvm_component_utils(csrng_scoreboard)

  // The SW command that is currently being assembled from CMD_REQ writes (and, for a generate
  // command, from GENBITS reads). Once complete it is passed to the per-app command processing
  // through the SW app's command fifo, just like the items that the agents monitor for the HW apps.
  csrng_item                                              sw_cmd_in_progress;

  csrng_item                                              cs_item[];
  push_pull_item#(.HostDataWidth(FIPS_CSRNG_BUS_WIDTH))   es_item[],
                                                          es_item_q[][$];
  // The seed most recently received from entropy_src, which CSRNG holds until it is consumed.
  push_pull_item#(.HostDataWidth(FIPS_CSRNG_BUS_WIDTH))   latest_es_item;
  uint                                                    more_cmd_data;
  bit [TL_DW-1:0]                                         hw_genbits_reg_q[$];
  bit [GENBITS_BUS_WIDTH-1:0]                             hw_genbits,
                                                          prd_genbits_q[][$];
  bit [CSRNG_BUS_WIDTH-1:0]                               cs_data[],
                                                          es_data[];
  bit                                                     fips[];

  // Sample interrupt pins at read data phase. This is used to compare with intr_state read value.
  bit [3:0] intr_pins;

  // Per-app state, sized to cfg.m_num_apps in build_phase
  bit                        genbits_fips_previous[];
  bit                        genbits_fips_received[];
  mubi4_t                    cmd_flag0_previous[];
  csrng_pkg::csrng_cmd_sts_e cmd_sts[];

  // A nonzero length denotes an outstanding Generate. Keep the accepted prefix
  // separate from the requested length so that a short normal response fails.
  uint gen_len[MaxNumApps], delivered[MaxNumApps];
  bit abort_pending[MaxNumApps], restored[MaxNumApps];
  uint state_word;
  bit abort_req[MaxNumApps];
  bit sw_gen_acked;
  bit abort_status[MaxNumApps];
  bit abort_status_at_read;

  bit [3:0]            int_state_num;
  bit [MaxNumApps-1:0] int_state_read_enable;

  virtual csrng_cov_if                                    cov_vif;

  // TLM agent fifos
  uvm_tlm_analysis_fifo#(push_pull_item#(.HostDataWidth(FIPS_CSRNG_BUS_WIDTH)))   entropy_src_fifo;
  uvm_tlm_analysis_fifo#(csrng_item)   csrng_cmd_fifo[];

  `uvm_component_new

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);

    cs_item       = new[cfg.m_num_apps];
    es_item       = new[cfg.m_num_apps];
    es_item_q     = new[cfg.m_num_apps];
    prd_genbits_q = new[cfg.m_num_apps];
    cs_data       = new[cfg.m_num_apps];
    es_data       = new[cfg.m_num_apps];
    fips          = new[cfg.m_num_apps];
    cmd_sts       = new[cfg.m_num_apps]('{default: CMD_STS_SUCCESS});

    genbits_fips_previous = new[cfg.m_num_apps];
    genbits_fips_received = new[cfg.m_num_apps];
    cmd_flag0_previous    = new[cfg.m_num_apps];

    // There is a command fifo for every app. The fifos of the HW apps are connected to the
    // monitors of the corresponding agents in csrng_env; the fifo of the SW app is filled by
    // this scoreboard when it observes accesses to the CMD_REQ and GENBITS registers.
    csrng_cmd_fifo   = new[cfg.m_num_apps];
    entropy_src_fifo = new("entropy_src_fifo", this);

    for (int i = 0; i < cfg.m_num_apps; i++) begin
      csrng_cmd_fifo[i] = new($sformatf("csrng_cmd_fifo[%0d]", i), this);
    end

    if (!uvm_config_db#(virtual csrng_cov_if)::get(null, "*.env" , "csrng_cov_if", cov_vif)) begin
      `uvm_fatal(`gfn, $sformatf("Failed to get csrng_cov_if from uvm_config_db"))
    end
  endfunction

  function void connect_phase(uvm_phase phase);
    super.connect_phase(phase);
  endfunction

  task run_phase(uvm_phase phase);
    super.run_phase(phase);

    fork
      collect_seeds();
      assign_seeds();
      if (cfg.get_en_scb_model()) observe_sw_completion();
      forever begin
        wait(cfg.under_reset);
        `uvm_info(`gfn, "Reset detected, clearing scoreboard state.", UVM_MEDIUM)
        handle_disable();
        wait(!cfg.under_reset);
      end
    join_none;

    for (int i = 0; i < cfg.m_num_apps; i++) begin
      automatic int j = i;
      fork
        begin
          process_csrng_cmd_fifo(j);
        end
        if (j != cfg.m_sw_app_idx && cfg.get_en_scb_model()) begin
          observe_hw_requests(j);
        end
      join_none;
    end
  endtask

  // Drop everything that the scoreboard is tracking about commands in flight, triggered by either
  // a CSRNG disable or a reset.
  //
  // A call resets/drops:
  // - Commands that have not finished
  // - Pending seeds
  // - The internal state of every DRBG
  // This brings the scoreboard back in sync by discarding, for each app interface, the monitored
  // commands and seeds that will now never be answered, the genbits predicted for them and the
  // golden model state.
  // Consequently, the next CMD_REQ write is treated as the header of a new command.
  //
  // This deliberately is a function and not a task: it must not block, because it is called from
  // process_tl_access() when a write to CTRL clears the enable field. The other caller is the
  // reset watcher in run_phase().
  function void handle_disable();
    entropy_src_fifo.flush();
    latest_es_item = null;
    hw_genbits_reg_q.delete();
    hw_genbits = '0;
    sw_gen_acked = 0;
    foreach (abort_req[i]) abort_req[i] = 0;
    more_cmd_data = 0;
    state_word = 0;
    for (int i = 0; i < cfg.m_num_apps; i++) begin
      csrng_cmd_fifo[i].flush();
      es_item_q[i].delete();
      prd_genbits_q[i].delete();
      ctr_drbg_uninstantiate(i);
      cs_data[i] = '0;
      es_data[i] = '0;
      fips[i] = '0;
      cmd_sts[i] = CMD_STS_SUCCESS;
      gen_len[i] = 0;
      delivered[i] = 0;
      abort_pending[i] = 0;
      restored[i] = 0;
    end
  endfunction

  function void expect_recov_alert(uvm_reg_field cause);
    void'(cause.predict(1));
    set_exp_alert("recov_alert", .max_delay(16));
  endfunction

  function void observe_header(uint app, acmd_e acmd, uint glen);
    cmd_sts[app] = CMD_STS_SUCCESS;
    if (!cfg.status[app] && acmd inside {GEN, RES, UPD}) begin
      cmd_sts[app] = CMD_STS_INVALID_CMD_SEQ;
      expect_recov_alert(ral.recov_alert_sts.cmd_stage_invalid_cmd_seq_alert);
    end else if (acmd == GEN) begin
      if (app == cfg.m_sw_app_idx) sw_gen_acked = 0;
      gen_len[app] = glen;
      delivered[app] = 0;
    end
  endfunction

  // A Generate can finish while the last block is still in the SW packer.
  // Retire it once, after both ACK and the last expected data read. Neither
  // event requires software to read SW_CMD_STS.
  function void try_finish_sw_generate();
    uint app = cfg.m_sw_app_idx;
    if (!sw_gen_acked) return;
    if (!abort_pending[app] && !restored[app] && delivered[app] != gen_len[app]) return;
    sw_gen_acked = 0;
    csrng_cmd_fifo[app].write(sw_cmd_in_progress);
  endfunction

  task observe_sw_completion();
    uint app = cfg.m_sw_app_idx;
    virtual csrng_path_if vif = cfg.csrng_path_vif;
    forever begin
      @(vif.mon_cb);
      if (cfg.under_reset || `gmv(ral.ctrl.enable) != MuBi4True) continue;
      if (vif.mon_cb.sw_ack_i && gen_len[app]) begin
        `DV_CHECK_EQ_FATAL(vif.mon_cb.halted_i[app], 0)
        `DV_CHECK_EQ_FATAL(vif.mon_cb.sw_status_i, cmd_sts[app])
        `DV_CHECK_EQ_FATAL(sw_gen_acked, 0)
        sw_gen_acked = 1;
      end
      if (abort_req[app]) begin
        predict_abort(app);
        abort_req[app] = 0;
      end
      try_finish_sw_generate();
    end
  endtask

  // The agent publishes the completed transaction at ACK. Observe the request
  // here as well, because GEN_ABORT can arrive before that transaction exists.
  task observe_hw_requests(uint app);
    virtual csrng_if vif = cfg.m_edn_agent_cfg[app].vif;
    uint words_left;
    forever begin
      @(vif.mon_cb);
      if (!vif.rst_n || cfg.under_reset || `gmv(ral.ctrl.enable) != MuBi4True) begin
        words_left = 0;
        continue;
      end
      if (vif.mon_cb.cmd_req.csrng_req_valid && vif.mon_cb.cmd_rsp.csrng_req_ready) begin
        bit [31:0] word = vif.mon_cb.cmd_req.csrng_req_bus;
        if (words_left == 0) begin
          observe_header(app, acmd_e'(word[3:0]), word[23:12]);
          words_left = word[7:4];
        end else words_left--;
      end
      // The registered abort request reaches the command stage one clock
      // after the TL write. A block transferred on that edge is still owed
      // to the data checker, even if it was the final one.
      if (abort_req[app]) begin
        predict_abort(app);
        abort_req[app] = 0;
      end
      if (vif.mon_cb.cmd_rsp.genbits_valid && vif.mon_cb.cmd_req.genbits_ready) begin
        delivered[app]++;
        `DV_CHECK_LE(delivered[app], gen_len[app])
      end
    end
  endtask

  function void predict_abort(uint app);
    virtual csrng_path_if vif = cfg.csrng_path_vif;
    bit halted = vif.mon_cb.halted_i[app];
    // A final transfer alone is insufficient while the state update is
    // outstanding. Sample the counter directly, independently of TL reads.
    // The consumer may drain a halted instance before it can acknowledge.
    bit updated = vif.mon_cb.reseed_counter_i[app] == cfg.reseed_counter[app] + 1;
    bit done = !halted && updated && delivered[app] == gen_len[app];
    bit active = gen_len[app] != 0 && !done && !(app == cfg.m_sw_app_idx && sw_gen_acked);
    if (cfg.en_cov) begin
      // Count only transfers completed strictly before the acceptance edge.
      cov.gen_abort_cg.sample(app, halted, active ? gen_len[app] : 0, active ? delivered[app] : 0);
    end
    if (!active) begin
      expect_recov_alert(ral.recov_alert_sts.gen_abort_invalid_alert);
      return;
    end
    abort_pending[app] = 1;
    cmd_sts[app] = CMD_STS_GEN_ABORTED;
  endfunction

  // Wait for an item in the entropy source queue or for CSRNG getting disabled, whichever happens
  // first.  Return whether CSRNG was disabled in the `disabled` output.
  task automatic wait_es_item_or_disable(input uint app, output bit disabled);
    disabled = 0;
    `DV_SPINWAIT(
      fork
        wait(es_item_q[app].size() > 0);
        begin
          // CSRNG is enabled only for a strict MuBi4True, so anything else (MuBi4False as well as
          // any invalid encoding) means it is disabled.
          csr_spinwait(.ptr(ral.ctrl.enable),
                       .exp_data(MuBi4True),
                       .compare_op(CompareOpNe),
                       .backdoor(1),
                       .timeout_ns(1_000_000_000) /* practically forever */);
          disabled = 1;
        end
      join_any
      disable fork;,
      "timeout waiting for an item in the entropy source queue or for CSRNG getting disabled",
      1_000_000_000 /* 1e9 ns = 1 s; practically forever */
    )
  endtask

  virtual task process_tl_access(tl_seq_item item, tl_channels_e channel, string ral_name);
    uvm_reg csr;
    bit     do_read_check   = 1'b1;
    bit     write           = item.is_write();
    uvm_reg_addr_t csr_addr = cfg.ral_models[ral_name].get_word_aligned_addr(item.a_addr);
    uvm_reg_data_t read_data;
    bit last_word;
    bit genbits_valid;
    uint sw_app = cfg.m_sw_app_idx;

    bit addr_phase_read   = (!write && channel == AddrChannel);
    bit addr_phase_write  = (write && channel == AddrChannel);
    bit data_phase_read   = (!write && channel == DataChannel);
    bit data_phase_write  = (write && channel == DataChannel);

    csr = cfg.ral_models[ral_name].get_default_map().get_reg_by_offset(csr_addr);
    if (csr == null) begin
      `uvm_fatal(`gfn, $sformatf("Access unexpected addr 0x%0h", csr_addr))
    end

    // if incoming access is a write to a valid csr, then make updates right away
    if (addr_phase_write) begin
      void'(csr.predict(.value(item.a_data), .kind(UVM_PREDICT_WRITE), .be(item.a_mask)));
    end

    // process the csr req
    // for write, update local variable and fifo at address phase
    // for read, update prediction at address phase and compare at data phase
    case (csr.get_name())
      // add individual case item for each csr
      "intr_state": begin
        if (addr_phase_read) intr_pins = cfg.intr_vif.pins;
        if (data_phase_read && cov_vif.en_full_cov) begin
          bit [3:0] intr_en = `gmv(ral.intr_enable);
          foreach (intr_pins[i]) begin
            csrng_intr_e intr = csrng_intr_e'(i);
            `DV_CHECK_CASE_EQ(intr_pins[i], (intr_en[i] & item.d_data[i]),
                              $sformatf("Interrupt_pin: %0s", intr.name));
            if (cfg.en_cov) begin
              cov.intr_cg.sample(i, intr_en[i], item.d_data[i]);
              cov.intr_pins_cg.sample(i, intr_pins[i]);
            end
          end
        end
        do_read_check = 1'b0;
      end
      "intr_enable": begin
        // FIXME
      end
      "intr_test": begin
        if (addr_phase_write && cfg.en_cov && cov_vif.en_full_cov) begin
          bit [3:0] intr_en  = `gmv(ral.intr_enable);
          bit [3:0] intr_exp = `gmv(ral.intr_state) | item.a_data;
          foreach (intr_exp[i]) begin
            cov.intr_test_cg.sample(i, item.a_data[i], intr_en[i], intr_exp[i]);
          end
        end
      end
      "alert_test": begin
      end
      "regwen": begin
      end
      "ctrl": begin
        if (addr_phase_write) begin
          bit [3:0] enable_field = (item.a_data >> ral.ctrl.enable.get_lsb_pos());
          if (enable_field != MuBi4True) begin
            `uvm_info(`gfn, "CSRNG disabled, clearing scoreboard state.", UVM_MEDIUM)
            handle_disable();
          end
        end
      end
      "cmd_req": begin
        if (addr_phase_write) begin
          if (!more_cmd_data) begin
            // Command header received; parse it.
            // See hw/ip/csrng/doc/theory_of_operation#command-header for the bit indices and
            // explanation of the various fields.
            if (cfg.get_en_scb_model()) `DV_CHECK_EQ_FATAL(gen_len[sw_app], 0)
            sw_cmd_in_progress = csrng_item::type_id::create("sw_cmd_in_progress");
            sw_cmd_in_progress.acmd  = acmd_e'(item.a_data[3:0]);
            sw_cmd_in_progress.clen  = item.a_data[7:4];
            sw_cmd_in_progress.flags = mubi4_t'(item.a_data[11:8]);
            sw_cmd_in_progress.glen  = item.a_data[23:12];
            more_cmd_data = sw_cmd_in_progress.clen;
            observe_header(sw_app, sw_cmd_in_progress.acmd, sw_cmd_in_progress.glen);
          end else begin
            // Additional data belonging to the current command header; just push into the queue.
            more_cmd_data -= 1;
            sw_cmd_in_progress.cmd_data_q.push_back(item.a_data);
          end

          if (!more_cmd_data) begin
            // All packets belonging to current command have been received.
            case (sw_cmd_in_progress.acmd)
              INS, UNI, RES, UPD: begin
                csrng_cmd_fifo[sw_app].write(sw_cmd_in_progress);
              end
              GEN: begin
                // A rejected Generate has no GENBITS reads.
                if (cmd_sts[sw_app] == CMD_STS_INVALID_CMD_SEQ) begin
                  csrng_cmd_fifo[sw_app].write(sw_cmd_in_progress);
                end
              end
              default: begin
                // Expect the next acknowledgement to return an error.
                cmd_sts[sw_app] = CMD_STS_INVALID_ACMD;
              end
            endcase
          end
        end
      end
      "reseed_interval": begin
      end
      "reseed_counter_0", "reseed_counter_1", "reseed_counter_2": begin
        do_read_check = 1'b0;
      end
      "sw_cmd_sts": begin
        do_read_check = 1'b0;
        if (data_phase_read) begin
          // If a command is being acknowledged, predict the SW command status
          // to be equal to the pre-calculated value in cmd_sts.
          if (item.d_data[2] == 1'b1) begin
            `DV_CHECK_EQ(cmd_sts[sw_app], item.d_data[5:3])
          end
        end
      end
      "genbits_vld": begin
        do_read_check = 1'b0;
      end
      "genbits": begin
        // Only trace genbits if the genbits_vld flag is high. Since the flag is cleared
        // right when genbits are read we can not just check the value via backdoor.
        // The flag is cleared if the CSRNG is disabled or when the last word of the genbits
        // is read. After a clear the genbits_vld will still be high after the first three
        // reads. For the last read we can just check whether there is only one word left.
        if (data_phase_read) begin
          cov_vif.cg_csrng_sw_app_read_sample(
            .read_int_state_val_reg(1'b0),
            .read_genbits_reg(1'b1),
            .read_int_state(ral.ctrl.read_int_state.get_mirrored_value()),
            .sw_app_enable(ral.ctrl.sw_app_enable.get_mirrored_value())
          );
        end
        // While SW_APP_ENABLE is not true, GENBITS reads as 0 and the read consumes nothing.
        if (`gmv(ral.ctrl.sw_app_enable) != MuBi4True) begin
          do_read_check = 1'b0;
          if (data_phase_read) `DV_CHECK_EQ(item.d_data, '0)
        end else begin
          csr_rd(.ptr(ral.genbits_vld), .value(read_data), .blocking(1'b1), .backdoor(1'b1));
          last_word = (hw_genbits_reg_q.size() == (GENBITS_BUS_WIDTH/TL_DW - 1));
          genbits_valid = read_data[0];
        end
        if (genbits_valid || last_word) begin
          do_read_check = 1'b0;
          if (data_phase_read) begin
            hw_genbits_reg_q.push_back(item.d_data);
            // Check if the FIPS compliance bit is set correctly.
            `DV_CHECK_EQ_FATAL(read_data[1], cfg.compliance[sw_app])
          end

          // One full genbits block available; push to genbits queue
          if (hw_genbits_reg_q.size() == GENBITS_BUS_WIDTH/TL_DW) begin
            for (int i = 0; i < hw_genbits_reg_q.size(); i++) begin
              hw_genbits += hw_genbits_reg_q[i] << i*TL_DW;
            end
            delivered[sw_app]++;
            sw_cmd_in_progress.genbits_q.push_back(hw_genbits);
            sw_cmd_in_progress.fips_q.push_back(read_data[1]);
            hw_genbits_reg_q.delete();
            hw_genbits = '0;
          end

          if (data_phase_read) try_finish_sw_generate();
        end
      end
      "int_state_read_enable": begin
      end
      "int_state_read_enable_regwen": begin
      end
      "int_state_write_enable": begin
      end
      "int_state_write_enable_regwen": begin
      end
      "int_state_num_regwen": begin
      end
      "int_state_num": begin
        // Writes are ignored while INT_STATE_NUM_REGWEN is cleared or if they select a reserved
        // instance.
        if (addr_phase_write) begin
          if (`gmv(ral.int_state_num_regwen) && item.a_data[3:0] < cfg.m_num_apps) begin
            int_state_num = item.a_data[3:0];
            state_word = 0;
          end
          void'(csr.predict(.value(int_state_num), .kind(UVM_PREDICT_READ)));
        end
      end
      "int_state_val": begin
        // Reads and writes share the same pointer. Denied accesses do not
        // advance it, and a last-word read cannot cancel an abort.
        bit accepted_read = addr_phase_read && `gmv(ral.ctrl.read_int_state) == MuBi4True &&
                             (`gmv(ral.int_state_read_enable) & (1 << int_state_num)) != 0;
        bit accepted_write = addr_phase_write && `gmv(ral.ctrl.write_int_state) == MuBi4True &&
                              (`gmv(ral.int_state_write_enable) & (1 << int_state_num)) != 0 &&
                              cfg.csrng_path_vif.mon_cb.halted_i[int_state_num];
        if (`gmv(ral.ctrl.enable) == MuBi4True && (accepted_read || accepted_write)) begin
          if (state_word == StateDbNumRegState - 1) begin
            state_word = 0;
            if (accepted_write && abort_pending[int_state_num]) begin
              restored[int_state_num] = 1;
              abort_pending[int_state_num] = 0;
              cmd_sts[int_state_num] = CMD_STS_SUCCESS;
            end
          end else state_word++;
        end
        do_read_check = 1'b0;
        if (data_phase_read) begin
          cov_vif.cg_csrng_sw_app_read_sample(
            .read_int_state_val_reg(1'b1),
            .read_genbits_reg(1'b0),
            .read_int_state(ral.ctrl.read_int_state.get_mirrored_value()),
            .sw_app_enable(ral.ctrl.sw_app_enable.get_mirrored_value())
          );
          csr_rd(.ptr(ral.int_state_read_enable), .value(int_state_read_enable), .backdoor(1'b1));
          // Unless reading of the selected internal state is enabled, the returned data must be 0.
          // If read access is indeed enabled, the actual check is performed by the
          // check_internal_state() task.
          if (`gmv(ral.ctrl.read_int_state) != MuBi4True ||
              int_state_read_enable[int_state_num] == 1'b0) begin
            `DV_CHECK_EQ_FATAL(item.d_data, 0)
          end
        end
      end
      "fips_force": begin
      end
      "gen_abort_regwen": begin
      end
      "gen_abort_0", "gen_abort_1", "gen_abort_2": begin
        // The DUT clears the abort request in the cycle after it got written.
        if (addr_phase_write && `gmv(ral.gen_abort_regwen)) begin
          if (item.a_data[3:0] == MuBi4True) begin
            foreach (ral.gen_abort[i]) begin
              if (csr != ral.gen_abort[i]) continue;
              abort_req[i] <= 1;
            end
          end else if (item.a_data[3:0] != MuBi4False) begin
            expect_recov_alert(ral.recov_alert_sts.gen_abort_field_alert);
          end
        end else if (data_phase_read) begin
          // The write value in the mirror is transient. Check the self-cleared value.
          do_read_check = 0;
          `DV_CHECK_EQ(item.d_data, MuBi4False)
        end
      end
      "gen_abort_status_0", "gen_abort_status_1", "gen_abort_status_2": begin
        // ACK can occur while software polls this CSR. A busy RAL mirror
        // cannot be updated directly. Snapshot the sticky bit at TL request
        // acceptance, before any concurrent ACK takes effect. This environment
        // permits one outstanding TL request.
        do_read_check = 0;
        foreach (ral.gen_abort_status[i]) begin
          if (csr != ral.gen_abort_status[i]) continue;
          if (addr_phase_write && item.a_mask[0] && item.a_data[0]) abort_status[i] = 0;
          if (addr_phase_read) abort_status_at_read = abort_status[i];
          if (data_phase_read) begin
            `DV_CHECK_EQ(item.d_data, abort_status_at_read, csr.get_full_name())
          end
        end
      end
      "seed_clear": begin
        // The DUT clears the request in the cycle after it got written.
        if (addr_phase_write) begin
          void'(csr.predict(.value(1'b0), .kind(UVM_PREDICT_DIRECT)));
        end
      end
      "int_state_halt_enable_regwen": begin
      end
      "int_state_halt_enable": begin
      end
      "int_state_halt": begin
        // INT_STATE_NUM is locked while INT_STATE_HALT is set.
        if (addr_phase_write) begin
          void'(ral.int_state_num_regwen.predict(
              .value(`gmv(ral.int_state_halt) != MuBi4True), .kind(UVM_PREDICT_DIRECT)));
        end
      end
      "int_state_sts": begin
        do_read_check = 1'b0;
      end
      "hw_exc_sts": begin
      end
      "recov_alert_sts": begin
        if (data_phase_read && cov_vif.en_full_cov) begin
          cov_vif.cg_recov_alert_sample(item.d_data);
        end
      end
      "err_code": begin
        if (data_phase_read && cov_vif.en_full_cov) begin
          cov_vif.cg_err_code_sample(item.d_data);
        end
      end
      "err_code_test": begin
        if (data_phase_read && cov_vif.en_full_cov) begin
          cov_vif.cg_err_test_sample(item.d_data[4:0]);
        end
      end
      "main_sm_state": begin
        do_read_check = 1'b0;
      end
      default: begin
        `uvm_fatal(`gfn, $sformatf("invalid csr: %0s", csr.get_full_name()))
      end
    endcase

    // On reads, if do_read_check, is set, then check mirrored_value against item.d_data
    if (data_phase_read) begin
      if (do_read_check) begin
        `DV_CHECK_EQ(csr.get_mirrored_value(), item.d_data,
                     $sformatf("reg name: %0s", csr.get_full_name()))
      end
      void'(csr.predict(.value(item.d_data), .kind(UVM_PREDICT_READ)));
    end
  endtask

  virtual function void reset(string kind = "HARD");
    super.reset(kind);
    // reset local fifos queues and variables
    int_state_num = '0;
    foreach (abort_status[i]) abort_status[i] = 0;
    abort_status_at_read = 0;
  endfunction

  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (cfg.get_en_scb_model() && !cfg.under_reset) begin
      foreach (csrng_cmd_fifo[i]) begin
        `DV_CHECK_EQ(gen_len[i], 0, $sformatf("Unfinished Generate on app %0d", i))
        `DV_CHECK_EQ(csrng_cmd_fifo[i].used(), 0)
        `DV_CHECK_EQ(abort_req[i], 0)
      end
      `DV_CHECK_EQ(hw_genbits_reg_q.size(), 0)
    end
  endfunction

  // From NIST.SP.800-90Ar1
  function bit [BLOCK_LEN-1:0] block_encrypt(
      bit [KEY_LEN-1:0]   key,
      bit [BLOCK_LEN-1:0] input_block);

    bit [BLOCK_LEN-1:0]   output_block;

    sv_dpi_aes_crypt_block(.impl_i(1'b0), .op_i(1'b0), .mode_i(6'b00_0001), .key_len_i(3'b100),
                           .iv_i('h0),
                           .key_i(key),
                           .data_i(input_block),
                           .data_o(output_block));
    return output_block;
  endfunction

  function void ctr_drbg_update(uint app, bit [CSRNG_BUS_WIDTH-1:0] provided_data);

    bit [CSRNG_BUS_WIDTH-1:0]   temp;
    bit [CTR_LEN-1:0]           inc;
    bit [BLOCK_LEN-1:0]         output_block;
    bit [63:0]                  mod_val;

    // If the instance was not instantiated then the next acknowledge should return an error.
    if (!cfg.status[app]) begin
      cmd_sts[app] = CMD_STS_INVALID_CMD_SEQ;
    end
    for (int i = 0; i < (CSRNG_BUS_WIDTH/BLOCK_LEN); i++) begin
      if (CTR_LEN < BLOCK_LEN) begin
        inc = (cfg.v[app][CTR_LEN-1:0] + 1);
        mod_val = 2**CTR_LEN;
        inc = inc % mod_val;
        cfg.v[app] = {cfg.v[app][BLOCK_LEN - 1:CTR_LEN], inc};
      end
      else begin
        cfg.v[app] += 1;
        mod_val = 2**BLOCK_LEN;
        cfg.v[app] = cfg.v[app] % mod_val;
      end

      output_block = block_encrypt(cfg.key[app], cfg.v[app]);
      temp = {temp, output_block};
    end

    temp = temp ^ provided_data;
    cfg.key[app] = temp[CSRNG_BUS_WIDTH-1:(CSRNG_BUS_WIDTH - KEY_LEN)];
    cfg.v[app] = temp[BLOCK_LEN-1:0];
  endfunction

  function void ctr_drbg_instantiate(uint app,
                                     bit [CSRNG_BUS_WIDTH-1:0] entropy_input,
                                     bit [CSRNG_BUS_WIDTH-1:0] additional_input,
                                     bit fips);

    bit [CSRNG_BUS_WIDTH-1:0] seed_material;
    bit [CSRNG_BUS_WIDTH-1:0] fips_force;
    bit compliance_previous = cfg.compliance[app];

    `uvm_info(`gfn, $sformatf("Instantiate of app %0d", app), UVM_MEDIUM)
    // If the instance was already instantiated then the next acknowledge should return an error.
    if (cfg.status[app]) begin
      cmd_sts[app] = CMD_STS_INVALID_CMD_SEQ;
    end
    seed_material  = entropy_input ^ additional_input;
    cfg.key[app] = 'h0;
    cfg.v[app]   = 'h0;
    cfg.status[app]         = 1'b1;
    ctr_drbg_update(app, seed_material);
    cfg.reseed_counter[app] = 1'b0;
    fips_force = `gmv(ral.fips_force);
    cfg.compliance[app]     = fips || ((`gmv(ral.ctrl.fips_force_enable) == MuBi4True) &&
                                       fips_force[app]);
    cov_vif.cg_csrng_state_db_sample(cfg.compliance[app], compliance_previous, app);
  endfunction

  function void ctr_drbg_reseed(uint app,
                                bit [CSRNG_BUS_WIDTH-1:0] entropy_input,
                                bit [CSRNG_BUS_WIDTH-1:0] additional_input,
                                bit fips);

    bit [CSRNG_BUS_WIDTH-1:0]   seed_material;
    bit [CSRNG_BUS_WIDTH-1:0] fips_force;
    bit compliance_previous = cfg.compliance[app];

    `uvm_info(`gfn, $sformatf("Reseed of app %0d", app), UVM_MEDIUM)
    // Reseeding can only be done with already instantiated instances.
    if (!cfg.status[app]) begin
      cmd_sts[app] = CMD_STS_INVALID_CMD_SEQ;
    end
    seed_material = entropy_input ^ additional_input;
    ctr_drbg_update(app, seed_material);
    cfg.reseed_counter[app] = 1'b0;
    fips_force = `gmv(ral.fips_force);
    cfg.compliance[app]     = fips || ((`gmv(ral.ctrl.fips_force_enable) == MuBi4True) &&
                                       fips_force[app]);
    cov_vif.cg_csrng_state_db_sample(cfg.compliance[app], compliance_previous, app);
  endfunction

  function void ctr_drbg_uninstantiate(uint app);
    `uvm_info(`gfn, $sformatf("Uninstantiate of app %0d", app), UVM_MEDIUM)
    cfg.key[app] = 'h0;
    cfg.v[app]   = 'h0;
    cfg.reseed_counter[app] = 1'b0;
    cfg.compliance[app]     = 1'b0;
    cfg.status[app]         = 1'b0;
  endfunction

  function void ctr_drbg_generate(uint app,
                                  bit [11:0] glen,
                                  bit [3:0] clen,
                                  bit [CSRNG_BUS_WIDTH-1:0] additional_input = 'h0);

    bit [GENBITS_BUS_WIDTH-1:0]   genbits, hw_genbits;
    bit [CTR_LEN-1:0]             inc;
    bit [BLOCK_LEN-1:0]           output_block;
    bit [63:0]                    mod_val;

    `uvm_info(`gfn, $sformatf("Generate of app %0d", app), UVM_MEDIUM)
    // Only already instantiated instances can generate random bits.
    if (!cfg.status[app]) begin
      cmd_sts[app] = CMD_STS_INVALID_CMD_SEQ;
    end else if (glen == 0) begin
      // A Generate command with glen of zero is ignored.
      cmd_sts[app] = CMD_STS_INVALID_GEN_CMD;
      return;
    end else if (cfg.reseed_counter[app] == `gmv(ral.reseed_interval)) begin
      cmd_sts[app] = CMD_STS_RESEED_CNT_EXCEEDED;
    end
    if (clen != 0) begin
      ctr_drbg_update(app, additional_input);
    end
    for (int i = 0; i < glen; i++) begin
      if (CTR_LEN < BLOCK_LEN) begin
        inc = (cfg.v[app][CTR_LEN-1:0] + 1);
        mod_val = 2**CTR_LEN;
        inc = inc % mod_val;
        cfg.v[app] = {cfg.v[app][BLOCK_LEN - 1:CTR_LEN], inc};
      end
      else begin
        cfg.v[app] += 1;
        mod_val = 2**BLOCK_LEN;
        cfg.v[app] = cfg.v[app] % mod_val;
      end
      output_block = block_encrypt(cfg.key[app], cfg.v[app]);
      genbits      = output_block;
      prd_genbits_q[app].push_back(genbits);
    end
    ctr_drbg_update(app, additional_input);
    cfg.reseed_counter[app] += 1;
  endfunction

  task collect_seeds();
    push_pull_item#(.HostDataWidth(FIPS_CSRNG_BUS_WIDTH))   es_item;

    forever begin
      entropy_src_fifo.get(es_item);
      if (cfg.lc_hw_debug_en == On) begin
        es_item.d_data = es_item.d_data ^ LC_HW_DEBUG_EN_ON_DATA;
      end else begin
        es_item.d_data = es_item.d_data ^ LC_HW_DEBUG_EN_OFF_DATA;
      end
      // CSRNG discards a seed that entropy_src returns while CSRNG is disabled.
      if (`gmv(ral.ctrl.enable) == MuBi4True) begin
        latest_es_item = es_item;
      end
    end
  endtask

  // Hand the held seed to the app whose instantiate or reseed command consumes it.
  task assign_seeds();
    bit [$clog2(MaxNumApps)-1:0] cmd_arb_idx;
    string      cmd_arb_idx_q_path = "tb.dut.u_csrng_core.cmd_arb_idx_q";
    bit [MaxNumApps-1:0] previous_fips;
    // Flags indicating that fips transitions can be recorded for coverage.
    bit [MaxNumApps-1:0] initial_fips_received = '0;

    // Without the scoreboard, the seeds from entropy_src aren't collected.
    if (!cfg.get_en_scb_model()) return;
    `DV_CHECK_FATAL(uvm_hdl_check_path(cmd_arb_idx_q_path))
    forever begin
      cfg.clk_rst_vif.wait_n_clks(1);
      if (cfg.under_reset) continue;
      // A seed cleared via SEED_CLEAR is discarded without being used.
      if (cfg.csrng_path_vif.seed_cleared_i) begin
        `DV_CHECK(latest_es_item != null, "Seed cleared but none was received")
        latest_es_item = null;
        continue;
      end
      if (!cfg.csrng_path_vif.seed_consumed_i) continue;
      if (latest_es_item == null) begin
        // The seed may only have been dropped by a disable that has not reached the DUT yet.
        `DV_CHECK_NE(`gmv(ral.ctrl.enable), MuBi4True, "Seed consumed but none was received")
        continue;
      end
      // Need to access rtl signal to determine which APP won arbitration
      `DV_CHECK(uvm_hdl_read(cmd_arb_idx_q_path, cmd_arb_idx))
      if (cmd_arb_idx < cfg.m_num_apps) begin
        es_item_q[cmd_arb_idx].push_back(latest_es_item);
      end else begin
        `uvm_fatal(`gfn, $sformatf("Invalid entropy source arb idx: %0d", cmd_arb_idx))
      end
      cov_vif.cg_csrng_es_sample(latest_es_item.d_data[CSRNG_BUS_WIDTH],
                                 previous_fips[cmd_arb_idx],
                                 cmd_arb_idx,
                                 initial_fips_received[cmd_arb_idx]);
      initial_fips_received[cmd_arb_idx] = 1'b1;
      previous_fips[cmd_arb_idx] = latest_es_item.d_data[CSRNG_BUS_WIDTH];
      latest_es_item = null;
    end
  endtask

  task process_csrng_cmd_fifo(uint app);
    forever begin
      csrng_cmd_fifo[app].get(cs_item[app]);
      cs_data[app] = '0;
      es_data[app] = '0;
      fips[app]    = 1'b0;

      // Check if the command status response is equal to the expected status. Items for the SW app
      // are assembled by this scoreboard and carry no status; the status that SW sees is checked
      // when the SW_CMD_STS register is read.
      if (app != cfg.m_sw_app_idx) begin
        `DV_CHECK_EQ_FATAL(cs_item[app].status, cmd_sts[app])
        if (cmd_sts[app] != CMD_STS_SUCCESS) begin
          void'(ral.hw_exc_sts.predict(`gmv(ral.hw_exc_sts) | (1 << app)));
        end
      end
      if (cmd_sts[app] == CMD_STS_INVALID_CMD_SEQ) begin
        `DV_CHECK_EQ(cs_item[app].genbits_q.size(), 0)
        continue;
      end
      for (int i = 0; i < cs_item[app].cmd_data_q.size(); i++) begin
        cs_data[app] = (cs_item[app].cmd_data_q[i] << i * CmdBusWidth) +
                       cs_data[app];
      end
      // Right-extend partial adata with zeros.
      cs_data[app] = cs_data[app] << (CSRNG_BUS_WIDTH -
                                      cs_item[app].cmd_data_q.size() * CmdBusWidth);
      cov_vif.cg_cmds_sample(app, cs_item[app], cmd_flag0_previous[app]);

      case (cs_item[app].acmd)
        INS, RES: begin
          // Record previous flag0 only after INS or RES commands.
          cmd_flag0_previous[app] = cs_item[app].flags;
          if (cs_item[app].flags != MuBi4True) begin
            // Get seed
            bit disabled;
            wait_es_item_or_disable(app, disabled);
            if (disabled) begin
              `uvm_info(`gfn,
                  $sformatf("Aborting wait for entropy due to CSRNG disable during %s of app %0d",
                  cs_item[app].acmd.name(), app), UVM_MEDIUM)
              continue;
            end
            es_item[app] = es_item_q[app].pop_front();
            es_data[app] = es_item[app].d_data[CSRNG_BUS_WIDTH-1:0];
            fips[app]    = es_item[app].d_data[CSRNG_BUS_WIDTH];
          end
          if (cs_item[app].acmd == INS) begin
            ctr_drbg_instantiate(app, es_data[app], cs_data[app], fips[app]);
          end else begin
            ctr_drbg_reseed(app, es_data[app], cs_data[app], fips[app]);
          end
        end
        GEN: begin
          ctr_drbg_generate(app, cs_item[app].glen, cs_item[app].clen, cs_data[app]);
          if (!abort_pending[app] && !restored[app]) begin
            `DV_CHECK_EQ_FATAL(cs_item[app].genbits_q.size(), cs_item[app].glen)
          end
          `DV_CHECK_EQ_FATAL(cs_item[app].genbits_q.size(), delivered[app])
          for (int i = 0; i < delivered[app]; i++) begin
            `DV_CHECK_EQ_FATAL(cs_item[app].genbits_q[i], prd_genbits_q[app][i])
            // Check if the FIPS compliance bit is set correctly.
            `DV_CHECK_EQ_FATAL(cs_item[app].fips_q[i], cfg.compliance[app])
            cov_vif.cg_csrng_genbits_sample(
                .genbits_fips(cs_item[app].fips_q[i]),
                .genbits_fips_previous(genbits_fips_previous[app]),
                .app(app),
                .valid(1'b1),
                .record_transition(genbits_fips_received[app]));
            genbits_fips_previous[app] = cs_item[app].fips_q[i];
            genbits_fips_received[app] = 1'b1;
          end
          // SW can stop partway through a block. Compare every word that
          // crossed TL before discarding the unread suffix on abort/restore.
          if (app == cfg.m_sw_app_idx && hw_genbits_reg_q.size()) begin
            `DV_CHECK_FATAL(abort_pending[app] || restored[app])
            `DV_CHECK_LT_FATAL(delivered[app], prd_genbits_q[app].size())
            foreach (hw_genbits_reg_q[i]) begin
              `DV_CHECK_EQ_FATAL(hw_genbits_reg_q[i],
                                 prd_genbits_q[app][delivered[app]][i*TL_DW +: TL_DW])
            end
            hw_genbits_reg_q.delete();
          end
          if (abort_pending[app]) begin
            ctr_drbg_uninstantiate(app);
            abort_status[app] <= 1;
          end
          abort_pending[app] = 0;
          restored[app] = 0;
          gen_len[app] = 0;
          delivered[app] = 0;
          // Deletes the predicted genbits before the next comparison.
          prd_genbits_q[app].delete();
        end
        UPD: begin
          `uvm_info(`gfn, $sformatf("Update of app %0d", app), UVM_MEDIUM)
          ctr_drbg_update(app, cs_data[app]);
        end
        UNI: begin
          ctr_drbg_uninstantiate(app);
        end
        default: begin
          // Expect the next acknowledgement to return an error.
          cmd_sts[app] = CMD_STS_INVALID_ACMD;
        end
      endcase
    end
  endtask
endclass
