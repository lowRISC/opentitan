// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class csrng_gen_abort_vseq extends csrng_base_vseq;
  `uvm_object_utils(csrng_gen_abort_vseq)
  `uvm_object_new

  virtual task csrng_init();
    cfg.sw_app_enable = MuBi4True;
    cfg.read_int_state = MuBi4True;
    cfg.int_state_read_enable_regwen = 1;
    cfg.int_state_read_enable = (1 << cfg.m_num_apps) - 1;
    cfg.fips_force_enable = MuBi4False;
    super.csrng_init();
    csr_wr(.ptr(ral.ctrl.write_int_state), .value(MuBi4True));
    csr_wr(.ptr(ral.intr_enable), .value((1 << CmdReqDone) | (1 << HwInstExc)));
  endtask

  task command(uint app, acmd_e op, uint length = 1, bit start_only = 0,
               csrng_cmd_sts_e expected = CMD_STS_SUCCESS);
    csrng_item cmd = csrng_item::type_id::create("cmd");
    if (op == INS) begin
      `DV_CHECK_RANDOMIZE_WITH_FATAL(cmd, cmd.acmd == INS; cmd.flags == MuBi4True; cmd.clen == 12;)
    end else if (op == GEN && start_only) begin
      // Exercise clearing of nonzero Generate additional data on abort.
      `DV_CHECK_RANDOMIZE_WITH_FATAL(cmd, cmd.acmd == GEN; cmd.clen inside {[1:12]};)
      cmd.glen = length;
    end else begin
      cmd.acmd = op;
      cmd.flags = MuBi4True;
      cmd.clen = 0;
      cmd.glen = length;
    end
    send_cmd_req(.app(app), .cs_item(cmd), .await_response(!start_only), .edn_rst_as_ack(0),
                 .exp_sts(expected), .await_genbits(!start_only && expected == CMD_STS_SUCCESS));
  endtask

  task read_sw_words(uint words = GENBITS_BUS_WIDTH / TL_DW);
    csr_spinwait(.ptr(ral.genbits_vld.genbits_vld), .exp_data(1));
    repeat (words) csr_rd(.ptr(ral.genbits), .value(rdata));
  endtask

  // Stop after exactly count transfers. Backpressure keeps the request live
  // independently of software access latency or the random agent delays.
  task consume(uint app, uint count);
    if (app == cfg.m_sw_app_idx) begin
      repeat (count) read_sw_words();
    end else begin
      virtual csrng_if vif = cfg.m_edn_agent_cfg[app].vif;
      vif.stall_genbits = 0;
      repeat (count) begin
        do @(vif.mon_cb);
        while (!(vif.mon_cb.cmd_rsp.genbits_valid && vif.mon_cb.cmd_req.genbits_ready));
      end
      vif.stall_genbits = 1;
    end
  endtask

  task check_exception(uint app);
    if (app != cfg.m_sw_app_idx) begin
      csr_rd_check(.ptr(ral.hw_exc_sts), .compare_value(1 << app));
      check_interrupts(.interrupts(1 << HwInstExc), .check_set(1));
      csr_wr(.ptr(ral.hw_exc_sts), .value(0));
    end
    csr_rd_check(.ptr(ral.hw_exc_sts), .compare_value(0));
    csr_rd_check(.ptr(ral.intr_state), .compare_value(0));
  endtask

  task wait_recov_alert();
    // wait_ack_complete alone returns immediately on an idle interface.
    `DV_SPINWAIT(
      do @(cfg.m_alert_agent_cfgs["recov_alert"].vif.monitor_cb);
      while (!cfg.m_alert_agent_cfgs["recov_alert"].vif.get_alert());
      cfg.m_alert_agent_cfgs["recov_alert"].vif.wait_ack_complete();,
      "Expected recoverable alert handshake", 100_000)
  endtask

  task check_alert(uvm_reg_field cause);
    csr_rd_check(.ptr(ral.recov_alert_sts), .compare_value(1 << cause.get_lsb_pos()));
    csr_wr(.ptr(ral.recov_alert_sts), .value(0));
    csr_rd_check(.ptr(ral.recov_alert_sts), .compare_value(0));
  endtask

  task check_zeroized(uint app);
    // Include the Generate additional data and flags skipped by the usual
    // key, V and reseed-counter comparison.
    csr_wr(.ptr(ral.int_state_num), .value(app));
    repeat (StateDbNumRegState) csr_rd_check(.ptr(ral.int_state_val), .compare_value(0));
    csr_rd_check(.ptr(ral.reseed_counter[app]), .compare_value(0));
    csr_rd_check(.ptr(ral.int_state_sts), .compare_value(0));
  endtask

  task check_recovery(uint app);
    acmd_e rejected[] = '{RES, UPD, GEN};
    foreach (rejected[i]) begin
      fork
        wait_recov_alert();
        command(.app(app), .op(rejected[i]), .expected(CMD_STS_INVALID_CMD_SEQ));
      join
      check_alert(ral.recov_alert_sts.cmd_stage_invalid_cmd_seq_alert);
      check_exception(app);
    end
    check_zeroized(app);
    command(app, INS);
    command(app, GEN);
    cfg.check_internal_state(app, 1);
  endtask

  task halt_instance();
    csr_wr(.ptr(ral.int_state_halt), .value(MuBi4True));
    csr_spinwait(.ptr(ral.int_state_sts.halted), .exp_data(1));
    check_interrupts(.interrupts(1 << CmdReqDone), .check_set(1));
  endtask

  task restore_final(bit mixed);
    bit [TL_DW-1:0] saved[StateDbNumRegState];
    foreach (saved[i]) csr_rd(.ptr(ral.int_state_val), .value(saved[i]));
    // Instantiated, Generate in progress and no more blocks to generate.
    `DV_CHECK_EQ_FATAL(saved[StateDbNumRegState-1][14:2], 13'h1000)
    `DV_CHECK_EQ_FATAL(saved[StateDbNumRegState-1][0], 1)
    // After a full read the pointer wraps. A read of word zero followed by
    // writes of words 1..25 must cancel the abort just like 26 writes.
    foreach (saved[i]) begin
      if (mixed && i == 0) csr_rd_check(.ptr(ral.int_state_val), .compare_value(saved[i]));
      else csr_wr(.ptr(ral.int_state_val), .value(saved[i]));
    end
    csr_rd_check(.ptr(ral.int_state_sts), .compare_value(3'b101));
  endtask

  task check_status(uint app, bit aborted);
    foreach (ral.gen_abort_status[i]) begin
      csr_rd_check(.ptr(ral.gen_abort_status[i]), .compare_value(aborted && i == app));
    end
    if (aborted) begin
      csr_wr(.ptr(ral.gen_abort_status[app]), .value(0));
      csr_rd_check(.ptr(ral.gen_abort_status[app]), .compare_value(1));
      csr_wr(.ptr(ral.gen_abort_status[app]), .value(1));
      csr_rd_check(.ptr(ral.gen_abort_status[app]), .compare_value(0));
    end
  endtask

  // Separate the two sides of the completion boundary by one clock. The
  // request is registered. A transfer on the TL address handshake precedes
  // the request, while one on the following edge coincides with it.
  task race_last_block(uint app, bit late, bit poll_counter);
    virtual csrng_if vif = cfg.m_edn_agent_cfg[app].vif;
    virtual tl_if tl = cfg.m_tl_agent_cfg.vif;
    csrng_cmd_sts_e expected = late ? CMD_STS_SUCCESS : CMD_STS_GEN_ABORTED;
    `uvm_info(`gfn, $sformatf("HW final block app=%0d late=%b poll_counter=%b",
                              app, late, poll_counter), UVM_LOW)
    csr_wr(.ptr(ral.int_state_num), .value(app));
    command(app, GEN, 2, 1);
    consume(app, 1);
    csr_spinwait(.ptr(ral.int_state_sts.genbits_vld), .exp_data(1));
    // The final data can be valid before the state update finishes. Wait for
    // both conditions so a one-cycle difference in backpressure is decisive.
    if (poll_counter) begin
      csr_spinwait(.ptr(ral.reseed_counter[app]), .exp_data(cfg.reseed_counter[app] + 1));
    end else begin
      // Establish the same precondition without a TL read of RESEED_COUNTER.
      cfg.clk_rst_vif.wait_clks(250);
      csr_rd(.ptr(ral.reseed_counter[app]), .backdoor(1), .value(rdata));
      `DV_CHECK_EQ_FATAL(rdata, cfg.reseed_counter[app] + 1)
    end
    csr_rd_check(.ptr(ral.int_state_sts), .compare_value(3'b110));
    fork
      csr_wr(.ptr(ral.gen_abort[app]), .value(MuBi4True));
      if (late) wait_recov_alert();
      begin
        // Drive backpressure away from the sampling edge. Check that TL
        // did accept the intended write and the final handshake took place.
        do @(negedge tl.clk);
        while (!(tl.h2d.a_valid && tl.d2h.a_ready));
        if (late) vif.stall_genbits = 0;
        @(tl.mon_cb);
        `DV_CHECK_EQ_FATAL(tl.mon_cb.h2d.a_valid && tl.mon_cb.d2h.a_ready, 1)
        `DV_CHECK_EQ_FATAL(tl.mon_cb.h2d.a_address, ral.gen_abort[app].get_address())
        if (!late) begin
          vif.stall_genbits = 0;
          @(vif.mon_cb);
        end
        `DV_CHECK_EQ_FATAL(vif.mon_cb.cmd_rsp.genbits_valid, 1)
        `DV_CHECK_EQ_FATAL(vif.mon_cb.cmd_req.genbits_ready, 1)
        vif.wait_cmd_ack();
        `DV_CHECK_EQ_FATAL(vif.mon_cb.cmd_rsp.csrng_rsp_sts, expected)
      end
    join
    if (late) check_alert(ral.recov_alert_sts.gen_abort_invalid_alert);
    check_completion(app, !late);
  endtask

  task exercise(uint app, uint length, uint count, bit halt, bit restore = 0,
                bit locked = 0, uint drain_halted = 0, uint sw_words = 0,
                bit mixed_restore = 0);
    bit sw = app == cfg.m_sw_app_idx;
    bit aborted = !locked && !restore;
    csrng_cmd_sts_e expected = aborted ? CMD_STS_GEN_ABORTED : CMD_STS_SUCCESS;
    bit may_ack = 0;
    `uvm_info(`gfn, $sformatf("GEN app=%0d length=%0d read=%0d halt=%b restore=%b locked=%b",
              app, length, count + drain_halted, halt, restore, locked), UVM_LOW)
    if (sw_words) begin
      `DV_CHECK_FATAL(sw && sw_words < GENBITS_BUS_WIDTH / TL_DW)
    end
    if (sw_words || mixed_restore) begin
      `uvm_info(`gfn, $sformatf("GEN prefix words=%0d mixed_restore=%b", sw_words, mixed_restore),
                UVM_LOW)
    end
    csr_wr(.ptr(ral.int_state_num), .value(app));
    fork
      if (!sw) begin
        virtual csrng_if vif = cfg.m_edn_agent_cfg[app].vif;
        vif.wait_cmd_ack();
        `DV_CHECK_EQ_FATAL(may_ack, 1, "Early Generate acknowledgement")
        `DV_CHECK_EQ_FATAL(vif.mon_cb.cmd_rsp.csrng_rsp_sts, expected)
      end
      begin
        command(app, GEN, length, 1);
        consume(app, count);
        if (sw_words && !halt) read_sw_words(sw_words);
        // For the first unhalted case issue the request at a random offset
        // from the start of Generate, without waiting for the first output.
        if (count == 0 && !halt) begin
          csr_spinwait(.ptr(ral.int_state_sts.gen_in_progress), .exp_data(1));
        end else begin
          csr_spinwait(.ptr(ral.int_state_sts.genbits_vld), .exp_data(1));
        end
        // SW has a word packer in front of the reader. Let the following
        // block reach the command stage before halting on the final block.
        if (sw && halt) command(0, GEN, 2);
        if (halt) halt_instance();
        if (count != 0 || halt) begin
          csr_rd_check(.ptr(ral.int_state_sts), .compare_value({2'b11, halt}));
        end
        if (drain_halted) consume(app, drain_halted);
        if (sw) csr_rd_check(.ptr(ral.sw_cmd_sts.cmd_ack), .compare_value(0));
        cfg.clk_rst_vif.wait_clks($urandom_range(1, 30));
        may_ack = !halt && !locked;
        csr_wr(.ptr(ral.gen_abort[app]), .value(MuBi4True));
        if (halt) begin
          // A different instance must be able to make progress while pending.
          command((app + 1) % cfg.m_num_hw_apps, GEN);
          check_status(app, 0);
          csr_rd_check(.ptr(ral.intr_state), .compare_value(0));
          if (sw) csr_rd_check(.ptr(ral.sw_cmd_sts.cmd_ack), .compare_value(0));
          csr_rd_check(.ptr(ral.int_state_sts),
                       .compare_value({1'b1, count + drain_halted < length, 1'b1}));
          // Pending abort must leave the buffered prefix readable until resume.
          if (sw_words) read_sw_words(sw_words);
          if (restore) begin
            restore_final(mixed_restore);
            if (sw) csr_rd_check(.ptr(ral.sw_cmd_sts.cmd_ack), .compare_value(0));
            csr_rd_check(.ptr(ral.intr_state), .compare_value(0));
          end
          may_ack = 1;
          csr_wr(.ptr(ral.int_state_halt), .value(MuBi4False));
        end
        if (locked) begin
          check_status(app, 0);
          may_ack = 1;
          if (sw) repeat (length - count) read_sw_words();
          else cfg.m_edn_agent_cfg[app].vif.stall_genbits = 0;
        end
        if (sw) begin
          // Exercise the documented polling order as well as the ACK-first
          // path in abort_during_update.
          if (aborted) csr_spinwait(.ptr(ral.gen_abort_status[app]), .exp_data(1));
          wait_cmd_req_done(expected);
        end
      end
    join
    check_completion(app, aborted);
  endtask

  task check_completion(uint app, bit aborted);
    csr_rd_check(.ptr(ral.gen_abort[app]), .compare_value(MuBi4False));
    if (app != cfg.m_sw_app_idx) begin
      @(cfg.m_edn_agent_cfg[app].vif.mon_cb);
      `DV_CHECK_EQ(cfg.m_edn_agent_cfg[app].vif.mon_cb.cmd_rsp.genbits_valid, 0)
      cfg.m_edn_agent_cfg[app].vif.stall_genbits = 0;
    end else begin
      csr_rd_check(.ptr(ral.sw_cmd_sts.cmd_ack), .compare_value(1));
      csr_rd_check(.ptr(ral.genbits_vld.genbits_vld), .compare_value(0));
    end
    csr_rd_check(.ptr(ral.int_state_sts), .compare_value(0));
    check_status(app, aborted);
    csr_rd_check(.ptr(ral.recov_alert_sts), .compare_value(0));
    if (aborted) begin
      check_exception(app);
      check_zeroized(app);
      check_recovery(app);
    end else begin
      csr_rd_check(.ptr(ral.intr_state), .compare_value(0));
      csr_rd_check(.ptr(ral.hw_exc_sts), .compare_value(0));
      cfg.check_internal_state(app, 1);
    end
  endtask

  // Drain the single block before the final state update. The command is
  // still active even though the consumer has taken all the data.
  task abort_during_update(uint app);
    uint a_delay = cfg.m_tl_agent_cfg.a_valid_delay_max;
    uint d_delay = cfg.m_tl_agent_cfg.d_ready_delay_max;
    `uvm_info(`gfn, $sformatf("Abort during final state update app=%0d", app), UVM_LOW)
    csr_wr(.ptr(ral.int_state_num), .value(app));
    cfg.m_tl_agent_cfg.a_valid_delay_max = 0;
    cfg.m_tl_agent_cfg.d_ready_delay_max = 0;
    command(app, GEN, 1, 1);
    consume(app, 1);
    fork
      if (app != cfg.m_sw_app_idx) begin
        virtual csrng_if vif = cfg.m_edn_agent_cfg[app].vif;
        vif.wait_cmd_ack();
        `DV_CHECK_EQ_FATAL(vif.mon_cb.cmd_rsp.csrng_rsp_sts, CMD_STS_GEN_ABORTED)
      end
      begin
        // Allow the registered GENBITS_VLD indication to reflect the read.
        cfg.clk_rst_vif.wait_clks(2);
        csr_rd_check(.ptr(ral.int_state_sts), .compare_value(3'b100));
        csr_wr(.ptr(ral.gen_abort[app]), .value(MuBi4True));
        if (app == cfg.m_sw_app_idx) wait_cmd_req_done(CMD_STS_GEN_ABORTED);
      end
    join
    cfg.m_tl_agent_cfg.a_valid_delay_max = a_delay;
    cfg.m_tl_agent_cfg.d_ready_delay_max = d_delay;
    check_completion(app, 1);
  endtask

  // Read both buffered blocks while halted. After resume the next write
  // can abort a remaining block, but is too late for a drained command.
  task abort_after_resume(bit one_left);
    uint app = cfg.m_sw_app_idx;
    `uvm_info(`gfn, $sformatf("SW resume one_left=%b", one_left), UVM_LOW)
    csr_wr(.ptr(ral.int_state_num), .value(app));
    command(app, GEN, 2 + one_left, 1);
    csr_spinwait(.ptr(ral.genbits_vld.genbits_vld), .exp_data(1));
    command(0, GEN, 2);
    halt_instance();
    repeat (StateDbNumRegState) csr_rd(.ptr(ral.int_state_val), .value(rdata));
    `DV_CHECK_EQ_FATAL(rdata[14:2], 13'h1000 + one_left)
    consume(app, 2);
    csr_rd_check(.ptr(ral.int_state_sts), .compare_value(3'b101));
    csr_rd_check(.ptr(ral.sw_cmd_sts.cmd_ack), .compare_value(0));
    csr_wr(.ptr(ral.int_state_halt), .value(MuBi4False));
    fork
      csr_wr(.ptr(ral.gen_abort[app]), .value(MuBi4True));
      if (!one_left) wait_recov_alert();
    join
    wait_cmd_req_done(one_left ? CMD_STS_GEN_ABORTED : CMD_STS_SUCCESS);
    if (!one_left) check_alert(ral.recov_alert_sts.gen_abort_invalid_alert);
    check_completion(app, one_left);
  endtask

  task invalid_request(uint app, bit malformed, bit halt, bit unread = 0);
    csr_wr(.ptr(ral.int_state_num), .value(app));
    command(app, GEN, 1, unread);
    if (unread) begin
      wait_cmd_req_done();
      csr_rd_check(.ptr(ral.sw_cmd_sts.cmd_ack), .compare_value(1));
      csr_rd_check(.ptr(ral.int_state_sts), .compare_value(3'b010));
    end
    if (halt) halt_instance();
    fork
      wait_recov_alert();
      csr_wr(.ptr(ral.gen_abort[app]), .value(malformed ? 4'h0 : MuBi4True));
    join
    check_alert(malformed ? ral.recov_alert_sts.gen_abort_field_alert :
                            ral.recov_alert_sts.gen_abort_invalid_alert);
    csr_rd_check(.ptr(ral.gen_abort[app]), .compare_value(MuBi4False));
    check_status(app, 0);
    if (unread) begin
      // An idle abort must not discard output from the completed command.
      csr_rd_check(.ptr(ral.int_state_sts), .compare_value(3'b010));
      read_sw_words();
    end
    csr_rd_check(.ptr(ral.int_state_sts), .compare_value(halt));
    csr_rd_check(.ptr(ral.intr_state), .compare_value(0));
    if (halt) csr_wr(.ptr(ral.int_state_halt), .value(MuBi4False));
    cfg.check_internal_state(app, 1);
  endtask

  task run_cases();
    for (uint app = 0; app < cfg.m_num_apps; app++) command(app, INS);
    for (uint app = 0; app < cfg.m_num_apps; app++) begin
      uint buffered = app == cfg.m_sw_app_idx ? 2 : 1;
      uint count = $urandom_range(1, 4);
      invalid_request(app, 0, 0);
      invalid_request(app, 0, 1);
      invalid_request(app, 1, 0);
      abort_during_update(app);
      if (app == cfg.m_sw_app_idx) begin
        invalid_request(app, 0, 0, .unread(1));
        abort_after_resume(1);
        abort_after_resume(0);
      end else begin
        for (int poll = 0; poll <= 1; poll++) begin
          race_last_block(app, 0, poll);
          race_last_block(app, 1, poll);
        end
      end
      for (int halt = 0; halt <= 1; halt++) begin
        exercise(app, 4, 0, halt);
        exercise(app, count + $urandom_range(3, 6), count, halt);
      end
      exercise(app, count + buffered, count, 0);
      exercise(app, count + buffered, count, 1, .drain_halted(buffered - 1));
      exercise(app, count + buffered, count, 1, .drain_halted(buffered));
      exercise(app, count + buffered, count, 1, .restore(1));
      exercise(app, count + buffered, count, 1, .restore(1), .mixed_restore(1));
      if (app == cfg.m_sw_app_idx) begin
        for (uint words = 1; words < GENBITS_BUS_WIDTH / TL_DW; words++) begin
          exercise(app, 4, 0, 0, .sw_words(words));
          exercise(app, 4, 1, 1, .sw_words(words));
          exercise(app, count + buffered, count, 1, .restore(1), .sw_words(words));
        end
      end
    end
    csr_wr(.ptr(ral.gen_abort_regwen), .value(0));
    csr_wr(.ptr(ral.gen_abort_regwen), .value(1));
    csr_rd_check(.ptr(ral.gen_abort_regwen), .compare_value(0));
    for (uint app = 0; app < cfg.m_num_apps; app++) begin
      exercise(app, 4, 1, 0, .locked(1));
      command(app, UNI);
    end
    csr_wr(.ptr(ral.intr_enable), .value(0));
  endtask

  virtual task body();
    super.body();
    `DV_CHECK_FATAL(cfg.get_en_scb_model())
    m_edn_push_seq = new[cfg.m_num_hw_apps];
    foreach (m_edn_push_seq[i]) begin
      m_edn_push_seq[i] = push_pull_host_seq#(csrng_pkg::CmdBusWidth)::type_id::create(
          $sformatf("m_edn_push_seq[%0d]", i));
    end
    // The clock frequency is randomized. Give every run the same cycle
    // budget, including slow clocks where this sequence can take over 10 ms.
    `uvm_info(`gfn, $sformatf("Generate abort clock period %0d ps",
                              cfg.clk_rst_vif.clk_period_ps), UVM_LOW)
    `DV_SPINWAIT_EXIT(
        run_cases();,
        cfg.clk_rst_vif.wait_clks(200_000);
        `uvm_fatal(`gfn, "Timeout exercising Generate abort after 200000 clocks")
    )
  endtask
endclass
