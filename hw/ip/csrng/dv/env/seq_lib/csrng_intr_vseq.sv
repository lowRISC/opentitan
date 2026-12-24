// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Test cs_cmd_req_done, cs_entropy_req, cs_hw_inst_exc and cs_fatal_err interrupts
// fired as expected

class csrng_intr_vseq extends csrng_base_vseq;
  `uvm_object_utils(csrng_intr_vseq)

  `uvm_object_new

  csrng_item   cs_item;
  bit [31:0]   backdoor_err_code_val;

  task release_ack_and_ack_sts(int inst_idx);
    string path_ack, path_ack_sts;

    // Get paths
    path_ack = $sformatf("tb.dut.u_csrng_core.cmd_stage_ack[%0d]", inst_idx);
    path_ack_sts = "tb.dut.u_csrng_core.cmd_stage_ack_sts";

    // Release signals
    if (!uvm_hdl_release(path_ack)) begin
      `uvm_error(`gfn, $sformatf("Path %s could not be released", path_ack))
    end
    if (!uvm_hdl_release(path_ack_sts)) begin
      `uvm_error(`gfn, $sformatf("Path %s could not be released", path_ack_sts))
    end
  endtask

  task test_cs_cmd_req_done();
    cs_item = csrng_item::type_id::create("cs_item");

    // Write CSRNG Cmd_Req - Instantiate Command
    cs_item.acmd  = csrng_pkg::INS;
    cs_item.clen  = 'h0;
    cs_item.flags = MuBi4True;
    cs_item.glen  = 'h0;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(cfg.m_sw_app_idx, cs_item);

    // Write CSRNG Cmd_Req Register - Generate Command
    cs_item.acmd  = csrng_pkg::GEN;
    cs_item.clen  = 'h0;
    cs_item.flags = MuBi4True;
    cs_item.glen  = 'h1;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(cfg.m_sw_app_idx, cs_item);

    // Write CSRNG Cmd_Req Register - Uninstantiate Command
    cs_item.acmd  = csrng_pkg::UNI;
    cs_item.clen  = 'h0;
    cs_item.flags = MuBi4True;
    cs_item.glen  = 'h0;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(cfg.m_sw_app_idx, cs_item);
  endtask // test_cs_cmd_req_done

  task test_cs_entropy_req();
    bit    seed_vld;
    string seed_vld_path = "tb.dut.u_csrng_core.seed_vld_q";
    cs_item = csrng_item::type_id::create("cs_item");

    // Wait until CSRNG holds a seed, discard it via SEED_CLEAR and wait until CSRNG holds a new
    // one. Then stop entropy_src from delivering the next one.
    for (int i = 0; i < 2; i++) begin
      `DV_SPINWAIT(
        do begin
          cfg.clk_rst_vif.wait_clks(1);
          `DV_CHECK(uvm_hdl_read(seed_vld_path, seed_vld))
        end while (!seed_vld);,
        "timeout waiting for CSRNG to hold a seed")
      if (i == 0) begin
        fork
          csr_wr(.ptr(ral.seed_clear), .value(1'b1));
          `DV_WAIT(cfg.csrng_path_vif.seed_cleared_i, "SEED_CLEAR didn't discard the seed")
        join
      end
    end
    cfg.csrng_agents_vif.drive_entropy_src_disable(1);

    // Requesting a seed alone doesn't set the interrupt.
    csr_rd_check(.ptr(ral.intr_state.cs_entropy_req), .compare_value(1'b0));

    // Write CSRNG Cmd_Req - Instantiate Command, which consumes the held seed without blocking.
    cs_item.acmd  = csrng_pkg::INS;
    cs_item.clen  = 'h0;
    cs_item.flags = MuBi4False;
    cs_item.glen  = 'h0;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(cfg.m_sw_app_idx, cs_item);
    csr_rd_check(.ptr(ral.intr_state.cs_entropy_req), .compare_value(1'b0));

    // Write CSRNG Cmd_Req - Reseed Command, which is blocked until the next seed arrives.
    cs_item.acmd  = csrng_pkg::RES;
    cs_item.clen  = 'h0;
    cs_item.flags = MuBi4False;
    cs_item.glen  = 'h0;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(cfg.m_sw_app_idx, cs_item, .await_response(1'b0));

    // Expect/Clear interrupt bit
    csr_spinwait(.ptr(ral.intr_state.cs_entropy_req), .exp_data(1'b1));
    check_interrupts(.interrupts((1 << EntropyReq)), .check_set(1'b1));
    cfg.clk_rst_vif.wait_clks(100);
    // Make sure the interrupt bit is cleared and not set again while the reseed is still blocked
    csr_rd_check(.ptr(ral.intr_state.cs_entropy_req), .compare_value(1'b0));

    // Let entropy_src deliver the seed such that the reseed completes.
    cfg.csrng_agents_vif.drive_entropy_src_disable(0);
    wait_cmd_req_done();

    // Write CSRNG Cmd_Req Register - Generate Command
    cs_item.acmd  = csrng_pkg::GEN;
    cs_item.clen  = 'h0;
    cs_item.flags = MuBi4False;
    cs_item.glen  = 'h1;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(cfg.m_sw_app_idx, cs_item);

    // Write CSRNG Cmd_Req Register - Uninstantiate Command
    cs_item.acmd  = csrng_pkg::UNI;
    cs_item.clen  = 'h0;
    cs_item.flags = MuBi4True;
    cs_item.glen  = 'h0;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(cfg.m_sw_app_idx, cs_item);
  endtask // test_cs_entropy_req

  task trigger_invalid_acmd_sts_err(uint app);
    // Write an invalid command and expect the corresponding status response.
    `DV_CHECK_RANDOMIZE_FATAL(cs_item)
    cs_item.clen  = 'h0;
    cs_item.acmd  = cfg.which_invalid_acmd;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(app, cs_item, .exp_sts(CMD_STS_INVALID_ACMD));

    if (app != cfg.m_sw_app_idx) begin
      // Expect/Clear interrupt bit
      check_interrupts(.interrupts((1 << HwInstExc)), .check_set(1'b1));
      cfg.clk_rst_vif.wait_clks(100);
    end
    // Make sure the interrupt bit is cleared (or never raised for the SW instance)
    csr_rd_check(.ptr(ral.intr_state.cs_hw_inst_exc), .compare_value(1'b0));

    csr_rd(.ptr(ral.err_code), .value(backdoor_err_code_val));
    cov_vif.cg_err_code_sample(.err_code(backdoor_err_code_val));
  endtask // trigger_invalid_acmd_sts_err

  task trigger_invalid_seq_sts_err(uint app);
    // Write an invalid sequence of commands and expect the corresponding status response.
    if (cfg.which_cmd_inv_seq == INS) begin
      `DV_CHECK_RANDOMIZE_FATAL(cs_item)
      cs_item.acmd  = cfg.which_cmd_inv_seq;
      `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
      send_cmd_req(app, cs_item);
    end

    `DV_CHECK_RANDOMIZE_FATAL(cs_item)
    cs_item.acmd  = cfg.which_cmd_inv_seq;
    cs_item.clen  = 'h0;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(app, cs_item, .exp_sts(CMD_STS_INVALID_CMD_SEQ), .await_genbits(0));

    if (app != cfg.m_sw_app_idx) begin
      // Expect/Clear interrupt bit
      check_interrupts(.interrupts((1 << HwInstExc)), .check_set(1'b1));
      cfg.clk_rst_vif.wait_clks(100);
    end
    // Make sure the interrupt bit is cleared (or never raised for the SW instance)
    csr_rd_check(.ptr(ral.intr_state.cs_hw_inst_exc), .compare_value(1'b0));

    csr_rd(.ptr(ral.err_code), .value(backdoor_err_code_val));
    cov_vif.cg_err_code_sample(.err_code(backdoor_err_code_val));
  endtask // trigger_invalid_seq_sts_err

  task trigger_reseed_interval_sts_err(uint app);
    // Send cfg.reseed_interval + 1 generate commands and expect the corresponding status response.
    csr_wr(.ptr(ral.reseed_interval), .value(cfg.reseed_interval));

    if (cfg.which_cmd_inv_seq != INS) begin
      `DV_CHECK_RANDOMIZE_FATAL(cs_item)
      cs_item.acmd  = INS;
      `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
      send_cmd_req(app, cs_item);
    end
    `uvm_info(`gfn, $sformatf("Setting the reseed interval to %d", cfg.reseed_interval), UVM_DEBUG)
    for (int i = 0; i < cfg.reseed_interval; i++) begin
      `DV_CHECK_RANDOMIZE_FATAL(cs_item)
      cs_item.acmd  = GEN;
      cs_item.glen  = 'h1;
      `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
      send_cmd_req(app, cs_item);
    end
    `DV_CHECK_RANDOMIZE_FATAL(cs_item)
    cs_item.acmd  = GEN;
    cs_item.glen  = 'h1;
    cs_item.clen  = 'h0;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(app, cs_item, .exp_sts(CMD_STS_RESEED_CNT_EXCEEDED), .await_genbits(0));

    if (app != cfg.m_sw_app_idx) begin
      // Expect/Clear interrupt bit
      check_interrupts(.interrupts((1 << HwInstExc)), .check_set(1'b1));
      cfg.clk_rst_vif.wait_clks(100);
    end
    // Make sure the interrupt bit is cleared (or never raised for the SW instance)
    csr_rd_check(.ptr(ral.intr_state.cs_hw_inst_exc), .compare_value(1'b0));

    csr_rd(.ptr(ral.err_code), .value(backdoor_err_code_val));
    cov_vif.cg_err_code_sample(.err_code(backdoor_err_code_val));
  endtask // trigger_reseed_interval_sts_err

  task test_cmd_sts_errs(uint app);
    trigger_invalid_acmd_sts_err(app);
    trigger_invalid_seq_sts_err(app);
    trigger_reseed_interval_sts_err(app);

    ral.ctrl.enable.set(prim_mubi_pkg::MuBi4False);
    csr_update(.csr(ral.ctrl));
    cfg.clk_rst_vif.wait_clks(100);
    ral.ctrl.enable.set(prim_mubi_pkg::MuBi4True);
    csr_update(.csr(ral.ctrl));
  endtask // test_cmd_sts_errs

  task test_cs_fatal_err();
    string        path, path1, path2;
    bit           value1, value2;
    bit [7:0]     value3;
    bit [3:0]     value4;
    string        fifo_name, fld_name;
    int           first_index, last_index;
    string        fifo_base_path;
    string        path_exts [6] = {"wvld", "wrdy", "wdata", "rrdy", "rvld", "rdata"};
    string        fifo_forced_paths [6];
    bit           fifo_forced_values [6] = {1'b1, 1'b0, 1'b0, 1'b1, 1'b0, 1'b0};
    string        fifo_err_path [2][string];
    bit           fifo_err_value [2][string];
    string        path_key;

    fifo_err_path[0] = '{"write": "wvld", "read": "rrdy", "state": "wrdy"};
    fifo_err_path[1] = '{"write": "wrdy", "read": "rvld", "state": "rvld"};
    fifo_err_value[0] = '{"write": 1'b1, "read": 1'b1, "state": 1'b0};
    fifo_err_value[1] = '{"write": 1'b0, "read": 1'b0, "state": 1'b0};

    // Enable CSRNG
    ral.ctrl.enable.set(prim_mubi_pkg::MuBi4True);
    csr_update(.csr(ral.ctrl));
    // Enable intr_state
    csr_wr(.ptr(ral.intr_enable), .value(32'd15));

    fld_name = cfg.which_fatal_err.name();

    first_index = find_index("_", fld_name, "first");
    last_index = find_index("_", fld_name, "last");

    case (cfg.which_fatal_err) inside
      sfifo_cmd_error, sfifo_genbits_error: begin
        fifo_base_path = fld_name.substr(0, last_index-1);

        foreach (path_exts[i]) begin
          fifo_forced_paths[i] = cfg.csrng_path_vif.fifo_err_path(cfg.m_num_hw_apps,
                                                                  fifo_base_path,
                                                                  path_exts[i]);
        end
        force_all_fifo_errs(fifo_forced_paths, fifo_forced_values, path_exts,
                            ral.intr_state.cs_fatal_err, 1'b1, cfg.which_fifo_err);
      end
      cmd_stage_sm_error, main_sm_error, ctr_drbg_sm_error: begin
        path = cfg.csrng_path_vif.sm_err_path(fld_name.substr(0, last_index-1), cfg.m_num_hw_apps);
        force_path_err(path, 8'b0, ral.intr_state.cs_fatal_err, 1'b1);
      end
      aes_cipher_sm_error: begin
        // Get the path to the AES cipher core FSM. We need it in any case to test that AES enters
        // the terminal error state.
        string aes_fsm_path;
        logic [aes_pkg::CipherCtrlStateWidth-1:0] aes_fsm_state;
        if (aes_pkg::SP2V_LOGIC_HIGH[cfg.which_sp2v] == 1'b1) begin
          aes_fsm_path = cfg.csrng_path_vif.aes_cipher_fsm_err_path(cfg.which_sp2v, "p");
        end else begin
          aes_fsm_path = cfg.csrng_path_vif.aes_cipher_fsm_err_path(cfg.which_sp2v, "n");
        end
        case (cfg.which_aes_cm) inside
          fsm_sparse, fsm_redun: begin
            if (cfg.which_aes_cm == fsm_sparse) begin
              // Force an invalid state encoding.
              value3 = 8'b0;
            end else begin
              // Force a valid state encoding. We take a state in which the FSM is just for one
              // clock cycle to ensure it's detected no matter what the DUT is actually doing,
              // i.e., whether it is idle or stalled.
              value3 = {2'b00, {aes_pkg::CIPHER_CTRL_CLEAR_S}};
            end
            force_path_err(aes_fsm_path, value3, ral.intr_state.cs_fatal_err, 1'b1);
          end
          ctrl_sparse: begin
            // We force one rail of one of the mux control signals to another valid encoding. The
            // AES cipher core is idle here and already drives ADD_RK_INIT, so pick an encoding
            // that differs from the current value of the rail.
            if (aes_pkg::SP2V_LOGIC_HIGH[cfg.which_sp2v] == 1'b1) begin
              path = cfg.csrng_path_vif.aes_cipher_ctrl_err_path(cfg.which_sp2v, "p");
            end else begin
              path = cfg.csrng_path_vif.aes_cipher_ctrl_err_path(cfg.which_sp2v, "n");
            end
            `DV_CHECK(uvm_hdl_read(path, value3))
            value3 = (value3 == {3'b000, {aes_pkg::ADD_RK_INIT}}) ?
                     {3'b000, {aes_pkg::ADD_RK_ROUND}} : {3'b000, {aes_pkg::ADD_RK_INIT}};
            force_path_err(path, value3, ral.intr_state.cs_fatal_err, 1'b1);
          end
          ctr_redun: begin
            value4 = 4'hf;
            if (aes_pkg::SP2V_LOGIC_HIGH[cfg.which_sp2v] == 1'b1) begin
              path = cfg.csrng_path_vif.aes_cipher_rnd_ctr_err_path(cfg.which_sp2v, "p");
              force_path_err(path, value4, ral.intr_state.cs_fatal_err, 1'b1);
            end else begin
              path = cfg.csrng_path_vif.aes_cipher_rnd_ctr_err_path(cfg.which_sp2v, "n");
              force_path_err(path, value4, ral.intr_state.cs_fatal_err, 1'b1);
            end
          end
        endcase
        // Check that the AES cipher core FSM has entered the terminal error state.
        `DV_CHECK(uvm_hdl_read(aes_fsm_path, aes_fsm_state))
        `DV_CHECK_EQ(aes_fsm_state, aes_pkg::CIPHER_CTRL_ERROR)
      end
      ctr_error: begin
        path = (cfg.which_cnt == ctr_drbg_cnt) ? cfg.csrng_path_vif.ctr_drbg_ctr_err_path() :
                                                 cfg.csrng_path_vif.state_db_reg_ptr_err_path();
        force_path_err(path, 8'h01, ral.intr_state.cs_fatal_err, 1'b1);
      end
      fifo_write_error, fifo_read_error, fifo_state_error: begin
        fifo_name = cfg.which_fifo.name();
        path_key = fld_name.substr(first_index+1, last_index-1);

        path1 = cfg.csrng_path_vif.fifo_err_path(cfg.m_num_hw_apps, fifo_name,
                                                 fifo_err_path[0][path_key]);
        path2 = cfg.csrng_path_vif.fifo_err_path(cfg.m_num_hw_apps, fifo_name,
                                                 fifo_err_path[1][path_key]);
        value1 = fifo_err_value[0][path_key];
        value2 = fifo_err_value[1][path_key];

        force_fifo_err(path1, path2, value1, value2, ral.intr_state.cs_fatal_err, 1'b1);
      end
      default: begin
        `uvm_fatal(`gfn, "Invalid case! (bug in environment)")
      end
    endcase // case (cfg.which_fatal_err)
    csr_rd(.ptr(ral.err_code), .value(backdoor_err_code_val));
    cov_vif.cg_err_code_sample(.err_code(backdoor_err_code_val));

  endtask // test_cs_fatal_err

  task body();
    super.body();
    // Create EDN host sequences.
    m_edn_push_seq = new[cfg.m_num_hw_apps];
    for (int i = 0; i < cfg.m_num_hw_apps; i++) begin
      m_edn_push_seq[i] = push_pull_host_seq#(csrng_pkg::CmdBusWidth)::type_id::create
                                              ($sformatf("m_edn_push_seq[%0d]", i));
    end

    // Test cs_cmd_req_done interrupt
    // cs_cmd_req_done interrupt is checked in the send_cmd_req()
    test_cs_cmd_req_done();

    // Test cs_entropy_req interrupt
    test_cs_entropy_req();

    // Test the command status response errors and for the HW apps
    // the cs_hw_inst_exc interrupt.
    for (int app = 0; app < cfg.m_num_apps; app++) begin
      test_cmd_sts_errs(app);
    end

    // Skip the check that no fatal alert fired
    expect_fatal_alerts = 1'b1;

    // Turn off assertions
    `define CMD_STAGE_0 tb.dut.u_csrng_core.gen_cmd_stage[0].u_csrng_cmd_stage
    `define CMD_STAGE_1 tb.dut.u_csrng_core.gen_cmd_stage[1].u_csrng_cmd_stage
    `define CMD_STAGE_2 tb.dut.u_csrng_core.gen_cmd_stage[2].u_csrng_cmd_stage
    `define HIER_PATH(prefix, suffix) `"prefix.suffix`"
    `DV_ASSERT_CTRL_REQ("EntropySrcIf_ReqHighUntilAck_A_CTRL", 1'b0)
    `DV_ASSERT_CTRL_REQ("EntropySrcIf_AckAssertedOnlyWhenReqAsserted_A_CTRL", 1'b0)
    $assertoff(0, `HIER_PATH(`CMD_STAGE_0, CsrngCmdStageGenbitsFifoPushExpected_A));
    $assertoff(0, `HIER_PATH(`CMD_STAGE_1, CsrngCmdStageGenbitsFifoPushExpected_A));
    $assertoff(0, `HIER_PATH(`CMD_STAGE_2, CsrngCmdStageGenbitsFifoPushExpected_A));
    cfg.csrng_assert_vif.assert_off();

    // Test cs_fatal_err interrupt
    test_cs_fatal_err();

    // The alert sender latches a fatal alert request, so the alert repeats until the next reset.
    repeat (3) wait_alert_trigger("fatal_alert", .wait_complete(1));

    cfg.clk_rst_vif.wait_clks(50);
    // Clear intr_enable
    csr_wr(.ptr(ral.intr_enable), .value(32'h0));
    ral.ctrl.enable.set(prim_mubi_pkg::MuBi4False);
    ral.ctrl.sw_app_enable.set(prim_mubi_pkg::MuBi4True);
    csr_update(.csr(ral.ctrl));
    // Clear intr_state
    csr_wr(.ptr(ral.intr_state), .value(32'd15));
    cfg.clk_rst_vif.wait_clks(100);

    if (cfg.which_fatal_err inside {cmd_stage_sm_error, main_sm_error, ctr_drbg_sm_error,
                                    aes_cipher_sm_error, ctr_error}) begin
      // These errors are either not gated with the module enable or they cause the main FSM to
      // escalate of which the alert output itself isn't gated with the module enable. After
      // clearing the interrupt state register, the cs_fatal_err interrupt bit again gets asserted.
      // The interrupt enable just affetcs the signaling of the actual interrupt.
      csr_rd_check(.ptr(ral.intr_state), .compare_value(4'b1000));
    end else begin
      // These errors are gated with the module enable. As the module has been switched off now,
      // these are not expected to re-propagate into the interrupt state register after clearing.
      csr_rd_check(.ptr(ral.intr_state), .compare_value(4'b0));
    end

    // Turn assertions back on
    `DV_ASSERT_CTRL_REQ("EntropySrcIf_ReqHighUntilAck_A_CTRL", 1'b1)
    `DV_ASSERT_CTRL_REQ("EntropySrcIf_AckAssertedOnlyWhenReqAsserted_A_CTRL", 1'b1)
    $asserton(0, `HIER_PATH(`CMD_STAGE_0, CsrngCmdStageGenbitsFifoPushExpected_A));
    $asserton(0, `HIER_PATH(`CMD_STAGE_1, CsrngCmdStageGenbitsFifoPushExpected_A));
    $asserton(0, `HIER_PATH(`CMD_STAGE_2, CsrngCmdStageGenbitsFifoPushExpected_A));
    cfg.csrng_assert_vif.assert_on();
    `undef CMD_STAGE_0
    `undef CMD_STAGE_1
    `undef CMD_STAGE_2
    `undef HIER_PATH

  endtask : body

endclass : csrng_intr_vseq
