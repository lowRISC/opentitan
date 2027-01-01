// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class csrng_base_vseq extends cip_base_vseq #(
    .RAL_T               (csrng_reg_block),
    .CFG_T               (csrng_env_cfg),
    .COV_T               (csrng_env_cov),
    .VIRTUAL_SEQUENCER_T (csrng_virtual_sequencer)
  );
  `uvm_object_utils(csrng_base_vseq)
  `uvm_object_new

  bit                    do_csrng_init = 1'b1;
  bit [TL_DW-1:0]        rdata;
  bit [3:0]              alt_flags;
  virtual csrng_cov_if   cov_vif;

  push_pull_host_seq#(.HostDataWidth(csrng_pkg::CmdBusWidth)) m_edn_push_seq[];

  virtual task body();
    if (!uvm_config_db#(virtual csrng_cov_if)::get(null, "*.env" , "csrng_cov_if", cov_vif)) begin
      `uvm_fatal(`gfn, $sformatf("Failed to get csrng_cov_if from uvm_config_db"))
    end

    cov_vif.cg_cfg_sample(.cfg(cfg), .enable(cfg.enable), .regwen(cfg.regwen));
  endtask

  virtual task dut_init(string reset_kind = "HARD");
    cfg.lc_hw_debug_en_vif.drive(.val(cfg.lc_hw_debug_en));

    super.dut_init(reset_kind);

    if (do_csrng_init) csrng_init();
  endtask

  virtual task dut_shutdown();
    // check for pending csrng operations and wait for them to complete
    // TODO(#19031): Remove this task once scoreboard checks that its queues are empty.
  endtask

  // setup basic csrng features
  virtual task csrng_init();
    // In cases where we are testing alert scenarios using invalid register configurations
    // we must first disable the DUT assertions to allow the environment to catch the alerts
    if (cfg.use_invalid_mubi) begin
      cfg.csrng_assert_vif.assert_off_alert();
    end

    // Enables
    csr_wr(.ptr(ral.regwen), .value(cfg.regwen));
    csr_wr(.ptr(ral.fips_force), .value(cfg.fips_force));
    ral.ctrl.enable.set(cfg.enable);
    ral.ctrl.sw_app_enable.set(cfg.sw_app_enable);
    ral.ctrl.read_int_state.set(cfg.read_int_state);
    ral.ctrl.write_int_state.set(cfg.write_int_state);
    ral.ctrl.fips_force_enable.set(cfg.fips_force_enable);
    csr_update(.csr(ral.ctrl));
    csr_wr(.ptr(ral.int_state_read_enable_regwen), .value(cfg.int_state_read_enable_regwen));
    ral.int_state_read_enable.set(cfg.int_state_read_enable);
    csr_update(.csr(ral.int_state_read_enable));
  endtask

  task wait_cmd_req_done(uint exp_sts=CMD_STS_SUCCESS);
    // Sample while SW app is not ready
    cov_vif.cg_err_code_sample(.err_code(32'b0));
    csr_spinwait_or_edn_rst_n(.ptr(ral.intr_state.cs_cmd_req_done), .exp_data(1'b1));
    if (edn_under_reset()) return;
    // TODO(#22219): Move this check to the scoreboard.
    csr_rd_check(.ptr(ral.sw_cmd_sts.cmd_sts), .compare_value(exp_sts));
    check_interrupts(.interrupts((1 << CmdReqDone)), .check_set(1'b1));
  endtask

  function automatic bit edn_under_reset();
    foreach(cfg.m_edn_agent_cfg[i]) begin
      if (cfg.m_edn_agent_cfg[i].in_reset) return 1;
    end

    // This function return value is a type bit. Hence we don't need to explicitly return 0 here if
    // EDN is not in reset.
  endfunction

  // Wait for a CSR to contain an expected value or EDN to be reset, whichever happens first.  This
  // is useful for the SW app interface, which behaves like an EDN agent in the sense that it can
  // stop requests at any time.  (For simplicity, we currently disable all EDN agents together.)
  task automatic csr_spinwait_or_edn_rst_n(input uvm_object ptr, input uvm_reg_data_t exp_data);
    `DV_SPINWAIT(
      forever begin
        uvm_reg_data_t act_data;
        if (edn_under_reset()) break;
        csr_rd(.ptr(ptr), .value(act_data));
        if (act_data == exp_data) break;
      end,
      "timeout waiting for a CSR to contain an expected value or for EDN to be reset",
      1_000_000_000 /* 1e9 ns = 1 s; practically forever */
    )
  endtask

  task send_cmd_req(uint app, csrng_item cs_item, bit await_response=1'b1, bit edn_rst_as_ack=1'b1,
                    csrng_pkg::csrng_cmd_sts_e exp_sts=CMD_STS_SUCCESS, bit await_genbits=1'b1);
    bit [csrng_pkg::CmdBusWidth-1:0] cmd;
    // Gen cmd_req
    if ((cs_item.acmd != INS) && (cs_item.acmd != RES)) begin
      `DV_CHECK_STD_RANDOMIZE_FATAL(alt_flags)
      cmd = {cs_item.glen, alt_flags, cs_item.clen, 1'b0, cs_item.acmd};
    end
    else begin
      cmd = {cs_item.glen, cs_item.flags, cs_item.clen, 1'b0, cs_item.acmd};
    end
    if (app != cfg.m_sw_app_idx) begin
      if (edn_under_reset()) begin
        `uvm_info(`gfn, "HW app stopped due to EDN reset", UVM_HIGH)
        return;
      end
      cfg.m_edn_agent_cfg[app].m_cmd_push_agent_cfg.add_h_user_data(cmd);
      m_edn_push_seq[app].num_trans = cs_item.clen + 1;
      for (int i = 0; i < cs_item.clen; i++)
        cfg.m_edn_agent_cfg[app].m_cmd_push_agent_cfg.add_h_user_data(
            cs_item.cmd_data_q.pop_front());
      fork
        // Drive cmd_req
        m_edn_push_seq[app].start(p_sequencer.edn_sequencer_h[app].m_cmd_push_sequencer);
      join_none
      if (await_response) begin
        // Wait for ack
        if (edn_rst_as_ack) cfg.m_edn_agent_cfg[app].vif.wait_cmd_ack_or_rst_n();
        else cfg.m_edn_agent_cfg[app].vif.wait_cmd_ack();
        // TODO(#22219): Move this check to the scoreboard.
        `DV_CHECK(cfg.m_edn_agent_cfg[app].vif.mon_cb.cmd_rsp.csrng_rsp_sts == exp_sts);
      end
    end
    else begin
      // Wait for CSRNG cmd_rdy
      csr_spinwait_or_edn_rst_n(.ptr(ral.sw_cmd_sts.cmd_rdy), .exp_data(1'b1));
      if (edn_under_reset()) begin
        `uvm_info(`gfn, "SW app stopped due to EDN reset", UVM_HIGH)
        return;
      end

      csr_wr(.ptr(ral.cmd_req), .value(cmd));
      if (edn_under_reset()) begin
        `uvm_info(`gfn, "SW app stopped due to EDN reset", UVM_HIGH)
        return;
      end

      for (int i = 0; i < cs_item.clen; i++) begin
        cmd = cs_item.cmd_data_q.pop_front();
        // Wait for CSRNG cmd_rdy
        csr_spinwait_or_edn_rst_n(.ptr(ral.sw_cmd_sts.cmd_rdy), .exp_data(1'b1));
        if (edn_under_reset()) begin
          `uvm_info(`gfn, "SW app stopped due to EDN reset", UVM_HIGH)
          return;
        end

        csr_wr(.ptr(ral.cmd_req), .value(cmd));
        if (edn_under_reset()) begin
          `uvm_info(`gfn, "SW app stopped due to EDN reset", UVM_HIGH)
          return;
        end
      end
      if ((cs_item.acmd == csrng_pkg::GEN) && await_genbits) begin
        mubi4_t sw_app_enable = mubi4_t'(`gmv(ral.ctrl.sw_app_enable));
        for (int i = 0; i < cs_item.glen; i++) begin
          csr_spinwait_or_edn_rst_n(.ptr(ral.genbits_vld.genbits_vld), .exp_data(1'b1));
          if (edn_under_reset()) begin
            `uvm_info(`gfn, "SW app stopped due to EDN reset", UVM_HIGH)
            return;
          end
          // GENBITS reads as 0 and is not consumed while SW_APP_ENABLE is not true, so enable it
          // to read the block out.
          if (sw_app_enable != MuBi4True) begin
            csr_rd(.ptr(ral.genbits.genbits), .value(rdata));
            ral.ctrl.sw_app_enable.set(MuBi4True);
            csr_update(ral.ctrl);
          end
          for (int i = 0; i < csrng_pkg::GENBITS_BUS_WIDTH/TL_DW; i++) begin
            csr_rd(.ptr(ral.genbits.genbits), .value(rdata));
            if (edn_under_reset()) begin
              `uvm_info(`gfn, "SW app stopped due to EDN reset", UVM_HIGH)
              break;
            end
          end
          if (sw_app_enable != MuBi4True) begin
            ral.ctrl.sw_app_enable.set(sw_app_enable);
            csr_update(ral.ctrl);
          end
        end
      end
      if (await_response) begin
        wait_cmd_req_done(exp_sts);
      end
    end
  endtask // send_cmd_req

  task force_path(string path1, string path2, bit value1, bit value2);
    if (!uvm_hdl_check_path(path1)) begin
      `uvm_fatal(`gfn, "\n\t ----| PATH NOT FOUND")
    end else begin
      `DV_CHECK(uvm_hdl_force(path1, value1));
    end
    if (!uvm_hdl_check_path(path2)) begin
      `uvm_fatal(`gfn, "\n\t ----| PATH NOT FOUND")
    end else begin
      `DV_CHECK(uvm_hdl_force(path2, value2));
    end
  endtask // force_path

  task force_fifo_readwrite_err(string path1, string path2, string path3, bit value1, bit value2,
                            bit[3:0] value3, uvm_reg_field reg_field, bit exp_data);
    if (!uvm_hdl_check_path(path3)) begin
      `uvm_fatal(`gfn, "\n\t ----| PATH NOT FOUND")
    end else begin
      `DV_CHECK(uvm_hdl_force(path3, value3));
    end
    force_path(path1, path2, value1, value2);
    // Check register value
    csr_spinwait(.ptr(reg_field), .exp_data(exp_data));
    `DV_CHECK(uvm_hdl_release(path1));
    `DV_CHECK(uvm_hdl_release(path2));
    `DV_CHECK(uvm_hdl_release(path3));
  endtask // force_fifo_readwrite_err

  task force_fifo_err(string path1, string path2, bit value1, bit value2,
                      uvm_reg_field reg_field, bit exp_data);
    force_path(path1, path2, value1, value2);
    // Check register value
    csr_spinwait(.ptr(reg_field), .exp_data(exp_data));
    `DV_CHECK(uvm_hdl_release(path1));
    `DV_CHECK(uvm_hdl_release(path2));
  endtask // force_fifo_err

  task force_fifo_err_exception(string path1, string path2, bit value1, bit value2,
                                bit value3, uvm_reg_field reg_field, bit exp_data);
    force_path(path1, path2, value1, value2);
    // Check register value
    csr_spinwait(.ptr(reg_field), .exp_data(exp_data));
    `DV_CHECK(uvm_hdl_force(path1, value3));
    `DV_CHECK(uvm_hdl_release(path2));
  endtask // force_fifo_err_exception

  task force_all_fifo_errs(string paths [6], bit values [6], string path_exts [6],
                           uvm_reg_field reg_field, bit exp_data, int case_state);
    int    index1 [$], index2 [$], index3 [$];
    string path_wvld, path_wrdy, path_wdata, path_rdata, path_rrdy, path_rvld;
    bit    val_wvld, val_wrdy, val_wdata, val_rdata, val_rrdy, val_rvld;

    case (case_state)
      fifo_write: begin // fifo write err
        index1     = path_exts.find_index(x) with (x == "wvld");
        index2     = path_exts.find_index(x) with (x == "wrdy");
        index3     = path_exts.find_index(x) with (x == "wdata");
        path_wvld  = paths[index1[0]];
        path_wrdy  = paths[index2[0]];
        path_wdata = paths[index3[0]];
        val_wvld   = values[index1[0]];
        val_wrdy   = values[index2[0]];
        val_wdata  = values[index3[0]];
        force_fifo_readwrite_err(path_wvld, path_wrdy, path_wdata, val_wvld, val_wrdy, val_wdata,
                                 reg_field, exp_data);
      end
      fifo_read: begin // fifo read err
        index1     = path_exts.find_index(x) with (x == "rrdy");
        index2     = path_exts.find_index(x) with (x == "rvld");
        index3     = path_exts.find_index(x) with (x == "rdata");
        path_rrdy  = paths[index1[0]];
        path_rvld  = paths[index2[0]];
        path_rdata = paths[index3[0]];
        val_rrdy   = values[index1[0]];
        val_rvld   = values[index2[0]];
        val_rdata  = values[index3[0]];
        force_fifo_readwrite_err(path_rrdy, path_rvld, path_rdata, val_rrdy, val_rvld, val_rdata,
                                 reg_field, exp_data);
      end
      fifo_state: begin // fifo state err
        index1    = path_exts.find_index(x) with (x == "wrdy");
        index2    = path_exts.find_index(x) with (x == "rvld");
        path_wrdy = paths[index1[0]];
        path_rvld = paths[index2[0]];
        val_wrdy  = values[index1[0]];
        val_rvld  = values[index2[0]];
        force_fifo_err(path_wrdy, path_rvld, val_wrdy, val_rvld, reg_field, exp_data);
      end
      default: begin
        `uvm_fatal(`gfn, "Invalid case! (bug in environment)")
      end
    endcase // case (case_state)
  endtask // force_all_fifo_errs

  task force_all_fifo_errs_exception(string paths [6], bit values [6],string path_exts [6],
                                     uvm_reg_field reg_field, bit exp_data, int case_state);
    int    index1 [$], index2 [$];
    string path_wvld, path_wrdy, path_rrdy, path_rvld;
    bit    val_wvld, val_wrdy, val_rrdy, val_rvld;
    case (case_state)
      fifo_write: begin // fifo write err
        index1    = path_exts.find_index(x) with (x == "wvld");
        index2    = path_exts.find_index(x) with (x == "wrdy");
        path_wvld = paths[index1[0]];
        path_wrdy = paths[index2[0]];
        val_wvld  = values[index1[0]];
        val_wrdy  = values[index2[0]];
        force_fifo_err(path_wvld, path_wrdy, val_wvld, val_wrdy, reg_field, exp_data);
      end
      fifo_read: begin // fifo read err
        index1    = path_exts.find_index(x) with (x == "rrdy");
        index2    = path_exts.find_index(x) with (x == "rvld");
        path_rrdy = paths[index1[0]];
        path_rvld = paths[index2[0]];
        val_rrdy  = values[index1[0]];
        val_rvld  = values[index2[0]];
        force_fifo_err_exception(path_rrdy, path_rvld, val_rrdy, val_rvld, 1'b0,
                                 reg_field, exp_data);
      end
      fifo_state: begin // fifo state err
        index1    = path_exts.find_index(x) with (x == "wrdy");
        index2    = path_exts.find_index(x) with (x == "rvld");
        path_wrdy = paths[index1[0]];
        path_rvld = paths[index2[0]];
        val_wrdy  = values[index1[0]];
        val_rvld  = values[index2[0]];
        force_fifo_err(path_wrdy, path_rvld, val_wrdy, val_rvld, reg_field, exp_data);
      end
      default: begin
        `uvm_fatal(`gfn, "Invalid case! (bug in environment)")
      end
    endcase // case (case_state)
  endtask // force_all_fifo_errs_exception

  task force_path_err(string path, bit [7:0] value, uvm_reg_field reg_field,
                      bit exp_data);
    if (!uvm_hdl_check_path(path)) begin
      `uvm_fatal(`gfn, $sformatf("\n\t ----| PATH NOT FOUND"))
    end else begin
      `DV_CHECK(uvm_hdl_force(path, value));
      cfg.clk_rst_vif.wait_clks(50);
      `DV_CHECK(uvm_hdl_release(path));
      cfg.clk_rst_vif.wait_clks(50);
      // Check register value
      csr_rd_check(.ptr(reg_field), .compare_value(exp_data));
    end
  endtask // force_path_err

  task force_cnt_err(string path, uvm_reg_field reg_field, bit exp_data, int ctr_width);
    bit[31:0] tmp_cnt, bit_flip_mask, tamper_cnt;
    if (ctr_width > 32) begin
      `uvm_fatal(`gfn, $sformatf("\n\t ----| ctr_width greater than 32: %d %s", ctr_width, path))
    end
    if (!uvm_hdl_check_path(path)) begin
      `uvm_fatal(`gfn, $sformatf("\n\t ----| PATH NOT FOUND: %s", path))
    end else begin
      // Read the correct count value
      `DV_CHECK(uvm_hdl_read(path, tmp_cnt));
      // Randomize bit flip vector
      `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(bit_flip_mask, $onehot(bit_flip_mask);)
      // Make sure the random bit is within the ctr_width (this has a slight preference for lower
      // bits in case 32 is not divisible by ctr_width)
      while (bit_flip_mask > (32'h1 << (ctr_width-1))) begin
        bit_flip_mask = bit_flip_mask >> ctr_width;
      end
      // Flip the bit
      tamper_cnt = tmp_cnt ^ bit_flip_mask;
      // Write back count with flipped bit
      `DV_CHECK(uvm_hdl_force(path, tamper_cnt));
      cfg.clk_rst_vif.wait_clks(50);
      `DV_CHECK(uvm_hdl_release(path));
      cfg.clk_rst_vif.wait_clks(50);
      // Check register value
      csr_rd_check(.ptr(reg_field), .compare_value(exp_data));
    end
  endtask // force_cnt_err

  // Find the first or last index in the original string where the target character appears
  function automatic int find_index (byte target, string original_str, string which_index);
    int        index = -1;
    case (which_index)
      "first": begin
        for (int i = original_str.len() - 1; i >= 0; i--) begin
          if (original_str[i] == target) index = i;
        end
      end
      "last": begin
        for (int i = 0; i < original_str.len(); i++) begin
          if (original_str[i] == target) index = i;
        end
      end
      default: begin
        `uvm_fatal(`gfn, "Invalid index!")
      end
    endcase // case (which_index)
    if (index < 0) `uvm_fatal(`gfn, $sformatf("'%c' not found in %0s", target, original_str))
    return index;
  endfunction // find_index
endclass : csrng_base_vseq
