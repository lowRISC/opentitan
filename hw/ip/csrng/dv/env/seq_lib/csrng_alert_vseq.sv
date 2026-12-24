// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Test recoverable alerts with invalid mubi data type inputs and cs_bus_cmp_alert

class csrng_alert_vseq extends csrng_base_vseq;
  `uvm_object_utils(csrng_alert_vseq)

  `uvm_object_new

  bit [31:0]  exp_recov_alert_sts;
  csrng_item  cs_item;
  rand bit    flag0_flip_ins_cmd;
  rand acmd_e illegal_command;
  rand bit [3:0]  clen;
  rand bit [11:0] glen;


  virtual task reset_csrng_alert();

    `uvm_info(`gfn, $sformatf("Checking RECOV_ALERT_STS reset"), UVM_MEDIUM)
    // Toggle enable to put main FSM back into legal state.
    ral.ctrl.enable.set(prim_mubi_pkg::MuBi4False);
    csr_update(.csr(ral.ctrl));
    cfg.clk_rst_vif.wait_clks(100);
    ral.ctrl.enable.set(prim_mubi_pkg::MuBi4True);
    csr_update(.csr(ral.ctrl));

    // Clear recov_alert_sts register.
    csr_wr(.ptr(ral.recov_alert_sts), .value(32'b0));
    cfg.clk_rst_vif.wait_clks(100);
    // Check recov_alert_sts register has cleared.
    csr_rd_check(.ptr(ral.recov_alert_sts), .compare_value(0));

  endtask

  virtual task test_field_alerts();

    int           first_index;
    string        reg_name;
    string        fld_name;
    uvm_reg       csr;
    uvm_reg_field fld;

    `uvm_info(`gfn, $sformatf("Testing [enable/sw_app_enable/read_int_state]_field_alert"),
        UVM_MEDIUM)

    // Initiate with invalid mubi data.
    csrng_init();

    // Wait for the recoverable alert.
    `uvm_info(`gfn, $sformatf("Waiting for alert ack to complete"), UVM_MEDIUM)
    cfg.m_alert_agent_cfgs["recov_alert"].vif.wait_ack_complete();

    `uvm_info(`gfn, $sformatf("Checking RECOV_ALERT_STS register"), UVM_MEDIUM)
    reg_name = "recov_alert_sts";
    fld_name = cfg.which_invalid_mubi.name();

    first_index = find_index("_", fld_name, "first");
    csr = ral.get_reg_by_name(reg_name);
    fld = csr.get_field_by_name({fld_name.substr(first_index+1, fld_name.len()-1), "_field_alert"});

    exp_recov_alert_sts = 32'b0;
    exp_recov_alert_sts[fld.get_lsb_pos()] = 1;
    csr_rd_check(.ptr(ral.recov_alert_sts), .compare_value(exp_recov_alert_sts));
    // Since we already did a backdoor check, sampling with this value is sufficient.
    cov_vif.cg_recov_alert_sample(.recov_alert(exp_recov_alert_sts));

    cfg.clk_rst_vif.wait_clks(100);

    // Write valid values
    ral.ctrl.enable.set(prim_mubi_pkg::MuBi4True);
    ral.ctrl.sw_app_enable.set(prim_mubi_pkg::MuBi4True);
    ral.ctrl.read_int_state.set(prim_mubi_pkg::MuBi4True);
    csr_update(.csr(ral.ctrl));

    // Clear recov_alert_sts register.
    csr_wr(.ptr(ral.recov_alert_sts), .value(32'b0));

    cfg.clk_rst_vif.wait_clks(100);

    // Check recov_alert_sts register has cleared.
    csr_rd_check(.ptr(ral.recov_alert_sts), .compare_value(0));

    `uvm_info(`gfn, $sformatf("Testing acmd_flag0_field_alert on app interface %d for %s command",
        cfg.which_app_err_alert, flag0_flip_ins_cmd ? "INS" : "RES"), UVM_MEDIUM)

    cs_item = csrng_item::type_id::create("cs_item");

    // We run some CSRNG commands and either provide an invalid encoding for the FLAG0 field of an
    // Instantiate or a Reseed command.
    // Instantiate Command.
    cs_item.acmd  = csrng_pkg::INS;
    cs_item.clen  = 'h0;
    cs_item.flags = flag0_flip_ins_cmd ?
        get_rand_mubi4_val(.t_weight(0), .f_weight(0), .other_weight(1)) : MuBi4True;
    cs_item.glen  = 'h0;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(cfg.which_app_err_alert, cs_item, .edn_rst_as_ack(0));

    // Reseed Command.
    cs_item.acmd  = csrng_pkg::RES;
    cs_item.clen  = 'h0;
    cs_item.flags = !flag0_flip_ins_cmd ?
        get_rand_mubi4_val(.t_weight(0), .f_weight(0), .other_weight(1)) : MuBi4True;
    cs_item.glen  = 'h1;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(cfg.which_app_err_alert, cs_item, .edn_rst_as_ack(0));

    if (!flag0_flip_ins_cmd) begin
      // The previous command interpreting flag0 detected an invalid MuBi encoding. We need
      // to run another command with a valid MuBi encoded flag0 to clear the previous
      // value internally. Otherwise the corresponding RECOV_ALERT_STS status bit keeps getting
      // asserted.
      cs_item.acmd  = csrng_pkg::RES;
      cs_item.clen  = 'h0;
      cs_item.flags = MuBi4True;
      cs_item.glen  = 'h1;
      `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
      send_cmd_req(cfg.which_app_err_alert, cs_item, .edn_rst_as_ack(0));
    end

    `uvm_info(`gfn, $sformatf("Waiting for alert ack to complete"), UVM_MEDIUM)
    cfg.m_alert_agent_cfgs["recov_alert"].vif.wait_ack_complete();

    `uvm_info(`gfn, $sformatf("Checking RECOV_ALERT_STS register"), UVM_MEDIUM)
    exp_recov_alert_sts = 32'b0;
    exp_recov_alert_sts[ral.recov_alert_sts.acmd_flag0_field_alert.get_lsb_pos()] = 1;
    csr_rd_check(.ptr(ral.recov_alert_sts), .compare_value(exp_recov_alert_sts));
    // Since we already did a backdoor check, sampling with this value is sufficient.
    cov_vif.cg_recov_alert_sample(.recov_alert(exp_recov_alert_sts));

    // Clear recov_alert_sts register.
    csr_wr(.ptr(ral.recov_alert_sts), .value(32'b0));

    cfg.clk_rst_vif.wait_clks(100);

    // Check recov_alert_sts register has cleared.
    csr_rd_check(.ptr(ral.recov_alert_sts), .compare_value(0));

    // Write CSRNG Cmd_Req - Uninstantiate Command.
    cs_item.acmd  = csrng_pkg::UNI;
    cs_item.clen  = 'h0;
    cs_item.flags = MuBi4True;
    cs_item.glen  = 'h0;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(cfg.which_app_err_alert, cs_item);

  endtask

  // Write an invalid mubi value to fld, without changing the other fields of its register. Check
  // that recov_alert is sent and that only sts_fld is set in RECOV_ALERT_STS.
  virtual task write_invalid_mubi(uvm_reg_field fld, uvm_reg_field sts_fld);

    uvm_reg csr = fld.get_parent();
    mubi4_t invalid_val = get_rand_mubi4_val(.t_weight(0), .f_weight(0), .other_weight(1));
    // Use the desired value: the mirrored value isn't updated when the scoreboard is disabled.
    uvm_reg_data_t wdata = get_csr_val_with_updated_field(fld, csr.get(), invalid_val);

    `uvm_info(`gfn, $sformatf("Writing 0x%0h to %s", invalid_val, fld.get_full_name()), UVM_MEDIUM)

    // Start waiting before the write: the alert can complete before the write is responded to.
    fork
      // TODO(#32583): Check the alert for FIPS_FORCE_ENABLE as well.
      if (fld != ral.ctrl.fips_force_enable) begin
        wait_alert_trigger("recov_alert", .max_wait_cycle(100), .wait_complete(1));
      end
      csr_wr(.ptr(csr), .value(wdata));
    join

    exp_recov_alert_sts = 32'b0;
    exp_recov_alert_sts[sts_fld.get_lsb_pos()] = 1;
    csr_rd_check(.ptr(ral.recov_alert_sts), .compare_value(exp_recov_alert_sts));
    cov_vif.cg_recov_alert_sample(.recov_alert(exp_recov_alert_sts));

  endtask

  // Here we write an invalid mubi value to WRITE_INT_STATE and check that a write to INT_STATE_VAL
  // is dropped, even if the instance is halted.
  virtual task test_write_int_state_field_alert();

    write_invalid_mubi(ral.ctrl.write_int_state, ral.recov_alert_sts.write_int_state_field_alert);
    csr_wr(.ptr(ral.int_state_num), .value(cfg.which_app_err_alert));
    csr_wr(.ptr(ral.int_state_halt), .value(MuBi4True));
    csr_spinwait(.ptr(ral.int_state_sts.halted), .exp_data(1'b1));
    // The first word of the internal state is the reseed counter.
    csr_wr(.ptr(ral.int_state_val), .value('1));
    csr_rd_check(.ptr(ral.reseed_counter[cfg.which_app_err_alert]), .compare_value(0));
    csr_wr(.ptr(ral.int_state_halt), .value(MuBi4False));
    // Clear the interrupt raised by halting the instance.
    csr_wr(.ptr(ral.intr_state), .value('1));
    ral.ctrl.write_int_state.set(MuBi4False);
    reset_csrng_alert();

  endtask

  // Here we write an invalid mubi value to FIPS_FORCE_ENABLE and check that genbits are not marked
  // as FIPS compliant if flag0 is true.
  virtual task test_fips_force_enable_field_alert();

    write_invalid_mubi(ral.ctrl.fips_force_enable,
                       ral.recov_alert_sts.fips_force_enable_field_alert);
    csr_wr(.ptr(ral.fips_force), .value('1));
    cs_item.acmd  = csrng_pkg::INS;
    cs_item.clen  = 'h0;
    cs_item.flags = MuBi4True;
    cs_item.glen  = 'h0;
    send_cmd_req(cfg.m_sw_app_idx, cs_item);
    cs_item.acmd  = csrng_pkg::GEN;
    cs_item.glen  = 'h1;
    send_cmd_req(cfg.m_sw_app_idx, cs_item);
    csr_rd_check(.ptr(ral.genbits_vld.genbits_fips), .compare_value(1'b0));
    // Restore the values from csrng_init.
    csr_wr(.ptr(ral.fips_force), .value(cfg.fips_force));
    ral.ctrl.fips_force_enable.set(cfg.fips_force_enable);
    reset_csrng_alert();

  endtask

  // Here we write an invalid mubi value to INT_STATE_HALT and check that the instance doesn't halt.
  virtual task test_int_state_halt_field_alert();

    write_invalid_mubi(ral.int_state_halt.int_state_halt,
                       ral.recov_alert_sts.int_state_halt_field_alert);
    csr_rd_check(.ptr(ral.int_state_sts.halted), .compare_value(1'b0));
    csr_wr(.ptr(ral.int_state_halt), .value(MuBi4False));
    reset_csrng_alert();

  endtask

  // Here we write an invalid mubi value to GEN_ABORT of each instance. If the value were treated as
  // true, GEN_ABORT_INVALID_ALERT would be set as well because no Generate command is in progress.
  virtual task test_gen_abort_field_alert();

    // The field clears itself.
    foreach (ral.gen_abort[i]) begin
      write_invalid_mubi(ral.gen_abort[i].gen_abort, ral.recov_alert_sts.gen_abort_field_alert);
      reset_csrng_alert();
    end

  endtask

  // Here we force CSRNG to generate two identical outputs to trigger a cs_bus_cmp_alert.
  // Write CSRNG Cmd_Req - Instantiate Command.
  virtual task test_bus_cmp_alert();

    `uvm_info(`gfn, $sformatf("Testing cs_bus_cmp_alert"), UVM_MEDIUM)

    cs_item.acmd  = csrng_pkg::INS;
    cs_item.clen  = 'h0;
    cs_item.flags = MuBi4True;
    cs_item.glen  = 'h0;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(cfg.m_sw_app_idx, cs_item);

    // Write CSRNG Cmd_Req Register - Generate Command.
    cs_item.acmd  = csrng_pkg::GEN;
    cs_item.clen  = 'h0;
    cs_item.flags = MuBi4True;
    cs_item.glen  = 'h1;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(cfg.m_sw_app_idx, cs_item);

    // Write CSRNG Cmd_Req - Uninstantiate Command.
    cs_item.acmd  = csrng_pkg::UNI;
    cs_item.clen  = 'h0;
    cs_item.flags = MuBi4True;
    cs_item.glen  = 'h0;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(cfg.m_sw_app_idx, cs_item);

    // Write CSRNG Cmd_Req - Instantiate Command.
    cs_item.acmd  = csrng_pkg::INS;
    cs_item.clen  = 'h0;
    cs_item.flags = MuBi4True;
    cs_item.glen  = 'h0;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(cfg.m_sw_app_idx, cs_item);

    // Write CSRNG Cmd_Req Register - Generate Command.
    cs_item.acmd  = csrng_pkg::GEN;
    cs_item.clen  = 'h0;
    cs_item.flags = MuBi4True;
    cs_item.glen  = 'h1;
    `uvm_info(`gfn, $sformatf("%s", cs_item.convert2string()), UVM_DEBUG)
    send_cmd_req(cfg.m_sw_app_idx, cs_item);

    `uvm_info(`gfn, $sformatf("Waiting for alert ack to complete"), UVM_MEDIUM)
    cfg.m_alert_agent_cfgs["recov_alert"].vif.wait_ack_complete();

    `uvm_info(`gfn, $sformatf("Checking RECOV_ALERT_STS register"), UVM_MEDIUM)
    exp_recov_alert_sts = 32'b0;
    exp_recov_alert_sts[ral.recov_alert_sts.cs_bus_cmp_alert.get_lsb_pos()] = 1;
    csr_rd_check(.ptr(ral.recov_alert_sts), .compare_value(exp_recov_alert_sts));
    // Since we already did a backdoor check, sampling with this value is sufficient.
    cov_vif.cg_recov_alert_sample(.recov_alert(exp_recov_alert_sts));

    // Clear recov_alert_sts register.
    csr_wr(.ptr(ral.recov_alert_sts), .value(32'b0));

    cfg.clk_rst_vif.wait_clks(100);

    // Check recov_alert_sts register has cleared.
    csr_rd_check(.ptr(ral.recov_alert_sts), .compare_value(0));

  endtask

  // Here we send an illegal command to CSRNG to check that CMD_STAGE_INVALID_ACMD_ALERT
  // is triggered. Sending an illegal command results in an error status response from CSRNG.
  virtual task test_invalid_acmd_alert();

    `uvm_info(`gfn, $sformatf("Testing CMD_STAGE_INVALID_ACMD_ALERT for app %d",
        cfg.which_app_err_alert), UVM_MEDIUM)

    cs_item.acmd  = illegal_command;
    cs_item.clen  = 'h0;
    cs_item.flags = get_rand_mubi4_val(.t_weight(4), .f_weight(4), .other_weight(0));
    cs_item.glen  = glen;
    send_cmd_req(cfg.which_app_err_alert, cs_item, .exp_sts(CMD_STS_INVALID_ACMD));

    `uvm_info(`gfn, $sformatf("Waiting for alert ack to complete"), UVM_MEDIUM)
    cfg.m_alert_agent_cfgs["recov_alert"].vif.wait_ack_complete();

    `uvm_info(`gfn, $sformatf("Checking RECOV_ALERT_STS register"), UVM_MEDIUM)
    exp_recov_alert_sts = 32'b0;
    exp_recov_alert_sts[ral.recov_alert_sts.cmd_stage_invalid_acmd_alert.get_lsb_pos()] = 1;

    csr_spinwait(.ptr(ral.recov_alert_sts), .exp_data(exp_recov_alert_sts));
    // Since we already did a backdoor check, sampling with this value is sufficient.
    cov_vif.cg_recov_alert_sample(.recov_alert(exp_recov_alert_sts));

    reset_csrng_alert();

  endtask

  // Here we send a Generate command with glen = 0 to CSRNG to check that it is rejected with an
  // error status response and that CMD_STAGE_INVALID_GEN_CMD_ALERT is triggered.
  virtual task test_invalid_gen_cmd_alert();

    bit hw_app = cfg.which_app_err_alert != cfg.m_sw_app_idx;
    bit zero_delays;

    `uvm_info(`gfn, $sformatf("Testing Generate with glen = 0 for app %d",
        cfg.which_app_err_alert), UVM_MEDIUM)

    // Instantiate first such that the Generate command is not rejected as out of sequence.
    cs_item.acmd  = csrng_pkg::INS;
    cs_item.clen  = 'h0;
    cs_item.flags = MuBi4True;
    cs_item.glen  = 'h0;
    send_cmd_req(cfg.which_app_err_alert, cs_item);

    // The additional data of the rejected command is only absorbed if it arrives back-to-back
    // with the header, later words would be interpreted as new commands. The SW app can't send
    // back-to-back, so only HW apps send additional data, with zero delays.
    cs_item.acmd  = csrng_pkg::GEN;
    cs_item.clen  = hw_app ? clen : 'h0;
    cs_item.flags = get_rand_mubi4_val(.t_weight(4), .f_weight(4), .other_weight(0));
    cs_item.glen  = 'h0;
    cs_item.cmd_data_q.delete();
    repeat (cs_item.clen) cs_item.cmd_data_q.push_back($urandom());
    if (hw_app) begin
      // Save the zero delays setting, it's restored once the command has been sent.
      zero_delays = cfg.m_edn_agent_cfg[cfg.which_app_err_alert].m_cmd_push_agent_cfg.zero_delays;
      cfg.m_edn_agent_cfg[cfg.which_app_err_alert].m_cmd_push_agent_cfg.zero_delays = 1'b1;
    end
    send_cmd_req(cfg.which_app_err_alert, cs_item, .exp_sts(CMD_STS_INVALID_GEN_CMD),
                 .await_genbits(1'b0));
    if (hw_app) begin
      // The command is acked before all of its additional data has been sent.
      m_edn_push_seq[cfg.which_app_err_alert].wait_for_sequence_state(UVM_FINISHED);
      // Restore the zero delays setting.
      cfg.m_edn_agent_cfg[cfg.which_app_err_alert].m_cmd_push_agent_cfg.zero_delays = zero_delays;
    end

    `uvm_info(`gfn, $sformatf("Waiting for alert ack to complete"), UVM_MEDIUM)
    cfg.m_alert_agent_cfgs["recov_alert"].vif.wait_ack_complete();

    `uvm_info(`gfn, $sformatf("Checking RECOV_ALERT_STS register"), UVM_MEDIUM)
    exp_recov_alert_sts = 32'b0;
    exp_recov_alert_sts[ral.recov_alert_sts.cmd_stage_invalid_gen_cmd_alert.get_lsb_pos()] = 1;
    csr_spinwait(.ptr(ral.recov_alert_sts), .exp_data(exp_recov_alert_sts));
    // Since we already did a backdoor check, sampling with this value is sufficient.
    cov_vif.cg_recov_alert_sample(.recov_alert(exp_recov_alert_sts));

    reset_csrng_alert();

  endtask

  // Here we send an out of sequence command to CSRNG to check that
  // cs_main_sm_invalid_cmd_seq is triggered.
  // Sending an out of sequence command results in an error status response from CSRNG.
  virtual task test_invalid_cmd_seq_alert();

    `uvm_info(`gfn, $sformatf("Testing cs_main_sm_invalid_cmd_seq for app %d",
        cfg.which_app_err_alert), UVM_MEDIUM)

    // If which_cmd_alert is an INS we need to instantiate before being able to send the
    // out of sequence command.
    if (cfg.which_cmd_alert == INS) begin
      cs_item.acmd  = csrng_pkg::INS;
      cs_item.clen  = 'h0;
      cs_item.flags = get_rand_mubi4_val(.t_weight(4), .f_weight(4), .other_weight(0));
      cs_item.glen  = 'h0;
      send_cmd_req(cfg.which_app_err_alert, cs_item);
    end

    // Send the out of sequence command.
    cs_item.acmd  = cfg.which_cmd_alert;
    cs_item.clen  = 'h0;
    cs_item.flags = get_rand_mubi4_val(.t_weight(4), .f_weight(4), .other_weight(0));
    cs_item.glen  = 'h0;
    send_cmd_req(cfg.which_app_err_alert, cs_item, .exp_sts(CMD_STS_INVALID_CMD_SEQ));

    `uvm_info(`gfn, $sformatf("Waiting for alert ack to complete"), UVM_MEDIUM)
    cfg.m_alert_agent_cfgs["recov_alert"].vif.wait_ack_complete();

    `uvm_info(`gfn, $sformatf("Checking RECOV_ALERT_STS register"), UVM_MEDIUM)
    exp_recov_alert_sts = 32'b0;
    exp_recov_alert_sts[ral.recov_alert_sts.cmd_stage_invalid_cmd_seq_alert.get_lsb_pos()] = 1;
    csr_spinwait(.ptr(ral.recov_alert_sts), .exp_data(exp_recov_alert_sts));
    // Since we already did a backdoor check, sampling with this value is sufficient.
    cov_vif.cg_recov_alert_sample(.recov_alert(exp_recov_alert_sts));

    reset_csrng_alert();

  endtask

  // Here we trigger the reseed count alert.
  virtual task trigger_reseed_cnt_alert_alert(acmd_e initial_acmd);

    // Send the initial command before triggering the reseed count alert.
    cs_item.acmd  = initial_acmd;
    cs_item.clen  = 'h0;
    cs_item.flags = get_rand_mubi4_val(.t_weight(4), .f_weight(4), .other_weight(0));
    cs_item.glen  = 'h0;
    send_cmd_req(cfg.which_app_err_alert, cs_item);

    // Send the first max_reseed_count generate commands, which should succeed.
    cs_item.acmd  = csrng_pkg::GEN;
    cs_item.clen  = 'h0;
    cs_item.flags = get_rand_mubi4_val(.t_weight(4), .f_weight(4), .other_weight(0));
    cs_item.glen  = 'h1;
    for (int i = 0; i < cfg.max_reseed_count; i++) begin
      send_cmd_req(cfg.which_app_err_alert, cs_item);
    end

    // Send the last generate command, which should fail.
    send_cmd_req(cfg.which_app_err_alert, cs_item, .exp_sts(CMD_STS_RESEED_CNT_EXCEEDED),
                 .await_genbits(1'b0));

    `uvm_info(`gfn, $sformatf("Waiting for alert ack to complete"), UVM_MEDIUM)
    cfg.m_alert_agent_cfgs["recov_alert"].vif.wait_ack_complete();

  endtask

  // Here we set the reseed interval to a random value to see if
  // the corresponding alert is triggered by sending to many generate commands.
  virtual task test_reseed_cnt_alert_alert();

    `uvm_info(`gfn, $sformatf("Testing cmd_stage_reseed_cnt_alert for app %d",
        cfg.which_app_err_alert), UVM_MEDIUM)

    // Toggle the enable and set the reseed interval to 1 make it easier to trigger
    // cmd_stage_reseed_cnt_alert.
    ral.ctrl.enable.set(prim_mubi_pkg::MuBi4False);
    csr_update(.csr(ral.ctrl));
    ral.reseed_interval.set(cfg.max_reseed_count);
    csr_update(.csr(ral.reseed_interval));
    cfg.clk_rst_vif.wait_clks(100);
    ral.ctrl.enable.set(prim_mubi_pkg::MuBi4True);
    csr_update(.csr(ral.ctrl));

    // Send a instantiate command and trigger cmd_stage_reseed_cnt_alert.
    trigger_reseed_cnt_alert_alert(csrng_pkg::INS);

    // Clear recov_alert_sts register.
    csr_wr(.ptr(ral.recov_alert_sts), .value(32'b0));

    // Send a reseed command and check if the counter is reset correctly by trying to trigger
    // cmd_stage_reseed_cnt_alert again.
    trigger_reseed_cnt_alert_alert(csrng_pkg::RES);

    `uvm_info(`gfn, $sformatf("Checking RECOV_ALERT_STS register"), UVM_MEDIUM)
    exp_recov_alert_sts = 32'b0;
    exp_recov_alert_sts[ral.recov_alert_sts.cmd_stage_reseed_cnt_alert.get_lsb_pos()] = 1;
    csr_spinwait(.ptr(ral.recov_alert_sts), .exp_data(exp_recov_alert_sts));
    // Since we already did a backdoor check, sampling with this value is sufficient.
    cov_vif.cg_recov_alert_sample(.recov_alert(exp_recov_alert_sts));

    reset_csrng_alert();

  endtask

  // Here we write a reserved instance index to INT_STATE_NUM to check that the write is ignored
  // and INT_STATE_NUM_INVALID_ALERT is triggered. We also check that INT_STATE_NUM is locked while
  // INT_STATE_HALT is set.
  virtual task test_int_state_num_alert();

    bit [3:0] int_state_num;
    bit [3:0] wr_num;

    `uvm_info(`gfn, $sformatf("Testing INT_STATE_NUM_INVALID_ALERT"), UVM_MEDIUM)

    csr_rd(.ptr(ral.int_state_num), .value(int_state_num));
    `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(wr_num, wr_num >= cfg.m_num_apps;)
    csr_wr(.ptr(ral.int_state_num), .value(wr_num));

    `uvm_info(`gfn, $sformatf("Waiting for alert ack to complete"), UVM_MEDIUM)
    cfg.m_alert_agent_cfgs["recov_alert"].vif.wait_ack_complete();

    `uvm_info(`gfn, $sformatf("Checking RECOV_ALERT_STS register"), UVM_MEDIUM)
    exp_recov_alert_sts = 32'b0;
    exp_recov_alert_sts[ral.recov_alert_sts.int_state_num_invalid_alert.get_lsb_pos()] = 1;
    csr_spinwait(.ptr(ral.recov_alert_sts), .exp_data(exp_recov_alert_sts));
    // Since we already did a backdoor check, sampling with this value is sufficient.
    cov_vif.cg_recov_alert_sample(.recov_alert(exp_recov_alert_sts));
    csr_rd_check(.ptr(ral.int_state_num), .compare_value(int_state_num));

    `uvm_info(`gfn, $sformatf("Testing INT_STATE_NUM_REGWEN"), UVM_MEDIUM)
    csr_wr(.ptr(ral.int_state_halt), .value(MuBi4True));
    csr_rd_check(.ptr(ral.int_state_num_regwen), .compare_value(1'b0));
    `DV_CHECK_STD_RANDOMIZE_WITH_FATAL(wr_num,
                                       wr_num < cfg.m_num_apps; wr_num != int_state_num;)
    csr_wr(.ptr(ral.int_state_num), .value(wr_num));
    csr_rd_check(.ptr(ral.int_state_num), .compare_value(int_state_num));
    csr_wr(.ptr(ral.int_state_halt), .value(MuBi4False));
    csr_rd_check(.ptr(ral.int_state_num_regwen), .compare_value(1'b1));
    // Clear the interrupt raised by halting the instance.
    csr_wr(.ptr(ral.intr_state), .value('1));

    reset_csrng_alert();

  endtask

  task body();

    // Values for the CMD_STAGE_INVALID_ACMD_ALERT test.
    `DV_CHECK_MEMBER_RANDOMIZE_WITH_FATAL(illegal_command, illegal_command inside {INV};)
    // For clen we just care about 0, 1 and the max value (coverage).
    `DV_CHECK_MEMBER_RANDOMIZE_WITH_FATAL(clen, clen inside {0, 1, 11};)

    // For glen we just care about 0, 1, 5, 9 and 13 at the moment.
    `DV_CHECK_MEMBER_RANDOMIZE_WITH_FATAL(glen, glen inside {0, 1, 5, 9, 13};)

    super.body();

    // Create EDN host sequences.
    m_edn_push_seq = new[cfg.m_num_hw_apps];
    for (int i = 0; i < cfg.m_num_hw_apps; i++) begin
      m_edn_push_seq[i] = push_pull_host_seq#(csrng_pkg::CmdBusWidth)::type_id::create
                                              ($sformatf("m_edn_push_seq[%0d]", i));
    end

    test_field_alerts();
    test_write_int_state_field_alert();
    test_fips_force_enable_field_alert();
    test_int_state_halt_field_alert();
    test_gen_abort_field_alert();
    test_bus_cmp_alert();
    test_invalid_acmd_alert();
    test_invalid_gen_cmd_alert();
    test_invalid_cmd_seq_alert();
    test_reseed_cnt_alert_alert();
    test_int_state_num_alert();

    // Turn assertions back on.
    cfg.csrng_assert_vif.assert_on_alert();

  endtask : body

endclass : csrng_alert_vseq
