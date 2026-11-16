// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Check EXECUTE and memory wipe commands at internal IDLE while STATUS still reads busy, at the
// ends of secure wipes after reset and execution and of DMEM/IMEM wipes. Commands must start there
// and be ignored one cycle earlier. At ordinary IDLE, non-On/non-Off RMA requests must read as Off
// and allow each command. Escalation at the boundary must lock OTBN.
// It must also reject a command written in the same cycle.

class otbn_cmd_at_idle_vseq extends otbn_base_vseq;
  `uvm_object_utils(otbn_cmd_at_idle_vseq)

  // Wipe whose final cycle accepts the command
  typedef enum {
    WipeAfterReset,
    WipeAfterExecute,
    WipeDmem,
    WipeImem
  } wipe_e;

  typedef struct {
    wipe_e          wipe;
    otbn_pkg::cmd_e cmd;
  } check_t;

  // Escalate in the cycle each command reaches OTBN
  protected bit escalate;

  // Standard SV/UVM methods
  extern function new(string name = "");
  extern task body();

  // Class specific methods

  // Backdoor-load memories and pass loop warps to the model using the operation's keys, because
  // reset and wipe change scrambling keys and nonces
  extern protected function void load_program(string elf_path);

  // Start the reset, execution or memory wipe that produces wipe
  //    elf_path: program that the EXECUTE runs
  extern protected task start_wipe_operation(wipe_e wipe, string elf_path);

  // Wait for the negedge before internal IDLE at wipe end
  //    locked: set if OTBN locks at wipe end
  extern protected task wait_for_wipe_end(output bit locked);

  // Wait for the negedge two cycles before internal IDLE at wipe end, predicted from the start/stop
  // FSM for internal wipes or the OTP key acknowledgement synchroniser for memory wipes
  extern protected task wait_for_early_write_clock(wipe_e wipe);

  // Start check.wipe, apply check.cmd in its final cycle and wait for completion
  //    elf_path: program that each EXECUTE runs
  extern protected task check_cmd_at_idle(check_t check, string elf_path);

  // Start wipe, escalate in its final cycle and wait for LOCKED
  extern protected task check_escalation_at_idle(wipe_e wipe, string elf_path);

  // Apply check.cmd one cycle before check.wipe's final cycle, check that OTBN and the model ignore
  // it and wait for wipe end
  //    elf_path: program for the EXECUTE that produces the wipe
  extern protected task check_cmd_before_idle(check_t check, string elf_path);

  // Write cmd to arrive next cycle, check that it is the boundary and load elf_path that cycle for
  // EXECUTE
  extern protected task write_cmd_at_idle(otbn_pkg::cmd_e cmd, string elf_path);

  // Check that OTBN and the model start cmd at idle with a random non-On/non-Off RMA request. Drive
  // Off once the command takes effect.
  //    elf_path: program for EXECUTE
  extern protected task check_cmd_with_invalid_rma(otbn_pkg::cmd_e cmd, string elf_path);

  // Check internal IDLE while STATUS still reads busy
  extern protected function void check_boundary_clock();

  // Check IDLE next cycle while still busy now: status_d is IDLE and status_q is busy
  extern protected function void check_early_clock();

  // Escalate OTBN and the model this cycle and check for LOCKED next negedge
  extern protected task escalate_now();

  // Check that the model accepted no command on its last step
  extern protected function void check_no_model_start();

  // Check that the model accepted a command on its last step
  extern protected function void check_model_start();

  // Read a model state bit relative to tb.u_model
  extern protected function bit read_model_bit(string name);

  // Read an 8-bit DUT status relative to tb.dut
  extern protected function bit [7:0] read_dut_status(string name);

  // Wait for completion or lock and expected alerts, then reset if locked
  //    op_started: a command started an operation, so first wait for model status to show it
  extern protected task finish_operation(bit op_started = 1'b1);
endclass: otbn_cmd_at_idle_vseq


function otbn_cmd_at_idle_vseq::new(string name = "");
  super.new(name);
endfunction: new

task otbn_cmd_at_idle_vseq::body();
  string          elf_path    = pick_elf_path();
  wipe_e          all_wipes[] = '{WipeAfterReset, WipeAfterExecute, WipeDmem, WipeImem};
  otbn_pkg::cmd_e all_cmds[]  = '{otbn_pkg::CmdExecute,
                                  otbn_pkg::CmdSecWipeDmem,
                                  otbn_pkg::CmdSecWipeImem};
  check_t         checks[$];

  foreach (all_wipes[w]) begin
    foreach (all_cmds[c]) begin
      checks.push_back('{wipe: all_wipes[w], cmd: all_cmds[c]});
    end
  end

  // Without TL delays or other traffic, CMD takes effect one cycle after issue
  save_tl_config();
  speed_up_tl_config();

  fork begin: isolation_fork
    fork
      begin: loop_warps
        _run_loop_warps();
      end: loop_warps
      begin: rnd_edn_rsp
        _run_rnd_edn_rsp();
      end: rnd_edn_rsp
      begin: run_checks
        checks.shuffle();
        foreach (checks[i]) begin
          check_cmd_at_idle(checks[i], elf_path);
        end
        all_wipes.shuffle();
        foreach (all_wipes[w]) begin
          check_escalation_at_idle(all_wipes[w], elf_path);
        end
        checks.shuffle();
        foreach (checks[i]) begin
          check_cmd_before_idle(checks[i], elf_path);
        end
        all_cmds.shuffle();
        foreach (all_cmds[c]) begin
          check_cmd_with_invalid_rma(all_cmds[c], elf_path);
        end
        `uvm_info(`gfn, "Repeating each write with an escalation in the same clock", UVM_LOW)
        escalate = 1'b1;
        checks.shuffle();
        foreach (checks[i]) begin
          check_cmd_at_idle(checks[i], elf_path);
        end
      end: run_checks
    join_any
    disable fork;
  end: isolation_fork join

  restore_tl_config();
endtask: body

function void otbn_cmd_at_idle_vseq::load_program(string elf_path);
  load_elf_backdoor(elf_path);
  cfg.model_agent_cfg.vif.take_loop_warps(cfg.mem_util);
  cfg.loop_vif.control_loop_counters_out_set_assertion(
      !cfg.model_agent_cfg.vif.has_loop_warps(cfg.mem_util));
endfunction: load_program

task otbn_cmd_at_idle_vseq::start_wipe_operation(wipe_e wipe, string elf_path);
  if (wipe == WipeAfterReset) begin
    do_apply_reset = 1'b1;
    dut_init("HARD");
  end else begin
    `DV_WAIT(cfg.model_agent_cfg.vif.status == otbn_pkg::StatusIdle)
    unique case (wipe)
      WipeAfterExecute: begin
        load_program(elf_path);
        csr_utils_pkg::csr_wr(ral.cmd, otbn_pkg::CmdExecute);
      end
      WipeDmem: begin
        csr_utils_pkg::csr_wr(ral.cmd, otbn_pkg::CmdSecWipeDmem);
      end
      WipeImem: begin
        csr_utils_pkg::csr_wr(ral.cmd, otbn_pkg::CmdSecWipeImem);
      end
      default: begin
        `uvm_fatal(`gfn, $sformatf("Unexpected wipe %0s", wipe.name()))
      end
    endcase
  end
endtask: start_wipe_operation

task otbn_cmd_at_idle_vseq::wait_for_wipe_end(output bit locked);
  bit [7:0] status_q, status_d;

  forever begin
    @(cfg.clk_rst_vif.cbn);
    status_q = read_dut_status("status_q");
    status_d = read_dut_status("status_d");
    if (status_q != otbn_pkg::StatusIdle &&
        status_d inside {otbn_pkg::StatusIdle, otbn_pkg::StatusLocked}) begin
      break;
    end
  end

  locked = (status_d == otbn_pkg::StatusLocked);
  if (locked) begin
    `uvm_info(`gfn, "OTBN locked at the end of the wipe, so its last clock is skipped", UVM_LOW)
  end
endtask: wait_for_wipe_end

task otbn_cmd_at_idle_vseq::wait_for_early_write_clock(wipe_e wipe);
  string         ss_state_path   = "tb.dut.u_otbn_core.u_otbn_start_stop_control.state_q";
  string         ss_refresh_path =
      "tb.dut.u_otbn_core.u_otbn_start_stop_control.wipe_after_urnd_refresh_q";
  string         sc_state_path   = "tb.dut.u_otbn_scramble_ctrl.state_q";
  string         sync_path       =
      "tb.dut.u_otbn_scramble_ctrl.u_otp_key_req_sync.u_prim_sync_reqack.gen_nrz_hs_protocol";
  string         stage_1_path    = {sync_path, ".ack_sync.intq"};
  string         stage_2_path    = {sync_path, ".ack_sync.q_o"};
  uvm_hdl_data_t value;

  forever begin
    @(cfg.clk_rst_vif.cbn);
    if (wipe inside {WipeAfterReset, WipeAfterExecute}) begin
      // The second all-zero round is the penultimate busy clock of the internal wipe
      `DV_CHECK_FATAL(uvm_hdl_read(ss_state_path, value), {"Failed to read ", ss_state_path})
      if (value[7:0] != otbn_pkg::OtbnStartStopSecureWipeAllZero) begin
        continue;
      end
      `DV_CHECK_FATAL(uvm_hdl_read(ss_refresh_path, value), {"Failed to read ", ss_refresh_path})
      if (value[3:0] == prim_mubi_pkg::MuBi4True) begin
        break;
      end
    end else begin
      // The acknowledgement is between synchroniser stages, so scramble control sees it and ends
      // the key request next cycle
      bit [4:0] req_state = (wipe == WipeDmem) ? otbn_pkg::ScrambleCtrlDmemReq :
                                                 otbn_pkg::ScrambleCtrlImemReq;
      bit       stage_1;

      `DV_CHECK_FATAL(uvm_hdl_read(sc_state_path, value), {"Failed to read ", sc_state_path})
      if (value[4:0] != req_state) begin
        continue;
      end
      `DV_CHECK_FATAL(uvm_hdl_read(stage_1_path, value), {"Failed to read ", stage_1_path})
      stage_1 = value[0];
      `DV_CHECK_FATAL(uvm_hdl_read(stage_2_path, value), {"Failed to read ", stage_2_path})
      if (stage_1 != value[0]) begin
        break;
      end
    end
  end
endtask: wait_for_early_write_clock

task otbn_cmd_at_idle_vseq::check_cmd_at_idle(check_t check, string elf_path);
  bit locked;

  `uvm_info(`gfn, $sformatf("Writing %0s in the last clock of %0s", check.cmd.name(),
                            check.wipe.name()), UVM_LOW)
  start_wipe_operation(check.wipe, elf_path);
  wait_for_wipe_end(locked);
  if (!locked) begin
    write_cmd_at_idle(check.cmd, elf_path);
  end
  finish_operation();
endtask: check_cmd_at_idle

task otbn_cmd_at_idle_vseq::check_escalation_at_idle(wipe_e wipe, string elf_path);
  bit locked;

  `uvm_info(`gfn, $sformatf("Raising an escalation in the last clock of %0s", wipe.name()),
            UVM_LOW)
  start_wipe_operation(wipe, elf_path);
  wait_for_wipe_end(locked);
  if (!locked) begin
    @(cfg.clk_rst_vif.cbn);
    check_boundary_clock();
    escalate_now();
  end
  finish_operation();
endtask: check_escalation_at_idle

task otbn_cmd_at_idle_vseq::check_cmd_before_idle(check_t check, string elf_path);
  `uvm_info(`gfn, $sformatf("Writing %0s one clock before the last clock of %0s",
                            check.cmd.name(), check.wipe.name()), UVM_LOW)
  start_wipe_operation(check.wipe, elf_path);
  wait_for_early_write_clock(check.wipe);
  fork
    begin: write_cmd
      csr_utils_pkg::csr_wr(ral.cmd, check.cmd);
    end: write_cmd
    begin: check_write_clock
      @(cfg.clk_rst_vif.cbn);
      `DV_CHECK_FATAL(cfg.model_agent_cfg.vif.cmd_qe,
                      "CMD write did not reach OTBN in the clock after it was issued")
      if (read_dut_status("status_d") == otbn_pkg::StatusLocked) begin
        `uvm_info(`gfn, "OTBN locks at the end of the wipe, so it ignores the command", UVM_LOW)
      end else begin
        check_early_clock();
      end
      // The model has stepped on the command, but the wipe is still running, so check only the
      // start bit
      @(cfg.clk_rst_vif.cbn);
      check_no_model_start();
    end: check_write_clock
  join

  // The ignored command must leave no operation running after wipe end, checked by MatchingStatus_A
  finish_operation(.op_started(1'b0));
endtask: check_cmd_before_idle

task otbn_cmd_at_idle_vseq::write_cmd_at_idle(otbn_pkg::cmd_e cmd, string elf_path);
  fork
    begin: write_cmd
      csr_utils_pkg::csr_wr(ral.cmd, cmd);
    end: write_cmd
    begin: check_write_clock
      @(cfg.clk_rst_vif.cbn);
      // The memory key becomes valid now, before the model reads at the next posedge and OTBN
      // fetches later
      if (cmd == otbn_pkg::CmdExecute) begin
        load_program(elf_path);
      end
      `DV_CHECK_FATAL(cfg.model_agent_cfg.vif.cmd_qe,
                      "CMD write did not reach OTBN in the clock after it was issued")
      check_boundary_clock();
      if (escalate) begin
        escalate_now();
        check_no_model_start();
        if (read_model_bit("running")) begin
          `uvm_fatal(`gfn, "The model is still running after locking on the escalation")
        end
      end
    end: check_write_clock
  join
endtask: write_cmd_at_idle

task otbn_cmd_at_idle_vseq::check_cmd_with_invalid_rma(otbn_pkg::cmd_e cmd, string elf_path);
  // Non-escalation life cycle signals read every value except On as Off
  lc_ctrl_pkg::lc_tx_t rma_req   = cip_base_pkg::get_rand_lc_tx_val(.t_weight(0), .f_weight(0));
  string               sync_path = "tb.dut.lc_rma_req";
  uvm_hdl_data_t       value;

  `uvm_info(`gfn, $sformatf("Writing %0s at idle with RMA request 0x%0h", cmd.name(), rma_req),
            UVM_LOW)
  `DV_WAIT(cfg.model_agent_cfg.vif.status == otbn_pkg::StatusIdle)
  if (cmd == otbn_pkg::CmdExecute) begin
    load_program(elf_path);
  end

  // Allow the request through the two-flop synchroniser to OTBN and the model
  @(posedge cfg.clk_rst_vif.clk);
  cfg.escalate_vif.req <= rma_req;
  repeat (4) begin
    @(cfg.clk_rst_vif.cbn);
  end
  fork
    begin: write_cmd
      csr_utils_pkg::csr_wr(ral.cmd, cmd);
    end: write_cmd
    begin: check_write_clock
      @(cfg.clk_rst_vif.cbn);
      `DV_CHECK_FATAL(cfg.model_agent_cfg.vif.cmd_qe,
                      "CMD write did not reach OTBN in the clock after it was issued")
      `DV_CHECK_FATAL(uvm_hdl_read(sync_path, value), {"Failed to read ", sync_path})
      `DV_CHECK_FATAL(value[3:0] == rma_req,
                      "OTBN does not see the RMA request value when the command arrives")
      cfg.escalate_vif.req <= lc_ctrl_pkg::Off;
      @(cfg.clk_rst_vif.cbn);
      check_model_start();
    end: check_write_clock
  join
  finish_operation();
endtask: check_cmd_with_invalid_rma

function void otbn_cmd_at_idle_vseq::check_boundary_clock();
  bit [7:0] status_q   = read_dut_status("status_q");
  bit [7:0] reg_status = read_dut_status("u_reg.u_status.q");

  `DV_CHECK_FATAL(status_q == otbn_pkg::StatusIdle && reg_status != otbn_pkg::StatusIdle,
                  "Not in the clock where OTBN's internal status has just turned IDLE")
endfunction: check_boundary_clock

function void otbn_cmd_at_idle_vseq::check_early_clock();
  bit [7:0] status_q = read_dut_status("status_q");
  bit [7:0] status_d = read_dut_status("status_d");

  `DV_CHECK_FATAL(status_q != otbn_pkg::StatusIdle && status_d == otbn_pkg::StatusIdle,
                  $sformatf({"Not in the clock before OTBN's internal status turns IDLE: ",
                             "status_q 0x%0h, status_d 0x%0h"}, status_q, status_d))
endfunction: check_early_clock

task otbn_cmd_at_idle_vseq::escalate_now();
  // Force the synchroniser output for one cycle because memory wipe completion cannot be predicted
  // two cycles ahead. OTBN stays locked until reset.
  string         path     = "tb.dut.lc_escalate_en";
  err_bits_reg_t err_bits = '{lifecycle_escalation: 1'b1, default: 1'b0};
  bit [7:0]      status_q;

  `DV_CHECK_FATAL(uvm_hdl_force(path, {2{lc_ctrl_pkg::On}}), {"Failed to force ", path})
  cfg.model_agent_cfg.vif.send_err_escalation(err_bits);
  @(cfg.clk_rst_vif.cbn);
  `DV_CHECK_FATAL(uvm_hdl_release(path), {"Failed to release ", path})
  status_q = read_dut_status("status_q");
  `DV_CHECK_FATAL(status_q == otbn_pkg::StatusLocked,
                  "OTBN did not lock in the clock of the escalation")
endtask: escalate_now

function void otbn_cmd_at_idle_vseq::check_no_model_start();
  if (read_model_bit("op_start")) begin
    `uvm_fatal(`gfn, "The model started the ignored command")
  end
endfunction: check_no_model_start

function void otbn_cmd_at_idle_vseq::check_model_start();
  if (!read_model_bit("op_start")) begin
    `uvm_fatal(`gfn, "The model did not start a command that OTBN must accept")
  end
endfunction: check_model_start

function bit otbn_cmd_at_idle_vseq::read_model_bit(string name);
  string         path = {"tb.u_model.", name};
  uvm_hdl_data_t value;
  `DV_CHECK_FATAL(uvm_hdl_read(path, value), {"Failed to read ", path})
  return value[0];
endfunction: read_model_bit

function bit [7:0] otbn_cmd_at_idle_vseq::read_dut_status(string name);
  string         path = {"tb.dut.", name};
  uvm_hdl_data_t value;
  `DV_CHECK_FATAL(uvm_hdl_read(path, value), {"Failed to read ", path})
  return value[7:0];
endfunction: read_dut_status

task otbn_cmd_at_idle_vseq::finish_operation(bit op_started = 1'b1);
  // Model status stays IDLE for one cycle before showing the new operation
  if (op_started) begin
    `DV_WAIT(cfg.model_agent_cfg.vif.status != otbn_pkg::StatusIdle)
  end
  `DV_WAIT(cfg.model_agent_cfg.vif.status inside {otbn_pkg::StatusIdle, otbn_pkg::StatusLocked})

  // Complete expected alerts before the next operation, as in run_otbn()
  while (cfg.scoreboard.fatal_alert_expected || cfg.scoreboard.recov_alert_expected) begin
    @(posedge cfg.clk_rst_vif.clk or negedge cfg.clk_rst_vif.rst_n);
    if (!cfg.clk_rst_vif.rst_n) begin
      break;
    end
  end
  cfg.m_alert_agent_cfgs["recov"].vif.wait_ack_complete();

  reset_if_locked();
endtask: finish_operation
