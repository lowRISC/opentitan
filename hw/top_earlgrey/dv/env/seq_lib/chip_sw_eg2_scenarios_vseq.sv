// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// The Earl Grey 2 scenario session: waits for SC_READY, sends random commands, checks each
// SC_DONE reply and ends with STOP. The firmware's verdict follows STOP.
class chip_sw_eg2_scenarios_vseq extends chip_sw_eg2_scenarios_base_vseq;
  `uvm_object_utils(chip_sw_eg2_scenarios_vseq)
  `uvm_object_new

  // The SC_DONE status of a passing command.
  localparam bit [31:0] StatusOk = 0;

  // The number of commands before STOP.
  rand int unsigned num_commands;
  constraint num_commands_c {num_commands inside {[1 : 4]};}

  // How long the firmware may take to boot, and to answer one command.
  time ready_budget = 30ms;
  time reply_budget = 5ms;

  `include "eg2_scenario_debug.svh"

  `include "eg2_scenario_sysrst.svh"
  `include "eg2_scenario_rram.svh"

  typedef eg2_scenario_command cmd_t;
  cmd_t::scenario_e selected = cmd_t::ColdBoot;
  bit mixed;

  virtual task pre_start();
    int unsigned id;
    int unsigned mix;
    if ($value$plusargs("eg2_mixed=%d", mix)) begin
      `DV_CHECK_FATAL(mix <= 1, "eg2_mixed must be 0 or 1")
      mixed = mix;
    end
    // A directed replay takes priority over a random draw.
    if ($value$plusargs("eg2_param_scenario=%d", id)) begin
      mixed = 0;
      if (!$cast(selected, id) || selected == cmd_t::Stop) begin
        `uvm_fatal(`gfn, $sformatf("Unsupported scenario %0d", id))
      end
    end
    if (mixed || selected inside {cmd_t::Jtag, cmd_t::DebugRun, cmd_t::DataControl,
                                 cmd_t::BusError,
                                 cmd_t::Concurrent}) begin
      `DV_CHECK_FATAL(cfg.jtag_dmi_ral != null, "JTAG requires +use_jtag_dmi=1")
      cfg.chip_vif.tap_straps_if.drive(JtagTapRvDm);
    end
    super.pre_start();
  endtask

  virtual task cpu_init();
    bit [7:0] timer[4];
    bit handover_image;
    super.cpu_init();
    if (selected inside {cmd_t::OtpWindow, cmd_t::OtpLock}) begin
      otp_write_lc_partition_state(cfg.mem_bkdr_util_h[Otp], lc_ctrl_state_pkg::LcStRma);
      // Initialize the vendor partition including its blank digest. Set
      // distinct nonzero data so a blocked or aliased read cannot pass.
      for (int off = otp_ctrl_reg_pkg::VendorTestOffset;
           off < otp_ctrl_reg_pkg::VendorTestOffset + otp_ctrl_reg_pkg::VendorTestSize;
           off += 4) cfg.mem_bkdr_util_h[Otp].write32(off, 0);
      for (int i = 0; i < otp_ctrl_reg_pkg::ScratchSize / 4; i++) begin
        cfg.mem_bkdr_util_h[Otp].write32(otp_ctrl_reg_pkg::ScratchOffset + 4*i, 'ha573_0000 + i);
      end
    end
    select_dv_console();
    handover_image = str_utils_pkg::str_has_substr(cfg.sw_images[SwTypeTestSlotA],
                                                   "_handover_cheriot");
    `DV_CHECK_EQ_FATAL(handover_image, (selected inside {cmd_t::Handover, cmd_t::HandoverIrq}),
                       "Handover commands require the handover image")
    if (handover_image) begin
      timer[0] = selected == cmd_t::HandoverIrq;
      sw_symbol_backdoor_overwrite("kEg2HandoverInterrupt", timer);
    end
  endtask

  virtual task body();
    bit cheriot = str_utils_pkg::str_has_substr(cfg.sw_images[SwTypeTestSlotA], "_cheriot");
    eg2_scenario_command stop = eg2_scenario_command::type_id::create("stop");
    if (selected == cmd_t::Capability) `DV_CHECK_FATAL(cheriot, "Capability requires CHERIoT")
    if (selected == cmd_t::MmioCapability) `DV_CHECK_FATAL(cheriot, "MmioCapability requires CHERIoT")
    if (selected == cmd_t::Revoke) `DV_CHECK_FATAL(cheriot, "Revoke requires CHERIoT")
    if (selected == cmd_t::RevokeTraffic) `DV_CHECK_FATAL(cheriot, "RevokeTraffic requires CHERIoT")
    super.body();
    fork
      read_dv_console();
    join_none
    wait_for_ready(ready_budget, cheriot);
    // Only the first command can observe the state left by the switch.
    if (selected inside {cmd_t::Handover, cmd_t::HandoverIrq}) num_commands = 1;
    if (selected == cmd_t::RramRepair) num_commands = 1;
    if (selected == cmd_t::OtpLock) num_commands = 1;  // Locked until reset.
    if (selected == cmd_t::DataControl) num_commands = 1;
    // A mixed boot needs at least one pair. Draw the next scenario only
    // after the previous reply, with the same TAP and OTP image throughout.
    if (mixed && num_commands < 2) num_commands = 2;
    for (int unsigned i = 1; i <= num_commands; i++) begin
      eg2_scenario_command command = eg2_scenario_command::type_id::create("command");
      if (mixed) begin
        `DV_CHECK_RANDOMIZE_WITH_FATAL(command,
          id inside {cmd_t::ColdBoot, cmd_t::Jtag, cmd_t::Sysrst};)
      end else begin
        `DV_CHECK_RANDOMIZE_WITH_FATAL(command, id == local::selected;)
      end
      send_command(i, command);
      check_reply(i, command, cheriot);
    end
    // STOP: scenario 0, every argument 0.
    send_command(num_commands + 1, stop);
    check_reply(num_commands + 1, stop, cheriot);
  endtask

  protected task send_command(int unsigned sequence_id, eg2_scenario_command command);
    bit [31:0] words[13];
    command.pack(sequence_id, words);
    `uvm_info(`gfn, $sformatf("Command %0d: scenario %0d, arguments %p", sequence_id, command.id,
                              command.arg), UVM_LOW)
    // The reply may come before the transfer task returns.
    expected_tag = command.id inside {cmd_t::Jtag, cmd_t::DebugRun, cmd_t::Sysrst, cmd_t::BusError,
                                      cmd_t::DataControl, cmd_t::Concurrent,
                                      cmd_t::I2c, cmd_t::Adc, cmd_t::Gpio,
                                      cmd_t::RramRepair} ? "SC_EVENT" : "SC_DONE";
    tpm_send(words);
  endtask

  // Takes the command's SC_DONE line and checks every field but the digest, which is printed.
  protected task check_reply(int unsigned sequence_id, eg2_scenario_command command, bit cheriot);
    uvm_report_server reports = uvm_report_server::get_server();
    eg2_scenario_result result;
    bit observed;
    bit [31:0] observation;
    string line;
    bit [31:0] fields[$];
    time deadline = $time + reply_budget;
    if (command.id inside {cmd_t::Jtag, cmd_t::DebugRun}) begin
      wait_for_event(sequence_id, command.id, 5, deadline, fields);
      `DV_CHECK_EQ_FATAL(fields[4], command.arg[0], "JTAG round count")
      debug_registers(command, fields[3]);
    end else if (command.id inside {cmd_t::BusError, cmd_t::Concurrent}) begin
      wait_for_event(sequence_id, command.id, 7, deadline, fields);
      `DV_CHECK_EQ_FATAL(fields[3], command.arg[0], "GPIO selection")
      `DV_CHECK_EQ_FATAL(fields[4], command.arg[3], "CPU data")
      fabric_access(command);
      acknowledge_event(fields, "SC_DONE");
    end else if (command.id == cmd_t::I2c) begin
      // The two directions of each pair use the same physical wires.
      bit [2:0] pair = command.arg[0] < 2 ? 3'b110 : command.arg[0] < 4 ? 3'b101 : 3'b011;
      for (int step = 0; step < 2; step++) begin
        wait_for_event(sequence_id, command.id, 6, deadline, fields);
        `DV_CHECK_EQ_FATAL(fields[3], command.arg[0], "I2C pair")
        `DV_CHECK_EQ_FATAL(fields[4], 1 - step, "I2C connection")
        cfg.chip_vif.enable_i2c_loopback(step == 0 ? pair : '0);
        acknowledge_event(fields, step == 0 ? "SC_EVENT" : "SC_DONE");
      end
    end else if (command.id == cmd_t::Adc) begin
      int unsigned sample = command.arg[1];
      if (command.arg[4] == 1) sample -= command.arg[2];
      if (command.arg[4] == 2) sample += command.arg[2];
      for (int step = 0; step < 3; step++) begin
        wait_for_event(sequence_id, command.id, 9, deadline, fields);
        `DV_CHECK_EQ_FATAL(fields[3], step, "ADC phase")
        `DV_CHECK_EQ_FATAL(fields[4], step == 1 ? command.arg[1] : 0, "ADC centre")
        case (step)
          0: cfg.chip_vif.force_adc_d_o(0);
          1: cfg.chip_vif.force_adc_d_o(sample);
          2: cfg.chip_vif.release_adc_d_o();
        endcase
        acknowledge_event(fields, step == 2 ? "SC_DONE" : "SC_EVENT");
      end
    end else if (command.id == cmd_t::Gpio) begin
      for (int i = 0; i < 2; i++) begin
        bit expected = command.arg[1][0] ^ command.arg[2][0] ^ i[0];
        wait_for_event(sequence_id, command.id, 16, deadline, fields);
        `DV_CHECK_EQ_FATAL(fields[3], command.arg[0], "IOR pad index")
        `DV_CHECK_EQ_FATAL(fields[4], expected, "requested level")
        // IOR10 through IOR12 are mapped to GPIO interface bits 28..30.
        for (int pad = 0; pad < 3; pad++) begin
          logic level = pad == command.arg[0] ? expected : 1'bz;
          `DV_CHECK_FATAL(cfg.chip_vif.gpios_if.pins[28 + pad] === level,
                          $sformatf("Unexpected level on IOR%0d", 10 + pad))
        end
        acknowledge_event(fields, i == 0 ? "SC_EVENT" : "SC_DONE");
      end
    end else if (command.id == cmd_t::DataControl) begin
      wait_for_event(sequence_id, command.id, 17, deadline, fields);
      `DV_CHECK_EQ_FATAL(fields[4], command.arg[1], "SRAM pattern")
      inject_data_error(command, fields[3]);
      acknowledge_event(fields, "SC_DONE");
    end else if (command.id == cmd_t::RramRepair) begin
      inject_rram_fault(sequence_id, command, deadline);
    end else if (command.id == cmd_t::Sysrst) begin
      sysrst_keys(sequence_id, command, deadline);
    end
    forever begin
      if ($time >= deadline) begin
        `uvm_fatal(`gfn, $sformatf("No SC_DONE for command %0d", sequence_id))
      end
      next_line(line, deadline - $time);
      if (line.substr(0, 5) == "SC_OBS") begin
        if (observed || !parse_line(line, "SC_OBS", 3, fields)) begin
          `uvm_fatal(`gfn, {"Duplicate or malformed observation: ", line})
        end
        `DV_CHECK_EQ_FATAL(fields[0], sequence_id)
        `DV_CHECK_EQ_FATAL(fields[1], command.id)
        observed = 1;
        observation = fields[2];
      end
      if (line.substr(0, 6) == "SC_DONE") break;
    end
    // SC_DONE sequence id status checks digest failed_check injected_check
    if (!parse_line(line, "SC_DONE", 7, fields)) `uvm_fatal(`gfn, {"Malformed line: ", line})
    `uvm_info(`gfn, $sformatf("Command %0d: digest %08h", sequence_id, fields[4]), UVM_LOW)
    `DV_CHECK_EQ(fields[0], sequence_id)
    `DV_CHECK_EQ(fields[1], command.id)
    if (command.id == cmd_t::DataControl) begin
      // Only the fourth check may fail. Never count an injected failure
      // as a successful functional observation.
      `DV_CHECK_EQ_FATAL(fields[2], 2, "expected data mismatch")
      `DV_CHECK_EQ_FATAL(fields[3], command.expected_checks())
      `DV_CHECK_EQ_FATAL(fields[5], 4, "first failure")
      `DV_CHECK_EQ_FATAL(fields[6], 4, "injection target")
      `DV_CHECK_FATAL(!observed, "unexpected control observation")
      return;
    end
    `DV_CHECK_EQ(fields[2], StatusOk)
    `DV_CHECK_EQ(fields[3], command.expected_checks())
    `DV_CHECK_EQ(fields[5], 0)
    `DV_CHECK_EQ(fields[6], 0)
    if (fields[2] == StatusOk) begin
      `DV_CHECK_FATAL(command.observation_matches(observed, observation),
                      $sformatf("Scenario %0d observation present=%0b value=%08h",
                                command.id, observed, observation))
    end

    // Keep diagnostics above even with coverage disabled. An earlier error
    // (including READY, console or bench checks) invalidates the session.
    if (!cfg.en_cov || command.id == cmd_t::Stop) return;
    if (reports.get_severity_count(UVM_ERROR) || reports.get_severity_count(UVM_FATAL)) return;
    result = eg2_scenario_result::type_id::create("result");
    if (result.capture(sequence_id, command, cheriot, cfg.use_otp_image, fields,
                       observed, observation)) begin
      p_sequencer.scenario_ap.write(result);
    end
  endtask
endclass
