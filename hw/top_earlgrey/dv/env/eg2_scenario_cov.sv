// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// One snapshot per checked reply. A consumer can keep it after the
// sequencer has drawn another command. The digest is diagnostic only.
class eg2_scenario_result extends uvm_object;
  `uvm_object_utils(eg2_scenario_result)
  `uvm_object_new

  int unsigned sequence_id;
  eg2_scenario_command::scenario_e id;
  bit [31:0] arg[8];
  bit cheriot;
  otp_type_e otp_image;
  int unsigned checks;
  bit [31:0] digest;

  // SC_DONE sequence id status checks digest failed_check injected_check.
  // Never count STOP, failed commands or deliberate checker failures.
  function bit capture(int unsigned seq_id, eg2_scenario_command command, bit mode,
                       otp_type_e image, bit [31:0] reply[$]);
    if (reply.size() != 7 || seq_id == 0 || command.id == eg2_scenario_command::Stop) return 0;
    if (reply[0] != seq_id || reply[1] != command.id || reply[2] != 0 ||
        reply[3] == 0 || reply[3] != command.expected_checks() ||
        reply[5] != 0 || reply[6] != 0) return 0;
    sequence_id = seq_id;
    id = command.id;
    arg = command.arg;
    cheriot = mode;
    otp_image = image;
    checks = reply[3];
    digest = reply[4];
    return 1;
  endfunction
endclass

class eg2_scenario_cov extends uvm_subscriber #(eg2_scenario_result);
  `uvm_component_utils(eg2_scenario_cov)

  covergroup completed_cg with function sample(bit cheriot, int unsigned id, int unsigned checks);
    option.per_instance = 1;
    mode: coverpoint cheriot;
    scenario: coverpoint id {
      bins implemented[] = {eg2_scenario_command::ColdBoot, eg2_scenario_command::Jtag,
                            eg2_scenario_command::Sysrst};
    }
    check_count: coverpoint checks {
      bins jtag = {3};
      bins cold_boot = {5};
      bins sysrst = {7};
    }
    mode_scenario: cross mode, scenario;
  endgroup

  function new(string name, uvm_component parent);
    super.new(name, parent);
    completed_cg = new();
    completed_cg.set_inst_name({get_full_name(), ".completed"});
  endfunction

  virtual function void write(eg2_scenario_result t);
    completed_cg.sample(t.cheriot, t.id, t.checks);
  endfunction
endclass
