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

  typedef eg2_scenario_command cmd_t;

  // Provisioning is fixed for the session. Custom OTP images do not tell
  // us their life-cycle state, so they cannot earn this coverage.
  covergroup scenario_lc_cg with function sample(bit cheriot, otp_type_e image, int unsigned id);
    option.per_instance = 1;
    mode: coverpoint cheriot;
    life_cycle: coverpoint image {
      bins test_unlocked = {OtpTypeLcStTestUnlocked0, OtpTypeLcStTestUnlocked1,
                            OtpTypeLcStTestUnlocked2};
      bins dev = {OtpTypeLcStDev};
      bins rma = {OtpTypeLcStRma};
    }
    scenario: coverpoint id {
      bins implemented[] = {cmd_t::ColdBoot, cmd_t::Jtag, cmd_t::Sysrst};
    }
    by_image: cross mode, life_cycle, scenario;
  endgroup

  covergroup scenario_arguments_cg with function sample(bit cheriot, int unsigned id,
                                                       int unsigned arg0, bit level);
    option.per_instance = 1;
    mode: coverpoint cheriot;
    rounds: coverpoint arg0 iff (id == cmd_t::Jtag) {
      bins first = {1};
      bins interior = {[2:7]};
      bins last = {8};
    }
    key: coverpoint arg0 iff (id == cmd_t::Sysrst) {
      bins keys[] = {[0:2]};
    }
    initial_level: coverpoint level iff (id == cmd_t::Sysrst);
    debug_rounds: cross mode, rounds;
    key_transitions: cross mode, key, initial_level;
  endgroup

  covergroup scenario_order_cg with function sample(bit cheriot, int unsigned prior,
                                                   int unsigned current);
    option.per_instance = 1;
    mode: coverpoint cheriot;
    previous_scenario: coverpoint prior {
      bins choices[] = {cmd_t::ColdBoot, cmd_t::Jtag, cmd_t::Sysrst};
    }
    next_scenario: coverpoint current {
      bins choices[] = {cmd_t::ColdBoot, cmd_t::Jtag, cmd_t::Sysrst};
    }
    pairs: cross mode, previous_scenario, next_scenario;
  endgroup

  // Keep the values, never a handle to an object owned by the producer.
  int unsigned last_sequence;
  cmd_t::scenario_e last_id;
  otp_type_e last_image;
  bit last_mode;

  function bit adjacent(eg2_scenario_result t);
    return t.sequence_id > 1 && last_sequence == t.sequence_id - 1 &&
           last_mode == t.cheriot && last_image == t.otp_image;
  endfunction

  function new(string name, uvm_component parent);
    super.new(name, parent);
    scenario_lc_cg = new();
    scenario_arguments_cg = new();
    scenario_order_cg = new();
    completed_cg = new();
    completed_cg.set_inst_name({get_full_name(), ".completed"});
  endfunction

  virtual function void write(eg2_scenario_result t);
    completed_cg.sample(t.cheriot, t.id, t.checks);
    scenario_lc_cg.sample(t.cheriot, t.otp_image, t.id);
    scenario_arguments_cg.sample(t.cheriot, t.id, t.arg[0], t.arg[1][0]);
    // Sequence 1 starts a fresh history after READY. Rejected results and
    // missing sequence numbers must not create artificial pairs.
    if (adjacent(t)) scenario_order_cg.sample(t.cheriot, last_id, t.id);
    last_sequence = t.sequence_id;
    last_id = t.id;
    last_mode = t.cheriot;
    last_image = t.otp_image;
  endfunction
endclass
