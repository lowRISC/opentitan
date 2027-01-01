// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// One snapshot per checked reply. A consumer can keep it after the
// sequencer has drawn another command. The digest is diagnostic only.
class eg2_scenario_result extends uvm_object;
  `uvm_object_utils(eg2_scenario_result)
  `uvm_object_new

  // The mask ROM has no SC_DONE protocol. The dedicated sequence
  // publishes a terminal result only after its UART and status checks.
  bit terminal_boot;
  int unsigned sequence_id;
  eg2_scenario_command::scenario_e id;
  bit [31:0] arg[8];
  bit cheriot;
  otp_type_e otp_image;
  bit has_observation;
  bit [31:0] observation;
  int unsigned checks;
  bit [31:0] digest;

  // SC_DONE sequence id status checks digest failed_check injected_check.
  // Never count STOP, failed commands or deliberate checker failures.
  function bit capture(int unsigned seq_id, eg2_scenario_command command, bit mode,
                       otp_type_e image, bit [31:0] reply[$], bit present, bit [31:0] value);
    if (!command.observation_matches(present, value)) return 0;
    if (reply.size() != 7 || seq_id == 0 || command.id == eg2_scenario_command::Stop) return 0;
    if (reply[0] != seq_id || reply[1] != command.id || reply[2] != 0 ||
        reply[3] == 0 || reply[3] != command.expected_checks() ||
        reply[5] != 0 || reply[6] != 0) return 0;
    has_observation = present;
    observation = value;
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
                            eg2_scenario_command::Sysrst, eg2_scenario_command::Handover,
                            eg2_scenario_command::Connectivity,
                            eg2_scenario_command::BusError,
                            eg2_scenario_command::Concurrent,
                            eg2_scenario_command::Interrupt,
                            eg2_scenario_command::AlertRoute,
                            eg2_scenario_command::Sram,
                            eg2_scenario_command::Capability,
                            eg2_scenario_command::MmioCapability,
                            eg2_scenario_command::Revoke,
                            eg2_scenario_command::RevokeTraffic,
                            eg2_scenario_command::RramOps,
                            eg2_scenario_command::RramPaths,
                            eg2_scenario_command::RramRepair,
                            eg2_scenario_command::OtpWindow,
                            eg2_scenario_command::OtpLock,
                            eg2_scenario_command::DebugRun,
                            eg2_scenario_command::Clock,
                            eg2_scenario_command::Hmac,
                            eg2_scenario_command::Gpio,
                            eg2_scenario_command::Uart,
                            eg2_scenario_command::I2c,
                            eg2_scenario_command::Adc,
                            eg2_scenario_command::HandoverIrq};
    }
    check_count: coverpoint checks {
      bins jtag = {3};
      bins cold_boot = {5};
      bins sysrst = {7};
      bins fabric[] = {8, 9, 11};
      bins alert_route = {6};
      bins interrupt = {22};
      bins sram = {128};
      bins sweep = {[18:21], [23:25], [27:33]};
      bins rram[] = {140, 189, 268};
      bins otp_lock = {12};
      bins sha256 = {15};
      bins i2c = {51};
      bins handover = {26};
    }
    mode_scenario: cross mode, scenario {
      ignore_bins rv_handover = binsof(mode) intersect {0} && binsof(scenario) intersect {3, 4, 19, 18, 16, 15};
    }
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

  // These are outcomes of completed checks. In particular a rejected
  // image is a successful test only after the rejection check passes.
  typedef enum {ColdStart, Handover, SignedBoot, RejectedBoot} boot_e;
  typedef enum {OneHalfCorrected, BothHalvesCorrected, Uncorrectable} memory_e;
  typedef enum {RegistersAllowed, AccessDenied} debug_e;

  covergroup boot_outcome_cg with function sample(bit cheriot, boot_e outcome);
    option.per_instance = 1;
    mode: coverpoint cheriot;
    result: coverpoint outcome;
    boot_by_mode: cross mode, result {
      ignore_bins rv_handover = binsof(mode) intersect {0} && binsof(result) intersect {Handover};
    }
  endgroup

  covergroup memory_outcome_cg with function sample(bit cheriot, memory_e outcome,
                                                   int unsigned row_index);
    option.per_instance = 1;
    mode: coverpoint cheriot;
    result: coverpoint outcome;
    row_in_page: coverpoint row_index {
      bins first = {0};
      bins middle = {[1:30]};
      bins last = {31};
    }
    location: cross mode, result, row_in_page;
  endgroup

  covergroup debug_outcome_cg with function sample(bit cheriot, debug_e outcome);
    option.per_instance = 1;
    mode: coverpoint cheriot;
    result: coverpoint outcome;
    policy: cross mode, result;
  endgroup

  // Only successful handlers reach write(). Their IDs identify which
  // contract was checked. A debug denial also needs a closed OTP image.
  protected function void sample_outcomes(eg2_scenario_result t);
    case (t.id)
      cmd_t::ColdBoot: boot_outcome_cg.sample(t.cheriot, ColdStart);
      cmd_t::Handover, cmd_t::HandoverIrq: begin
        if (t.cheriot) boot_outcome_cg.sample(t.cheriot, Handover);
      end
      5: boot_outcome_cg.sample(t.cheriot, SignedBoot);
      6: boot_outcome_cg.sample(t.cheriot, RejectedBoot);
      24: begin
        if (t.arg[2] == 1) memory_outcome_cg.sample(t.cheriot, OneHalfCorrected, t.arg[1]);
        if (t.arg[2] == 2) memory_outcome_cg.sample(t.cheriot, BothHalvesCorrected, t.arg[1]);
      end
      25: memory_outcome_cg.sample(t.cheriot, Uncorrectable, t.arg[1]);
      31: if (t.otp_image == OtpTypeLcStProd) debug_outcome_cg.sample(t.cheriot, AccessDenied);
      cmd_t::Jtag: debug_outcome_cg.sample(t.cheriot, RegistersAllowed);
      default: ;
    endcase
  endfunction

  // Hash lengths are measured in bytes. AES sizes count blocks.
  covergroup crypto_completed_cg with function sample(bit cheriot, int unsigned alg,
                                                     int unsigned size);
    option.per_instance = 1;
    mode: coverpoint cheriot;
    algorithm: coverpoint alg {
      bins sha256 = {0}; bins hmac_sha256 = {1};
      bins aes128_ecb = {2}; bins aes128_cbc = {3}; bins aes128_ctr = {4};
      bins aes256_ecb = {5}; bins aes256_cbc = {6}; bins aes256_ctr = {7};
      bins sha3_256 = {8}; bins sha3_512 = {9}; bins shake128 = {10}; bins shake256 = {11};
      bins cshake128 = {12}; bins cshake256 = {13}; bins kmac128 = {14}; bins kmac256 = {15};
    }
    hash_algorithm: coverpoint alg iff (alg <= 1) { bins sha256 = {0}; bins hmac_sha256 = {1}; }
    length: coverpoint size iff (alg <= 1) {
      bins boundaries[] = {0, 1, 55, 56, 63, 64, 65, 127, 128};
      bins short_message = {[2:54]};
      bins padding_region = {[57:62]};
      bins second_block = {[66:126]};
    }
    aes_blocks: coverpoint size iff (alg inside {[2:7]}) {
      bins blocks[] = {[1:4]};
    }
    by_algorithm: cross mode, algorithm;
    hash_lengths: cross mode, hash_algorithm, length;
    block_counts: cross mode, aes_blocks;
  endgroup

  covergroup peripheral_completed_cg with function sample(bit cheriot, int unsigned id,
      int unsigned instance_id, int unsigned priority_value, bit [31:0] mask);
    option.per_instance = 1;
    mode: coverpoint cheriot;
    scenario: coverpoint id { bins interrupt_path = {11}; bins gpio = {50}; }
    instance_id_cp: coverpoint instance_id { bins instances[] = {[0:3]}; }
    priority_cp: coverpoint priority_value iff (id == 11) { bins values[] = {[1:3]}; }
    mask_cp: coverpoint mask iff (id == 50) {
      bins none = {0}; bins all_bits = {32'hffff_ffff};
      bins lower = {32'h0000_ffff}; bins upper = {32'hffff_0000};
      bins mixed = {[1:32'h0000_fffe], [32'h0001_0000:32'hfffe_ffff],
                    [32'hffff_0001:32'hffff_fffe]};
    }
    routing: cross mode, scenario, instance_id_cp {
      ignore_bins no_uart0 = binsof(scenario.interrupt_path) &&
                            binsof(instance_id_cp) intersect {0};
      ignore_bins no_gpio23 = binsof(scenario.gpio) &&
                             binsof(instance_id_cp) intersect {2, 3};
    }
    irq_priority: cross mode, instance_id_cp, priority_cp iff (id == 11) {
      ignore_bins no_uart0 = binsof(instance_id_cp) intersect {0};
    }
    gpio_mask: cross mode, instance_id_cp, mask_cp iff (id == 50) {
      ignore_bins no_gpio23 = binsof(instance_id_cp) intersect {2, 3};
    }
  endgroup

  covergroup i2c_options_cg with function sample(bit cheriot, int unsigned speed,
                                                 bit [4:0] options, int unsigned abort_target);
    option.per_instance = 1;
    mode: coverpoint cheriot;
    speed_cp: coverpoint speed { bins standard = {0}; bins fast = {1}; bins fast_plus = {2}; }
    restart: coverpoint options[0];
    tx_stretch: coverpoint options[1];
    nack: coverpoint options[3:2] { bins none = {0}; bins address = {1}; bins data = {2}; }
    pin_override: coverpoint options[4];
    recovery: coverpoint abort_target {
      bins uninterrupted = {0}; bins host_reset = {1}; bins target_reset = {2};
    }
    recovery_mode: cross mode, recovery;
    override_mode: cross mode, pin_override;
    speed_mode: cross mode, speed_cp;
    nack_mode: cross mode, nack;
  endgroup

  covergroup spi_completed_cg with function sample(bit cheriot, int unsigned bytes,
                                                   int unsigned period_ps, gap_ns);
    option.per_instance = 1;
    mode: coverpoint cheriot;
    size: coverpoint bytes {
      bins one = {1}; bins word = {4}; bins full_fifo = {64}; bins other = {[2:3], [5:63]};
    }
    clock_period: coverpoint period_ps { bins mhz48 = {20834}; bins mhz20 = {50000}; }
    gap: coverpoint gap_ns {
      bins zero = {0};
      bins short_gap = {[1:100]};
      bins long_gap = {[101:1000]};
    }
    checked_transfer: cross mode, size, clock_period, gap;
  endgroup

  protected function void sample_transfers(eg2_scenario_result t);
    case (t.id)
      cmd_t::Interrupt: peripheral_completed_cg.sample(t.cheriot, t.id, t.arg[0], t.arg[1], 0);
      // The selected pad uses GPIO1 bit 25, 26 or 27. The starting
      // level and inversion do not change the set of pins driven.
      cmd_t::Gpio: peripheral_completed_cg.sample(t.cheriot, t.id, 1, 0,
                                                 32'b1 << (25 + t.arg[0]));
      cmd_t::Hmac: begin
        // The firmware selects a known-answer vector by index.
        case (t.arg[0])
          0: crypto_completed_cg.sample(t.cheriot, 0, 4);
          1: crypto_completed_cg.sample(t.cheriot, 0, 56);
          2: crypto_completed_cg.sample(t.cheriot, 0, 64);
          default: `uvm_error("SC_VECTOR", "Unknown SHA-256 vector")
        endcase
      end
      54: spi_completed_cg.sample(t.cheriot, t.arg[0], t.arg[6], t.arg[7]);
      55: i2c_options_cg.sample(t.cheriot, t.arg[4], t.arg[5][4:0], t.arg[6]);
      default: ;
    endcase
  endfunction

  // A command alone cannot sample a reset or key transition. Use the
  // checked observation from firmware for the outcome and the command
  // for the pad selection.
  covergroup system_validation_cg with function sample(bit cheriot, int unsigned id,
                                                       int unsigned key, bit [31:0] value);
    option.per_instance = 1;
    mode: coverpoint cheriot;
    pending_at_switch: coverpoint value iff (id inside {cmd_t::Handover, cmd_t::HandoverIrq}) {
      bins clear = {0};
      bins timer = {128};
    }
    claimed_source: coverpoint value iff (id == cmd_t::Interrupt) {
      bins uart[] = {top_earlgrey_pkg::TopEarlgreyPlicIrqIdUart1RxOverflow,
                     top_earlgrey_pkg::TopEarlgreyPlicIrqIdUart2RxOverflow,
                     top_earlgrey_pkg::TopEarlgreyPlicIrqIdUart3RxOverflow};
    }
    delivery: cross mode, claimed_source;
    reset_reason: coverpoint value iff (id == cmd_t::ColdBoot) {
      bins power_on = {1};
    }
    pad: coverpoint key iff (id == cmd_t::Sysrst) {
      bins keys[] = {[0:2]};
    }
    transition_seen: coverpoint value iff (id == cmd_t::Sysrst) {
      bins falling = {1};
      bins rising = {2};
    }
    boot: cross mode, reset_reason;
    key_change: cross mode, pad, transition_seen;
  endgroup

  covergroup sram_completed_cg with function sample(bit cheriot, int unsigned bank,
                                                    int unsigned width, int unsigned lane,
                                                    int unsigned first, int unsigned last);
    option.per_instance = 1;
    mode: coverpoint cheriot;
    memory: coverpoint bank { bins main = {0}; bins retention = {2}; }
    access: coverpoint width { bins word = {0}; bins half = {1}; bins octet = {2}; }
    byte_offset: coverpoint lane { bins offsets[] = {[0:3]}; }
    starts_at_boundary: coverpoint (first == 0);
    ends_at_boundary: coverpoint (last == 63);
    lanes: cross mode, memory, access, byte_offset {
      ignore_bins word_offset = binsof(access.word) && binsof(byte_offset) intersect {[1:3]};
      ignore_bins odd_half = binsof(access.half) && binsof(byte_offset) intersect {1, 3};
    }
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
    boot_outcome_cg = new();
    memory_outcome_cg = new();
    debug_outcome_cg = new();
    crypto_completed_cg = new();
    peripheral_completed_cg = new();
    spi_completed_cg = new();
    i2c_options_cg = new();
    system_validation_cg = new();
    sram_completed_cg = new();
    completed_cg = new();
    completed_cg.set_inst_name({get_full_name(), ".completed"});
  endfunction

  virtual function void write(eg2_scenario_result t);
    if (t.terminal_boot) begin
      sample_outcomes(t);
      last_sequence = 0;
      return;
    end
    if (t.id == cmd_t::Sram) begin
      sram_completed_cg.sample(t.cheriot, t.arg[3], t.arg[4], t.arg[5], t.arg[0],
                               t.arg[0] + t.arg[1] - 1);
    end
    sample_transfers(t);
    if (t.has_observation) begin
      system_validation_cg.sample(t.cheriot, t.id, t.arg[0], t.observation);
    end
    sample_outcomes(t);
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
