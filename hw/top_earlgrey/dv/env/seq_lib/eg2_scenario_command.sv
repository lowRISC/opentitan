// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// One scenario command: the scenario number and its eight arguments. `pack` adds the frame
// header, the sequence number and the CRC.
class eg2_scenario_command extends uvm_object;
  // The scenario numbers.
  typedef enum bit [31:0] {
    Stop     = 0,
    ColdBoot = 1,
    Handover = 3,
    HandoverIrq = 4,
    Jtag     = 32,
    Sysrst   = 66
  } scenario_e;

  rand scenario_e id;
  rand bit [31:0] arg[8];

  // The JTAG service uses the round count and two data patterns.
  constraint id_c {id inside {ColdBoot, Handover, HandoverIrq, Jtag, Sysrst};}
  constraint handover_c {
    if (id inside {Handover, HandoverIrq}) {
      foreach (arg[i]) arg[i] == 0;
    }
  }
  constraint jtag_c {
    if (id == Jtag) {
      arg[0] inside {[1 : 8]};
      arg[1] != arg[6];
      foreach (arg[i]) if (!(i inside {0, 1, 6})) arg[i] == 0;
    }
  }

  constraint sysrst_c {
    if (id == Sysrst) {
      arg[0] inside {[0 : 2]};
      arg[1] inside {0, 1};
      foreach (arg[i]) if (i > 1) arg[i] == 0;
    }
  }

  `uvm_object_utils(eg2_scenario_command)
  `uvm_object_new

  // Independently predict the reported value. In a key transition the
  // first level is bit zero and the second is bit one.
  function bit observation_matches(bit present, bit [31:0] value);
    case (id)
      ColdBoot: return present && value == 1;  // RESET_INFO.POR
      Handover: return present && value == 0;
      HandoverIrq: return present && value == 128;
      Sysrst:   return present && value == (arg[1] ? 1 : 2);
      default:  return !present;
    endcase
  endfunction

  // The number of checks a passing command of this scenario reports.
  function int unsigned expected_checks();
    case (id)
      ColdBoot: return 5;
      Handover, HandoverIrq: return 26;
      Jtag:     return 3;
      Sysrst:   return 7;
      default:  return 0;
    endcase
  endfunction

  // The 13 words of the command with sequence number `sequence_id`.
  function void pack(int unsigned sequence_id, output bit [31:0] words[13]);
    words[0] = 32'h5343_4745;  // the magic, "EGCS"
    words[1] = 1;  // the protocol version
    words[2] = sequence_id;
    words[3] = id;
    foreach (arg[i]) words[4+i] = arg[i];
    words[12] = crc32(words);
  endfunction

  // The CRC-32 of words 0-11, each least significant byte first: polynomial 'hedb88320
  // reflected, initial value and final XOR all ones, as the firmware's scenario_crc32.
  static function bit [31:0] crc32(bit [31:0] words[13]);
    bit [31:0] crc = '1;
    for (int i = 0; i < 12; i++) begin
      crc ^= words[i];
      repeat (32) crc = crc[0] ? (crc >> 1) ^ 32'hedb8_8320 : crc >> 1;
    end
    return ~crc;
  endfunction
endclass
