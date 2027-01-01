// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// One scenario command: the scenario number and its eight arguments. `pack` adds the frame
// header, the sequence number and the CRC.
class eg2_scenario_command extends uvm_object;
  // The scenario numbers.
  typedef enum bit [31:0] {
    Stop      = 0,
    ColdBoot  = 1,
    WarmReset = 2
  } scenario_e;

  rand scenario_e id;
  rand bit [31:0] arg[8];

  // The scenarios a random command may pick; STOP only ends the session.
  constraint id_c {id inside {ColdBoot, WarmReset};}

  `uvm_object_utils(eg2_scenario_command)
  `uvm_object_new

  // The number of checks a passing command of this scenario reports.
  function int unsigned expected_checks();
    case (id)
      ColdBoot:  return 5;
      WarmReset: return 8;
      default:   return 0;
    endcase
  endfunction

  // Whether the firmware replies only after it has booted again.
  function bit resets_chip();
    return id == WarmReset;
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
