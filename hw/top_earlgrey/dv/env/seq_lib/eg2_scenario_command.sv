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
    Connectivity = 7,
    BusError = 8,
    Concurrent = 10,
    Interrupt = 11,
    AlertRoute = 12,
    Sram = 13,
    Capability = 15,
    MmioCapability = 16,
    Revoke = 18,
    RevokeTraffic = 19,
    RramOps = 21,
    RramPaths = 22,
    RramRepair = 24,
    OtpWindow = 28,
    OtpLock = 29,
    DebugRun = 33,
    Clock = 41,
    Hmac = 45,
    DataControl = 61,
    Gpio = 50,
    Uart = 51,
    I2c = 55,
    Adc = 58,
    Sysrst   = 66
  } scenario_e;

  rand scenario_e id;
  rand bit [31:0] arg[8];

  // The enum limits selection to implemented commands. STOP ends a session.
  constraint non_stop_c {id != Stop;}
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

  constraint connectivity_c {
    if (id inside {Connectivity, BusError, Concurrent}) {
      arg[0] inside {0, 1};
      arg[3] != arg[2];
      arg[3] != ~arg[2];
      foreach (arg[i]) if (!(i inside {0, 2, 3})) arg[i] == 0;
    }
  }

  constraint irq_c {
    if (id == Interrupt) {
      arg[0] inside {[1:3]};
      arg[1] inside {[1:3]};
      foreach (arg[i]) if (i > 1) arg[i] == 0;
    }
  }

  constraint alert_route_c {
    if (id == AlertRoute) {
      arg[0] inside {[0:2]};
      foreach (arg[i]) if (i != 0) arg[i] == 0;
    }
  }

  constraint sram_c {
    if (id == Sram) {
      arg[0] dist {0 := 4, 63 := 4, [1:62] :/ 8};
      arg[1] inside {[1:64]};
      arg[1] <= 64 - arg[0];
      arg[3] inside {0, 2};
      arg[4] inside {[0:2]};
      if (arg[4] == 0) arg[5] == 0;
      if (arg[4] == 1) arg[5] inside {0, 2};
      if (arg[4] == 2) arg[5] < 4;
      arg[6] == 0;
      arg[7] == 0;
    }
  }

  constraint cap_c {
    if (id == Capability) {
      arg[0] < 16;
      arg[3] == 0;
      arg[4] inside {[0:2]};
      arg[5] < 8;
      if (arg[4] == 0) arg[5][1:0] == 0;
      if (arg[4] == 1) arg[5][0] == 0;
      arg[6] == 0;
      arg[7] == 0;
    }
  }

  constraint mmio_cap_c {
    if (id == MmioCapability) {
      arg[0] < 2;
      foreach (arg[i]) if (i > 0) arg[i] == 0;
    }
  }

  constraint revoke_c {
    if (id inside {Revoke, RevokeTraffic}) {
      arg[0] inside {[2:16]};
      arg[1] != 0;
      foreach (arg[i]) if (i > 2) arg[i] == 0;
    }
  }

  constraint rram_ops_c {
    if (id inside {RramOps, RramPaths}) {
      arg[0] inside {[0:3]};
      arg[7] inside {0, 1};
      foreach (arg[i]) if (!(i inside {0, 3, 7})) arg[i] == 0;
    }
  }

  constraint rram_repair_c {
    if (id == RramRepair) {
      arg[0] inside {[0:3]};
      arg[1] inside {[0:31]};
      arg[2] inside {1, 2};
      arg[4] inside {[0:63]};
      arg[5] inside {[0:63]};
      arg[6] inside {0, 1};
      arg[7] inside {0, 1};
    }
  }

  constraint otp_window_c {
    if (id inside {OtpWindow, OtpLock}) {
      arg[0] dist {0 := 1, 13 := 1, [1:12] :/ 2};
      foreach (arg[i]) if (i != 0) arg[i] == 0;
    }
  }

  constraint debug_run_c {
    if (id == DebugRun) {
      arg[0] inside {[1:4]};
      foreach (arg[i]) if (i != 0) arg[i] == 0;
    }
  }

  constraint clock_c {
    if (id == Clock) {
      arg[0] inside {1, 2};
      arg[1] inside {[0:7]};
      foreach (arg[i]) if (i > 1) arg[i] == 0;
    }
  }

  constraint hmac_c {
    if (id == Hmac) {
      arg[0] inside {[0:2]};
      foreach (arg[i]) if (i != 0) arg[i] == 0;
    }
  }

  constraint data_control_c {
    if (id == DataControl) {
      arg[0] inside {[0:31]};
      foreach (arg[i]) if (i > 1) arg[i] == 0;
    }
  }

  constraint gpio_c {
    if (id == Gpio) {
      arg[0] inside {[0:2]};
      arg[1] inside {0, 1};
      arg[2] inside {0, 1};
      foreach (arg[i]) if (i > 2) arg[i] == 0;
    }
  }

  constraint uart_c {
    if (id == Uart) {
      arg[0] inside {[1:3]};
      arg[1] inside {[0:255]};
      arg[2] inside {0, 1};
      foreach (arg[i]) if (i > 2) arg[i] == 0;
    }
  }

  constraint i2c_c {
    if (id == I2c) {
      arg[0] inside {[0:5]};
      arg[1] == 4;
      arg[2] inside {[8:119]};
      arg[4] inside {[0:2]};
      foreach (arg[i]) if (i > 4) arg[i] == 0;
    }
  }

  constraint adc_c {
    if (id == Adc) {
      arg[0] inside {[0:7]};
      arg[1] inside {[32:991]};
      arg[2] inside {[1:31]};
      arg[3] inside {[2:4]};
      arg[4] inside {[0:2]};
      foreach (arg[i]) if (i > 4) arg[i] == 0;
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
      Interrupt: begin
        case (arg[0])
          1: return present && value == top_earlgrey_pkg::TopEarlgreyPlicIrqIdUart1RxOverflow;
          2: return present && value == top_earlgrey_pkg::TopEarlgreyPlicIrqIdUart2RxOverflow;
          3: return present && value == top_earlgrey_pkg::TopEarlgreyPlicIrqIdUart3RxOverflow;
          default: return 0;
        endcase
      end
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
      Connectivity: return 8;
      BusError: return 9;
      Concurrent: return 11;
      Interrupt: return 22;
      AlertRoute: return 6;
      Sram: return 128;
      Capability: return 8;
      MmioCapability: return 9;
      Revoke: return 16 + arg[0];
      RevokeTraffic: return 16 + arg[0] + 1;
      RramOps: return 140;
      RramPaths: return 268;
      RramRepair: return 189;
      OtpWindow: return 6;
      OtpLock: return 12;
      DebugRun: return 3;
      Clock: return 8;
      Hmac: return 15;
      DataControl: return 5;
      Gpio: return 7;
      Uart: return 22;
      I2c: return 51;
      Adc: return 27;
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
