// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// The repair test owns pages 3588 through 3591. It programs a page
// before requesting injection and rewrites it through the controller
// afterwards. Only the data bits of the selected 144-bit row may change.
protected bit rram_fault_used;

protected task inject_rram_fault(int unsigned sequence_id, eg2_scenario_command command,
                                 time deadline);
  bit [31:0] fields[$];
  bit [143:0] mask;
  int unsigned offset;
  string path;
  `DV_CHECK_FATAL(!rram_fault_used, "Only one RRAM fault is allowed per boot")
  `DV_CHECK_FATAL(command.arg[0] < 4 && command.arg[1] < 32, "Invalid scratch page or row")
  `DV_CHECK_FATAL(command.arg[2] inside {1, 2}, "Invalid correction class")
  `DV_CHECK_FATAL(command.arg[4] < 64 && command.arg[5] < 64 && command.arg[6] < 2,
                  "Invalid RRAM bit selection")
  offset = (3588 + command.arg[0]) * 512 + 16 * command.arg[1];
  wait_for_event(sequence_id, command.id, 1, deadline, fields);
  `DV_CHECK_EQ_FATAL(fields[3], offset, "RRAM fault address")
  `DV_CHECK_EQ_FATAL(fields[4], command.arg[2], "RRAM correction class")
  if (command.arg[2] == 2) begin
    // One correctable bit in each half.
    mask[command.arg[4]] = 1;
    mask[64 + command.arg[5]] = 1;
  end else begin
    mask[64 * command.arg[6] + command.arg[4]] = 1;
  end
  path = $sformatf("%0s[%0d]", cfg.mem_bkdr_util_h[RramData].get_full_path(0), offset >> 4);
  wait_rram_rd_buf_rdy(offset, offset + 15, 100_000);
  rram_ctrl_bkdr_util_pkg::rram_row_flip_bits(path, mask);
  rram_fault_used = 1;
  `uvm_info(`gfn, $sformatf("RRAM fault at %08h mask %036h", offset, mask), UVM_LOW)
  acknowledge_event(fields, "SC_DONE");
endtask
