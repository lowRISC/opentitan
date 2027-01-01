// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Event 12. The firmware samples each level before requesting the next
// one. Step 2 releases the pad before the firmware restores the pinmux.
protected task sysrst_keys(int unsigned sequence_id, eg2_scenario_command command, time deadline);
  int unsigned key = command.arg[0];
  bit saved_enable = cfg.chip_vif.sysrst_ctrl_if.pins_oe[key];
  logic saved_value = cfg.chip_vif.sysrst_ctrl_if.pins_o[key];
  bit [31:0] fields[$];
  for (int unsigned step = 0; step < 3; step++) begin
    bit level = command.arg[1][0] ^ step[0];
    wait_for_event(sequence_id, command.id, 12, deadline, fields);
    `DV_CHECK_EQ_FATAL(fields[3], step, "system reset step")
    `DV_CHECK_EQ_FATAL(fields[4], key, "system reset key")
    if (step < 2) begin
      cfg.chip_vif.sysrst_ctrl_if.drive_pin(key, level);
      cfg.chip_vif.aon_clk_por_rst_if.wait_clks(5);
      `DV_CHECK_EQ(cfg.chip_vif.sysrst_ctrl_if.pins[key], level, "key pad")
      acknowledge_event(fields, "SC_EVENT");
    end else begin
      cfg.chip_vif.sysrst_ctrl_if.pins_o[key] = saved_value;
      cfg.chip_vif.sysrst_ctrl_if.drive_en_pin(key, saved_enable);
      acknowledge_event(fields, "SC_DONE");
    end
  end
endtask
