// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Firmware publishes a word in main SRAM after initializing it. Check the
// request over SBA before writing the completion token to the same word.
protected task debug_registers(eg2_scenario_command command, bit [31:0] address);
  localparam bit [31:0] Base = top_earlgrey_pkg::TOP_EARLGREY_SRAM_CTRL_MAIN_RAM_BASE_ADDR;
  localparam int unsigned Size = top_earlgrey_pkg::TOP_EARLGREY_SRAM_CTRL_MAIN_RAM_SIZE_BYTES;
  uvm_reg_data_t value;
  sba_access_err_e error;
  logic [31:0] words[$];
  `DV_CHECK_FATAL(address[1:0] == 0 && address >= Base && address <= Base + Size - 4,
                  "JTAG mailbox outside main SRAM or misaligned")
  cfg.debugger.set_dmactive(1);
  cfg.debugger.sba_read(address, words, error);
  `DV_CHECK_EQ_FATAL(error, SbaErrNone)
  `DV_CHECK_EQ_FATAL(words.size(), 1)
  `DV_CHECK_EQ_FATAL(words[0], 32'h51a7_0001, "JTAG request")
  csr_wr(.ptr(cfg.jtag_dmi_ral.dmcontrol.hartsello), .value(0), .blocking(1));
  csr_wr(.ptr(cfg.jtag_dmi_ral.dmcontrol.hartselhi), .value(0), .blocking(1));
  csr_rd(.ptr(cfg.jtag_dmi_ral.hartinfo), .value(value), .blocking(1));
  `DV_CHECK_EQ_FATAL(get_field_val(cfg.jtag_dmi_ral.hartinfo.nscratch, value), 2)
  `DV_CHECK_EQ_FATAL(get_field_val(cfg.jtag_dmi_ral.hartinfo.dataaccess, value), 1)
  `DV_CHECK_EQ_FATAL(get_field_val(cfg.jtag_dmi_ral.hartinfo.datasize, value), 2)
  `DV_CHECK_EQ_FATAL(get_field_val(cfg.jtag_dmi_ral.hartinfo.dataaddr, value), 'h380)
  for (int unsigned i = 0; i < command.arg[0]; i++) begin
    bit [31:0] data0 = command.arg[1] ^ (32'h9e3779b9 * i);
    bit [31:0] data1 = command.arg[6] + 32'h85ebca6b * i;
    csr_wr(.ptr(cfg.jtag_dmi_ral.abstractdata[0]), .value(data0), .blocking(1));
    csr_wr(.ptr(cfg.jtag_dmi_ral.abstractdata[1]), .value(data1), .blocking(1));
    csr_rd(.ptr(cfg.jtag_dmi_ral.abstractdata[0]), .value(value), .blocking(1));
    `DV_CHECK_EQ_FATAL(value, data0, "data0 read back")
    csr_rd(.ptr(cfg.jtag_dmi_ral.abstractdata[1]), .value(value), .blocking(1));
    `DV_CHECK_EQ_FATAL(value, data1, "data1 read back")
  end
  words[0] = 32'h600d_0002;
  cfg.debugger.sba_write(address, words, error);
  `DV_CHECK_EQ_FATAL(error, SbaErrNone)
  cfg.debugger.set_dmactive(0);
endtask

// Read the word the CPU just wrote. In the error case, deliberately
// issue the two malformed requests first. A normal read must still work.
protected task fabric_access(eg2_scenario_command command);
  bit [31:0] base = command.arg[0] ? top_earlgrey_pkg::TOP_EARLGREY_GPIO1_BASE_ADDR :
                                    top_earlgrey_pkg::TOP_EARLGREY_GPIO0_BASE_ADDR;
  bit [31:0] address = base + gpio_reg_pkg::GPIO_DIRECT_OUT_OFFSET;
  logic [31:0] words[$];
  sba_access_err_e error;
  cfg.debugger.set_dmactive(1);
  if (command.id == eg2_scenario_command::BusError) begin
    for (int i = 0; i < 2; i++) begin
      sba_access_item item = sba_access_item::type_id::create("invalid_read");
      item.bus_op = BusOpRead;
      item.addr = i == 0 ? address + 1 : base;
      item.size = i == 0 ? SbaAccessSize32b : SbaAccessSize64b;
      item.readonaddr = 1;
      item.readondata = 0;
      item.autoincrement = 0;
      cfg.debugger.sba_access(item);
      `DV_CHECK_FATAL(!item.timed_out && !item.is_busy_err, "SBA timeout or busy error")
      `DV_CHECK_EQ_FATAL(item.is_err, (i == 0 ? SbaErrBadAlignment : SbaErrBadSize))
    end
  end
  cfg.debugger.sba_read(address, words, error);
  `DV_CHECK_EQ_FATAL(error, SbaErrNone)
  `DV_CHECK_EQ_FATAL(words.size(), 1)
  `DV_CHECK_EQ_FATAL(words[0], command.arg[3], "SBA sees the CPU write")
  cfg.debugger.set_dmactive(0);
endtask
