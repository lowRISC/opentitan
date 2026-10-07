// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Adapter to access JTAG DTM registers via JTAG.
class jtag_dtm_reg_adapter extends uvm_reg_adapter;
  `uvm_object_utils(jtag_dtm_reg_adapter)

  // Used when producing bus items for reads. See notes above set_reg_block() for details.
  local uvm_reg_map m_reg_map;

  // IR length to use in transactions. Set this with set_ir_len.
  local int unsigned m_ir_len;

  function new(string name = "");
    super.new(name);
    supports_byte_enable = 0;
    provides_responses = 1;
    // Have the uvm_reg_map to use this sequence to sync with the driver instead.
    parent_sequence = jtag_base_seq::type_id::create("parent_sequence");
    `DV_CHECK_GE_FATAL(`UVM_REG_DATA_WIDTH, JTAG_DRW)
  endfunction

  // Pass a handle to a uvm_reg_map that represents the DTM registers. This will be used by the
  // register adapter to generate bus items that represent register reads (in reg2bus). The tricky
  // thing is that the only way to read a register over JTAG is to write something to it and then
  // see the DR that comes out. In order for the stimulus to have as little impact as possible, this
  // model allows a sequence to write the value that we currently believe is in the register.
  //
  // If there is no such map available, reg2bus will send a DR of zero to read a register.
  function void set_reg_map(uvm_reg_map reg_map);
    m_reg_map = reg_map;
  endfunction

  // Set the IR length to use for transactions
  function void set_ir_len(int unsigned ir_len);
    if (!ir_len) `uvm_fatal(get_name(), "ir_len must be greater than zero.")
    m_ir_len = ir_len;
  endfunction

  function uvm_sequence_item reg2bus(const ref uvm_reg_bus_op rw);
    jtag_item req;
    logic [JTAG_DRW-1:0] data;
    int unsigned dr_len;

    data = (rw.kind == UVM_READ) ? get_wdata_for_read(rw.addr) : rw.data[JTAG_DRW-1:0];

    // Use the register width where it is known: IEEE 1800.2 UVM rounds rw.n_bits up to whole bytes,
    // which would turn a 50-bit dmi scan into 56 bits
    dr_len = get_dr_len(rw.addr, rw.n_bits);
    `DV_CHECK_LE_FATAL(dr_len, rw.n_bits, "Sub-word JTAG DTM register accesses are not supported")

    req = jtag_item::type_id::create("req");
    if (!req.randomize() with {
          ir_len == m_ir_len;
          ir     == rw.addr[JTAG_IRW-1:0];
          dr_len == local::dr_len;
          dr     == local::data;
          bus_op == (rw.kind == UVM_WRITE) ? dv_utils_pkg::BusOpWrite : dv_utils_pkg::BusOpRead;
          skip_reselected_ir == 1;
        }) begin
      `uvm_fatal(get_name(), "Failed to randomize JTAG item.")
    end
    `uvm_info(`gfn, $sformatf("reg2bus: %0s", req.sprint(uvm_default_line_printer)), UVM_HIGH)
    return req;
  endfunction

  // Infer a DR length for accessing the given address
  //
  // If addr is the address of a register in m_reg_map then the DR length should equal the size of
  // the register (which might not be a whole number of bytes). If it is not known to be the address
  // of a register (either because m_reg_map is missing or because the address doesn't have a
  // register in the map) then fall back on n_bits.
  local function int unsigned get_dr_len(uvm_reg_addr_t addr, int unsigned n_bits);
    uvm_reg base_reg;

    if (m_reg_map == null) begin
      return n_bits;
    end

    base_reg = m_reg_map.get_reg_by_offset(addr);
    if (base_reg == null) begin
      return n_bits;
    end

    return base_reg.get_n_bits();
  endfunction: get_dr_len

  // Get the value to send in DR that we believe is least likely to alter the current value of a
  // register at addr. See notes above set_reg_map for more information.
  local function uvm_reg_data_t get_wdata_for_read(uvm_reg_addr_t addr);
    uvm_reg           base_reg;
    jtag_dtm_base_reg dtm_reg;

    if (m_reg_map == null) begin
      // We don't seem to have a register map, so have no way to know whether there is a register at
      // addr. This is a user error: the adapter should have been given a reg map before being used.
      `uvm_error(get_name(), "A JTAG register adapter needs a reg_map to predict wdata for reads.")
      return 0;
    end

    base_reg = m_reg_map.get_reg_by_offset(addr);
    if (base_reg == null) begin
      // If we don't believe there is a register at addr, that's fine: we don't expect the access to
      // work, but it doesn't really matter what to send in DR.
      `uvm_info(get_name(), "Picking wdata of zero for read with no known register.", UVM_HIGH)
      return 0;
    end

    if (!$cast(dtm_reg, base_reg)) begin
      // jtag_agent assumes that it will only access registers that are the special class
      // jtag_dtm_base_reg (and therefore have a get_wdata_for_read function). We don't support
      // arbitrary uvm_reg objects.
      `uvm_error(get_name(),
                 $sformatf("Cannot predict wdata for read of %0s: it is not a jtag_dtm_base_reg.",
                           base_reg.get_name()))
      return 0;
    end

    return dtm_reg.get_wdata_for_read();
  endfunction

  function void bus2reg(uvm_sequence_item bus_item, ref uvm_reg_bus_op rw);
    jtag_item rsp;
    `DV_CHECK_NE_FATAL(bus_item, null)
    `downcast(rsp, bus_item)
    // Throw fatal error if a partial IR only or DR only transaction is captured.
    `DV_CHECK_GT_FATAL(rsp.ir_len, 0, $sformatf("No IR transation found in rsp: %0s",
                                                rsp.sprint(uvm_default_line_printer)))
    `DV_CHECK_GT_FATAL(rsp.dr_len, 0, $sformatf("No DR transation found in rsp: %0s",
                                                rsp.sprint(uvm_default_line_printer)))
    rw.addr = rsp.ir;
    if (rsp.bus_op == dv_utils_pkg::BusOpWrite) begin
      rw.kind = UVM_WRITE;
    end else begin
      rw.kind = UVM_READ;
      rw.data = rsp.dout;
    end
    // TODO: detect bad packet status.
    rw.status = UVM_IS_OK;
    `uvm_info(`gfn, $sformatf("bus2reg: %0s", rsp.sprint(uvm_default_line_printer)), UVM_HIGH)
  endfunction

endclass
