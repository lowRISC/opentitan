// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// A single section of address space where a particular region is the highest priority region that
// is enabled.

class resolved_region extends uvm_object;
  `uvm_object_utils(resolved_region)

  // The first address in the resolved region
  uvm_reg_addr_t m_start_addr;

  // The first address after this resolved region (if the region covers address 0..0xff, the end
  // address will be 0x100)
  uvm_reg_addr_t m_end_addr;

  // The index of the enabled region to which this range of addresses maps.
  int unsigned   m_region;

  extern function new(string name="");
  extern virtual function void do_print(uvm_printer printer);
endclass

function resolved_region::new(string name="");
  super.new(name);
endfunction

function void resolved_region::do_print(uvm_printer printer);
  super.do_print(printer);

  printer.print_field_int("m_start_addr", m_start_addr, $bits(uvm_reg_addr_t), UVM_HEX);
  printer.print_field_int("m_end_addr", m_end_addr, $bits(uvm_reg_addr_t), UVM_HEX);
  printer.print_field_int("m_region", m_region, 32, UVM_DEC);
endfunction
