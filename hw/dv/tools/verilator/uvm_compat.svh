// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Compiled before UVM 2020, in Verilator builds only.

// A UVM 1.2 macro the DV library uses that UVM 2020 dropped.
`ifndef m_uvm_get_type_name_func
`define m_uvm_get_type_name_func(T) \
   const static string type_name = `"T`"; \
   virtual function string get_type_name (); return type_name; endfunction
`endif

// UVM_REGEX_NO_DPI makes uvm_re_match() match globs, as the DV library expects, but the command
// line processor of UVM 2020 calls these functions with or without it.
import "DPI-C" function chandle uvm_re_comp(string re, bit deglob);
import "DPI-C" function int uvm_re_exec(chandle rexp, string str);
import "DPI-C" function void uvm_re_free(chandle rexp);
