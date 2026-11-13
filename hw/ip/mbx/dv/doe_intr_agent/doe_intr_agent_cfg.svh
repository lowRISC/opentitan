// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Configuration class for doe_intr_agent

class doe_intr_agent_cfg extends dv_base_agent_cfg;
  `uvm_object_utils(doe_intr_agent_cfg)

  virtual doe_intr_if vif;

  // Standard SV/UVM methods
  extern function new(string name = "");
endclass : doe_intr_agent_cfg


function doe_intr_agent_cfg::new(string name = "");
  super.new(name);

  // This agent only supports passive mode.
  if_mode = dv_utils_pkg::Monitor;
endfunction : new
