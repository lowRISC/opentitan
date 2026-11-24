// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
class mbx_virtual_sequencer extends cip_base_virtual_sequencer #(
    .CFG_T(mbx_env_cfg),
    .COV_T(mbx_env_cov)
  );

  tl_sequencer tl_sequencer_sram_h;

  `uvm_component_utils(mbx_virtual_sequencer)

  // Standard SV/UVM methods
  extern function new(string name, uvm_component parent);
endclass : mbx_virtual_sequencer


function mbx_virtual_sequencer::new(string name, uvm_component parent);
  super.new(name, parent);
endfunction : new
