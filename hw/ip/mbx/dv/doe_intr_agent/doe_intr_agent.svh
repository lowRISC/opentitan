// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class doe_intr_agent extends dv_base_agent #(.CFG_T     (doe_intr_agent_cfg),
                                             .MONITOR_T (doe_intr_monitor));
  `uvm_component_utils(doe_intr_agent)

  // An analysis port that broadcasts monitored items from the interface
  uvm_analysis_port #(uvm_sequence_item) m_analysis_port;

  // Standard SV/UVM methods
  extern function new(string name, uvm_component parent);
  extern function void build_phase(uvm_phase phase);
  extern function void connect_phase(uvm_phase phase);
endclass : doe_intr_agent


function doe_intr_agent::new(string name, uvm_component parent);
  super.new(name, parent);
endfunction : new

function void doe_intr_agent::build_phase(uvm_phase phase);
  super.build_phase(phase);

  m_analysis_port = new("m_analysis_port", this);

  // If cfg.vif isn't already supplied, look up a vif interface handle in the config db.
  if (cfg.vif == null &&
      !uvm_config_db#(virtual doe_intr_if)::get(this, "", "vif", cfg.vif)) begin
    `uvm_fatal("no_vif", "Failed to get vif from from uvm_config_db")
  end

  // Make sure we aren't configured to be active: that wouldn't make sense for this agent.
  if (get_is_active() == UVM_ACTIVE) begin
    `uvm_fatal("passive_agent", "This agent cannot be active.")
  end
endfunction : build_phase

function void doe_intr_agent::connect_phase(uvm_phase phase);
  super.connect_phase(phase);
  monitor.analysis_port.connect(m_analysis_port);
endfunction : connect_phase
