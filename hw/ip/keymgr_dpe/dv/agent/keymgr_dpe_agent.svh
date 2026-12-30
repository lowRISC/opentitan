// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// This agent is active in block-level simulation to drive the input side of the keymgr_dpe. For
// top-level simulation, it is passive and only monitors the interface.
class keymgr_dpe_agent extends dv_base_agent #(.CFG_T      (keymgr_dpe_agent_cfg),
                                               .DRIVER_T   (keymgr_dpe_driver),
                                               .SEQUENCER_T(keymgr_dpe_sequencer),
                                               .MONITOR_T  (keymgr_dpe_monitor));
  `uvm_component_utils(keymgr_dpe_agent)

  extern function new (string name, uvm_component parent);
  extern function void build_phase(uvm_phase phase);
endclass

function keymgr_dpe_agent::new (string name, uvm_component parent);
  super.new(name, parent);
endfunction

function void keymgr_dpe_agent::build_phase(uvm_phase phase);
  super.build_phase(phase);

  // The environment is responsible for setting the vif for this agent. If it hasn't done so, try
  // the config DB for the agent's scope, and fail if the vif isn't there.
  if (cfg.m_vif == null &&
      !uvm_config_db#(virtual keymgr_dpe_agent_if)::get(this, "", "vif", cfg.m_vif))
    `uvm_fatal(get_full_name(), "Failed to get vif from uvm_config_db")

  // Set the is_active bit inside the interface for block-level DV.
  cfg.m_vif.is_active = is_active;

  if (is_active) begin
    // Set the sequencer handle later used by keymgr_dpe_base_vseq.
    cfg.set_sequencer(sequencer);

    // The number of ROM digests used by Earlgrey and Darjeeling are different. This is set by the
    // environment in its build_phase. If not, then set it to default size.
    if (!(uvm_config_db#(int unsigned)::get(this, "", "max_rom_digests", cfg.num_rom_digests)))
      cfg.num_rom_digests = 1;
  end
endfunction
