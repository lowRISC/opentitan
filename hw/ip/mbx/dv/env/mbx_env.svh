// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class mbx_env extends cip_base_env #(
    .CFG_T              (mbx_env_cfg),
    .COV_T              (mbx_env_cov),
    .VIRTUAL_SEQUENCER_T(mbx_virtual_sequencer),
    .SCOREBOARD_T       (mbx_scoreboard)
  );

  `uvm_component_utils(mbx_env)

  // TL Agent to model the Mailbox SRAM.
  tl_agent m_tl_agent_sram;

  // Passive agent that monitors DOE interrupts
  doe_intr_agent m_doe_intr_agent;

  // Standard SV/UVM methods
  extern function new(string name, uvm_component parent);
  extern function void build_phase(uvm_phase phase);
  extern function void connect_phase(uvm_phase phase);
endclass : mbx_env


function mbx_env::new(string name, uvm_component parent);
  super.new(name, parent);
endfunction : new

function void mbx_env::build_phase(uvm_phase phase);
  super.build_phase(phase);

  if (!uvm_config_db#(intr_vif)::get(this, "", "intr_soc_vif", cfg.intr_soc_vif) &&
      cfg.num_interrupts > 0) begin
    `uvm_fatal(get_full_name(), "failed to get intr_soc_vif from uvm_config_db")
  end
  if (!uvm_config_db#(virtual doe_intr_if)::get(this, "", "doe_intr_vif",
                                                cfg.m_doe_intr_agent_cfg.vif)) begin
    `uvm_fatal("no_vif", "Failed to get doe_intr_vif from uvm_config_db.")
  end

  // SRAM TL agent.
  m_tl_agent_sram = tl_agent::type_id::create("m_tl_agent_sram", this);
  uvm_config_db#(tl_agent_cfg)::set(this, "m_tl_agent_sram", "cfg", cfg.m_tl_agent_sram_cfg);

  cfg.m_tl_agent_sram_cfg.synchronise_ports = 1'b1;

  // DOE interrupt agent
  m_doe_intr_agent = doe_intr_agent::type_id::create("m_doe_intr_agent", this);
  uvm_config_db#(doe_intr_agent_cfg)::set(this, "m_doe_intr_agent", "cfg",
                                          cfg.m_doe_intr_agent_cfg);
endfunction : build_phase

function void mbx_env::connect_phase(uvm_phase phase);
  super.connect_phase(phase);

  virtual_sequencer.tl_sequencer_sram_h = m_tl_agent_sram.sequencer;

  // The predictor takes the traffic of the three TL-UL ports
  m_tl_agents[cfg.ral.get_type_name()].monitor.a_chan_port.connect(
      scoreboard.m_predictor.m_core_a_chan_imp);
  m_tl_agents[cfg.ral.get_type_name()].monitor.d_chan_port.connect(
      scoreboard.m_predictor.m_core_d_chan_imp);
  m_tl_agents[cfg.mbx_soc_ral_name].monitor.a_chan_port.connect(
      scoreboard.m_predictor.m_soc_a_chan_imp);
  m_tl_agents[cfg.mbx_soc_ral_name].monitor.d_chan_port.connect(
      scoreboard.m_predictor.m_soc_d_chan_imp);
  m_tl_agent_sram.monitor.a_chan_port.connect(scoreboard.m_predictor.m_sram_a_chan_imp);
  m_tl_agent_sram.monitor.d_chan_port.connect(scoreboard.m_predictor.m_sram_d_chan_imp);
  if (cfg.en_cov) begin
    scoreboard.m_predictor.m_reg_access_port.connect(cov.m_reg_access_imp);
  end

  m_doe_intr_agent.m_analysis_port.connect(scoreboard.m_doe_intr_imp);
endfunction : connect_phase
