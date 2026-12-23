// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class keymgr_dpe_env extends cip_base_env #(
    .CFG_T              (keymgr_dpe_env_cfg),
    .COV_T              (keymgr_dpe_env_cov),
    .VIRTUAL_SEQUENCER_T(keymgr_dpe_virtual_sequencer),
    .SCOREBOARD_T       (keymgr_dpe_scoreboard)
  );
  `uvm_component_utils(keymgr_dpe_env)

  // Agent modelling the KMAC HW, which derives the child key using a Key Derivation Function
  // (KDF) when keymgr_dpe sends it a request.
  kmac_app_device_agent m_kmac_agent;

  // Agent modelling the OTBN, which derives the child key using an HMAC-based Key Derivation
  // Function (HKDF) in firmware. OTBN uses the KMAC req/rsp protocol to talk to keymgr_dpe, so
  // the same agent type is reused.
  kmac_app_device_agent m_otbn_agent;

  // Drive the HW inputs and monitor them along with sideload output keys.
  keymgr_dpe_agent      m_agent;

  extern function new(string name, uvm_component parent);
  extern function void build_phase(uvm_phase phase);
  extern function void connect_phase(uvm_phase phase);
endclass

function keymgr_dpe_env::new(string name, uvm_component parent);
  super.new(name, parent);
endfunction

function void keymgr_dpe_env::build_phase(uvm_phase phase);
  super.build_phase(phase);

  // Create the agents.
  m_kmac_agent = kmac_app_device_agent::type_id::create("m_kmac_agent", this);
  m_otbn_agent = kmac_app_device_agent::type_id::create("m_otbn_agent", this);
  m_agent      = keymgr_dpe_agent::type_id::create("m_agent", this);

  if (!uvm_config_db#(keymgr_dpe_vif)::get(this, "", "keymgr_dpe_vif", cfg.keymgr_dpe_vif)) begin
    `uvm_fatal(`gfn, "failed to get keymgr_dpe_vif from uvm_config_db")
  end
  cfg.scb = scoreboard;
  if (!uvm_config_db#(virtual keymgr_dpe_ctrl_if)::get(this, "", "keymgr_dpe_ctrl_vif",
                                                       cfg.keymgr_dpe_ctrl_vif)) begin
    `uvm_fatal(get_full_name(), "Could not get keymgr_dpe_ctrl_vif from uvm_config_db.")
  end

  // Enable coverage collection.
  cfg.m_kmac_agent_cfg.en_cov = cfg.en_cov;
  cfg.m_otbn_agent_cfg.en_cov = cfg.en_cov;

  // Set the config objects for the agents directly. Their config objects are constructed in the
  // keymgr_dpe_env_cfg::new() call.
  m_kmac_agent.cfg = cfg.m_kmac_agent_cfg;
  m_otbn_agent.cfg = cfg.m_otbn_agent_cfg;
  m_agent.cfg      = cfg.m_agent_cfg;

  // For vertical reuse, the interfaces that carry the request/response ports should live in the
  // top-level wrapper interface (keymgr_dpe_if). tb.sv sets only keymgr_dpe_if in the config DB;
  // the environment retrieves it and assigns the vif handle of each agent from it. This makes it
  // easy to instantiate the environment at chip-level and reuse the block-level scoreboard.
  //
  // Set the interface handle for the agents.
  cfg.m_kmac_agent_cfg.vif = cfg.keymgr_dpe_vif.u_kmac_app_if;
  cfg.m_otbn_agent_cfg.vif = cfg.keymgr_dpe_vif.u_otbn_app_if;
  cfg.m_agent_cfg.m_vif    = cfg.keymgr_dpe_vif.u_agent_if;

  // Set the maximum number of ROM digests for the agent.
  uvm_config_db#(int unsigned)::set(this, "m_agent", "max_rom_digests", NUM_ROM_DIGESTS);
endfunction

function void keymgr_dpe_env::connect_phase(uvm_phase phase);
  super.connect_phase(phase);
  m_kmac_agent.monitor.m_req_packet_analysis_port.connect(scoreboard.m_kmac_req_imp);
  m_kmac_agent.monitor.analysis_port.connect(scoreboard.m_kmac_txn_imp);
endfunction
