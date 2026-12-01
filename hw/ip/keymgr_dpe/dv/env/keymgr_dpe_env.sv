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

  // Derive the child key by Key Derivation Function (KDF) in KMAC HW.
  kmac_app_device_agent m_kmac_agent;

  // Derive the child key by HMAC-based Key Derivation Function (HKDF) in OTBN firmware.
  kmac_app_device_agent m_otbn_agent;

  keymgr_dpe_agent      m_agent;

  extern function new(string name, uvm_component parent);
  extern function void build_phase(uvm_phase phase);
  extern function void connect_phase(uvm_phase phase);
endclass : keymgr_dpe_env

function keymgr_dpe_env::new (string name, uvm_component parent);
  super.new(name, parent);
endfunction

function void keymgr_dpe_env::build_phase(uvm_phase phase);
  super.build_phase(phase);

  m_kmac_agent = kmac_app_device_agent::type_id::create("m_kmac_agent", this);
  m_otbn_agent = kmac_app_device_agent::type_id::create("m_otbn_agent", this);
  m_agent      = keymgr_dpe_agent::type_id::create("m_agent", this);

  // Set the config objects created during build_phase of dv_base_test class.
  uvm_config_db#(kmac_app_agent_cfg)::set(this, "m_kmac_agent", "cfg", cfg.m_kmac_agent_cfg);
  uvm_config_db#(kmac_app_agent_cfg)::set(this, "m_otbn_agent", "cfg", cfg.m_otbn_agent_cfg);
  uvm_config_db#(keymgr_dpe_agent_cfg)::set(this, "m_agent", "cfg", cfg.m_agent_cfg);

  if (!uvm_config_db#(virtual keymgr_dpe_if)::get(this, "", "vif", cfg.m_agent_cfg.m_vif))
    `uvm_fatal(`gfn, "Failed to get VIF from uvm_config_db")

  // Set the is_active bit inside the interface for block-level DV.
  cfg.m_agent_cfg.m_vif.is_active = cfg.is_active;
endfunction

function void keymgr_dpe_env::connect_phase(uvm_phase phase);
  super.connect_phase(phase);

  // Connect the analysis port of KMAC and OTBN agents which will write the full transaction packet.
  m_kmac_agent.monitor.analysis_port.connect(scoreboard.m_kmac_txn_imp);
  m_otbn_agent.monitor.analysis_port.connect(scoreboard.m_otbn_txn_imp);

  // Connect the sideload_ports_ap which will write the HW keys stored in sideload targets.
  m_agent.monitor.m_sideload_ports_ap.connect(scoreboard.m_sideload_imp);
endfunction
