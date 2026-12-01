// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class keymgr_dpe_env_cfg extends cip_base_env_cfg #(.RAL_T(keymgr_dpe_reg_block));

  `uvm_object_utils(keymgr_dpe_env_cfg)

  rand kmac_app_agent_cfg m_kmac_agent_cfg;
  rand kmac_app_agent_cfg m_otbn_agent_cfg;
  keymgr_dpe_agent_cfg    m_agent_cfg;

  extern function new (string name="");
  extern virtual function void initialize(bit inherit_ral_models = 1'b0);
endclass : keymgr_dpe_env_cfg

function keymgr_dpe_env_cfg::new (string name="");
  super.new(name);

  // Create the config objects
  m_kmac_agent_cfg = new("m_kmac_agent_cfg");
  m_otbn_agent_cfg = new("m_otbn_agent_cfg");
  m_agent_cfg      = new("m_agent_cfg");
endfunction

function void keymgr_dpe_env_cfg::initialize(bit inherit_ral_models = 1'b0);
  list_of_alerts = keymgr_dpe_env_pkg::LIST_OF_ALERTS;
  tl_intg_alert_name = "fatal_fault_err";
  sec_cm_alert_name  = tl_intg_alert_name;

  // Declare number of EDN instances connected with keymgr_dpe.
  num_edn = 1;
  m_kmac_agent_cfg.if_mode = dv_utils_pkg::Device;
  m_otbn_agent_cfg.if_mode = dv_utils_pkg::Device;
  $display("if_mode : %0s", m_kmac_agent_cfg.if_mode.name());

  super.initialize(inherit_ral_models);

  // Only support 1 outstanding TL item
  m_tl_agent_cfg.max_outstanding_req = 1;
endfunction
