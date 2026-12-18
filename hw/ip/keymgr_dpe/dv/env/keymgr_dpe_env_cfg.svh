// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class keymgr_dpe_env_cfg extends cip_base_env_cfg #(.RAL_T(keymgr_dpe_reg_block));

  `uvm_object_utils(keymgr_dpe_env_cfg)

  rand kmac_app_agent_cfg m_kmac_agent_cfg;
  rand kmac_app_agent_cfg m_otbn_agent_cfg;

  // Config object for keymgr_dpe_agent.
  keymgr_dpe_agent_cfg    m_agent_cfg;

  keymgr_dpe_scoreboard scb;
  // interface for input data from LC or OTP
  keymgr_dpe_vif keymgr_dpe_vif;

  // Interface that is bound into the keymgr_dpe_ctrl instance
  virtual keymgr_dpe_ctrl_if keymgr_dpe_ctrl_vif;

  extern function new(string name = "");
  extern virtual function void initialize(bit inherit_ral_models = 1'b0);
endclass

function keymgr_dpe_env_cfg::new(string name = "");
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

  // Declare the number of EDN instances connected with keymgr_dpe.
  num_edn = 1;
  super.initialize(inherit_ral_models);
  tl_intg_alert_fields[ral.fault_status.regfile_intg] = 1;
  shadow_update_err_status_fields[ral.err_code.invalid_shadow_update] = 1;
  shadow_storage_err_status_fields[ral.fault_status.shadow] = 1;

  // Create the agent config objects.
  m_kmac_agent_cfg = kmac_app_agent_cfg::type_id::create("m_kmac_agent_cfg");
  m_otbn_agent_cfg = kmac_app_agent_cfg::type_id::create("m_otbn_agent_cfg");

  // The KMAC and OTBN agents act as devices for keymgr_dpe.
  m_kmac_agent_cfg.if_mode = dv_utils_pkg::Device;
  m_otbn_agent_cfg.if_mode = dv_utils_pkg::Device;

  // keymgr_dpe requests entropy periodically, if seq is done, don't need to add any delay due to
  // activity from EDN interface.
  m_edn_pull_agent_cfgs[0].ok_to_end_delay_ns = 0;

  // set num_interrupts & num_alerts
  begin
    uvm_reg rg = ral.get_reg_by_name("intr_state");
    if (rg != null) begin
      num_interrupts = ral.intr_state.get_n_used_bits();
    end
  end

  // only support 1 outstanding TL item
  m_tl_agent_cfg.max_outstanding_req = 1;
endfunction
