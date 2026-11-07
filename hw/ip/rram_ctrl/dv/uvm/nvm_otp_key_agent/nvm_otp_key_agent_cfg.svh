// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Configuration class for nvm_otp_key_agent

class nvm_otp_key_agent_cfg extends dv_base_agent_cfg;
  `uvm_object_utils(nvm_otp_key_agent_cfg)

  virtual nvm_otp_key_if m_vif;

  extern function new(string name="");
endclass

function nvm_otp_key_agent_cfg::new(string name="");
  super.new(name);

  // By default, this agent is active and acting in Device mode (responding to key requests)
  if_mode = dv_utils_pkg::Device;
endfunction
