// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class rram_ctrl_env_cfg extends cip_base_env_cfg #(.RAL_T(rram_ctrl_core_reg_block));
  `uvm_object_utils(rram_ctrl_env_cfg)

  // Clock and reset for the otp_ctrl interface, present at the DUT's clk_otp_i and
  // rst_otp_ni ports.
  virtual clk_rst_if otp_clk_rst_vif;

  // Config for an agent that acts as otp_ctrl and responds to key requests from rram_ctrl
  rand nvm_otp_key_agent_cfg m_key_agent_cfg;

  // Config for an agent that acts as otp_ctrl on the OTP macro interface
  otp_macro_agent_cfg m_otp_macro_agent_cfg;

  //////////////////////////////////////////////////////////////////////////////////////////////////
  // Configuration / helpers from the tb
  //
  // These values are set or constructed in the tb and passed to the environment through
  // uvm_config_db, retrieved in the environment's build_phase.

  // The number of words that can be held at once in wr_fifo
  int unsigned m_wr_fifo_depth;

  // The number of words that can be held at once in rd_fifo
  int unsigned m_rd_fifo_depth;

  // A backdoor utility for the data partition
  rram_ctrl_bkdr_util m_data_bkdr_util;

  // A backdoor utility for the info partition
  rram_ctrl_bkdr_util m_info_bkdr_util;

  // A backdoor utility for the OTP region of the data partition
  rram_ctrl_otp_bkdr_util m_otp_bkdr_util;

  //////////////////////////////////////////////////////////////////////////////////////////////////
  // Static values used by the environment

  // Name of the RAL model tied to the host interface (tl_host), which accesses the
  // RRAM data array.
  const string host_ral_name = "rram_ctrl_host_reg_block";
  // Name of the RAL model tied to the RRAM macro's primitive interface (tl_prim).
  const string prim_ral_name = "rram_macro_prim_reg_block";

  // Standard SV/UVM methods
  extern function new(string name="");

  // Configure whether the env_cfg is active (configuring the agents too)
  //
  // This extends the definition in dv_base_env_cfg.
  extern function void set_is_active(bit active);

  // Class specific methods
  extern function void initialize(bit inherit_ral_models = 1'b0);

endclass : rram_ctrl_env_cfg


function rram_ctrl_env_cfg::new(string name="");
  super.new(name);

  m_key_agent_cfg = nvm_otp_key_agent_cfg::type_id::create("m_key_agent_cfg");
  m_otp_macro_agent_cfg = otp_macro_agent_cfg::type_id::create("m_otp_macro_agent_cfg");
endfunction : new

function void rram_ctrl_env_cfg::set_is_active(bit active);
  super.set_is_active(active);
  m_key_agent_cfg.if_mode = active ? dv_utils_pkg::Device : dv_utils_pkg::Monitor;
  m_otp_macro_agent_cfg.if_mode = active ? dv_utils_pkg::Host : dv_utils_pkg::Monitor;
endfunction

function void rram_ctrl_env_cfg::initialize(bit inherit_ral_models = 1'b0);
  list_of_alerts = rram_ctrl_env_pkg::LIST_OF_ALERTS;

  ral_model_names[host_ral_name] = 1'b0;
  clk_freqs_mhz[host_ral_name] = clk_freq_mhz;
  ral_model_names[prim_ral_name] = 1'b0;
  clk_freqs_mhz[prim_ral_name] = clk_freq_mhz;

  super.initialize(inherit_ral_models);

  // Configure tl agents. Everything defaults to 1 outstanding request, except the
  // host interface (tl_host), which can tolerate up to 2 outstanding read requests.
  m_tl_agent_cfg.max_outstanding_req = 1;
  m_tl_agent_cfgs[prim_ral_name].max_outstanding_req = 1;
  m_tl_agent_cfgs[host_ral_name].max_outstanding_req = rram_ctrl_pkg::NumOutstandingRdReq;

  // Set num_interrupts
  begin
    uvm_reg rg = ral.get_reg_by_name("intr_state");
    if (rg != null) begin
      num_interrupts = ral.intr_state.get_n_used_bits();
      `DV_CHECK_EQ_FATAL(num_interrupts, rram_ctrl_env_pkg::NumRramCtrlIntr,
                          "num_interrupts does not match rram_ctrl_intr_e")
    end
  end
endfunction : initialize
