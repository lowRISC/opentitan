// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class nvm_otp_key_agent extends dv_base_agent #(.CFG_T      (nvm_otp_key_agent_cfg),
                                                .DRIVER_T   (nvm_otp_key_driver),
                                                .SEQUENCER_T(nvm_otp_key_sequencer),
                                                .MONITOR_T  (nvm_otp_key_monitor));
  `uvm_component_utils(nvm_otp_key_agent)

  extern function new(string name, uvm_component parent);
  extern function void build_phase(uvm_phase phase);
  extern function void connect_phase(uvm_phase phase);

  // A task that runs the standard nvm_otp_key_seq to respond to key requests
  //
  // This sequence never completes.
  extern task run_device_seq();
endclass

function nvm_otp_key_agent::new(string name, uvm_component parent);
  super.new(name, parent);
endfunction

function void nvm_otp_key_agent::build_phase(uvm_phase phase);
  super.build_phase(phase);

  // If cfg.m_vif isn't already supplied, look up a vif interface handle in the config db.
  if (cfg.m_vif == null &&
      !uvm_config_db#(virtual nvm_otp_key_if)::get(this, "", "vif", cfg.m_vif)) begin
    `uvm_fatal("no_vif", "Failed to get vif from uvm_config_db")
  end

  // This agent either designed to be active in an rram_ctrl testbench (where if_mode is Device) or
  // to be passively monitoring in a higher-level testbench. It doesn't support sending key
  // requests.
  if (cfg.if_mode == dv_utils_pkg::Host) begin
    `uvm_fatal("unsupported_mode", "This agent cannot send key requests.")
  end

  // Set the mode of the interface (since we're now in control of it) to cfg.if_mode.
  cfg.m_vif.if_mode = cfg.if_mode;
endfunction

function void nvm_otp_key_agent::connect_phase(uvm_phase phase);
  super.connect_phase(phase);
  if (cfg.get_is_active() && cfg.has_driver) begin
    driver.m_req_port.connect(sequencer.m_req_fifo.analysis_export);
  end
endfunction

task nvm_otp_key_agent::run_device_seq();
  nvm_otp_key_seq seq = nvm_otp_key_seq::type_id::create("seq");

  if (cfg.if_mode != dv_utils_pkg::Device) begin
    `uvm_fatal("passive_seq",
               $sformatf("Cannot start device sequence: the agent has if_mode %0s.",
                         cfg.if_mode.name()))
  end

  if (!seq.randomize()) begin
    `uvm_fatal("failed_rand", "Failed to randomize device sequence")
  end

  seq.start(sequencer);
endtask
