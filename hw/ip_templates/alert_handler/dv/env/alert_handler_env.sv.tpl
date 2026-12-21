// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class ${module_instance_name}_env extends cip_base_env #(
    .CFG_T              (${module_instance_name}_env_cfg),
    .COV_T              (${module_instance_name}_env_cov),
    .VIRTUAL_SEQUENCER_T(${module_instance_name}_virtual_sequencer),
    .SCOREBOARD_T       (${module_instance_name}_scoreboard)
  );
  `uvm_component_utils(${module_instance_name}_env)

  `uvm_component_new

  alert_agent alert_host_agent[];
  esc_agent   esc_device_agent[];

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);

    // build alert agents
    alert_host_agent                    = new[NUM_ALERTS];
    virtual_sequencer.alert_host_seqr_h = new[NUM_ALERTS];
    foreach (alert_host_agent[i]) begin
      string agent_name = $sformatf("alert_host_agent[%0d]", i);
      alert_host_agent[i] = alert_agent::type_id::create(agent_name, this);
      uvm_config_db#(alert_agent_cfg)::set(this, agent_name, "cfg", cfg.alert_host_cfg[i]);
      cfg.alert_host_cfg[i].en_cov = cfg.en_cov;
      cfg.alert_host_cfg[i].clk_freq_mhz = int'(cfg.clk_freq_mhz);
    end

    // build escalator agents
    esc_device_agent                    = new[NUM_ESCS];
    virtual_sequencer.esc_device_seqr_h = new[NUM_ESCS];
    foreach (esc_device_agent[i]) begin
      string agent_name = $sformatf("esc_device_agent[%0d]", i);
      esc_device_agent[i] = esc_agent::type_id::create(agent_name, this);
      uvm_config_db#(esc_agent_cfg)::set(this, agent_name, "cfg", cfg.esc_device_cfg[i]);
      cfg.esc_device_cfg[i].en_cov = cfg.en_cov;
    end

    // get vifs
    if (!uvm_config_db#(crashdump_vif)::get(this, "", "crashdump_vif", cfg.crashdump_vif)) begin
      `uvm_fatal(get_full_name(), "failed to get crashdump_vif from uvm_config_db")
    end
    if (!uvm_config_db#(${module_instance_name}_vif)::get(this, "", "${module_instance_name}_vif",
                                                cfg.${module_instance_name}_vif)) begin
      `uvm_fatal(`gfn, "failed to get ${module_instance_name}_vif from uvm_config_db")
    end
  endfunction

  function void connect_phase(uvm_phase phase);
    super.connect_phase(phase);
    if (cfg.get_en_scb_model()) begin
      foreach (alert_host_agent[i]) begin
        alert_host_agent[i].m_alert_port.connect(scoreboard.alert_fifo[i].analysis_export);
      end
      foreach (esc_device_agent[i]) begin
        esc_device_agent[i].m_esc_port.connect(scoreboard.esc_fifo[i].analysis_export);
      end
    end
    if (cfg.is_active) begin
      foreach (alert_host_agent[i]) begin
        if (alert_host_agent[i].get_is_active() == UVM_ACTIVE) begin
          virtual_sequencer.alert_host_seqr_h[i] = alert_host_agent[i].sequencer;
        end
      end
    end
    foreach (esc_device_agent[i]) begin
      if (esc_device_agent[i].get_is_active() == UVM_ACTIVE) begin
        virtual_sequencer.esc_device_seqr_h[i] = esc_device_agent[i].sequencer;
      end
    end
  endfunction

endclass
