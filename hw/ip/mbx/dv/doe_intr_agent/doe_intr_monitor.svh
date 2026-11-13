// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

// Monitor that watches a doe_intr_if and reports configuration changes or changes in interrupt
// state.

class doe_intr_monitor extends dv_base_monitor #(.ITEM_T (uvm_sequence_item),
                                                 .CFG_T  (doe_intr_agent_cfg));
  `uvm_component_utils(doe_intr_monitor)

  // Standard SV/UVM methods
  extern function new(string name, uvm_component parent);
  extern virtual task run_phase(uvm_phase phase);

  // Class specific methods

  // Generate an initial config item ("the configuration after reset") and then an item after any
  // change in config. This task can be safely killed.
  //
  // If the enabled sign in the interface is 'x or 'z, it is interpreted is 0 in the items that are
  // generated, but changes to a signal (e.g. 'x to 0) trigger new items.
  extern local task collect_config();

  // Generate an initial status item ("the status after reset") and then an item after any change in
  // status. This task can be safely killed.
  //
  // If the intr signal in the interface is 'x or 'z, it is interpreted as zero in items generated,
  // but changes to the signal (e.g. 'x to 0) trigger new items.
  extern local task collect_status();
endclass : doe_intr_monitor


function doe_intr_monitor::new(string name, uvm_component parent);
  super.new(name, parent);
endfunction : new

task doe_intr_monitor::run_phase(uvm_phase phase);
  if (cfg.vif == null) `uvm_fatal("no_vif", "No virtual interface")

  fork
    super.run_phase(phase);
    forever begin
      wait(cfg.vif.rst_n);
      cfg.in_reset = 0;
      fork : isolation_fork begin
        fork
          wait(!cfg.vif.rst_n);
          collect_config();
          collect_status();
        join_any
        disable fork;
      end join : isolation_fork
      cfg.in_reset = 1;
    end
  join_none
endtask : run_phase

task doe_intr_monitor::collect_config();
  forever begin
    doe_intr_config_seq_item item = doe_intr_config_seq_item::type_id::create("item");
    item.m_enabled = cfg.vif.mon_cb.enabled;
    analysis_port.write(item);

    @(cfg.vif.mon_cb.enabled);
  end
endtask : collect_config

task doe_intr_monitor::collect_status();
  forever begin
    doe_intr_seq_item item = doe_intr_seq_item::type_id::create("item");
    item.m_state = cfg.vif.mon_cb.intr;
    analysis_port.write(item);

    @(cfg.vif.mon_cb.intr);
  end
endtask : collect_status
