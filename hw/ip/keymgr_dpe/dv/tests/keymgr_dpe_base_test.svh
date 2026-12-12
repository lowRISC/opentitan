// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class keymgr_dpe_base_test extends cip_base_test #(
    .CFG_T(keymgr_dpe_env_cfg),
    .ENV_T(keymgr_dpe_env)
  );

  `uvm_component_utils(keymgr_dpe_base_test)

  extern function new (string name, uvm_component parent);
  extern virtual task run_phase(uvm_phase phase);
endclass

function keymgr_dpe_base_test::new (string name, uvm_component parent);
  super.new(name, parent);
endfunction

// the base class dv_base_test creates the following instances:
// keymgr_dpe_env_cfg: cfg
// keymgr_dpe_env:     env

// the base class also looks up UVM_TEST_SEQ plusarg to create and run that seq in
// the run_phase; as such, nothing more needs to be done

task keymgr_dpe_base_test::run_phase(uvm_phase phase);
  // keymgr requests entropy periodically, if seq is done, don't need to add any delay due to
  // activity from EDN interface which may prevent sim from finishing
  drain_time_ns = 0;

    // Run a sequence in m_kmac_agent and m_otbn_agent that will respond with to requests with
    // digests.
    //
    // This gets run in the background: it will run forever and we want to be able to finish the
    // test when the rest of run_phase completes.
    fork
      env.m_kmac_agent.run_device_seq();
      env.m_otbn_agent.run_device_seq();
    join_none

  super.run_phase(phase);
endtask
