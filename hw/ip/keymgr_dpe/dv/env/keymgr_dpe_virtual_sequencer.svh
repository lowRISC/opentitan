// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

class keymgr_dpe_virtual_sequencer extends cip_base_virtual_sequencer #(
    .CFG_T(keymgr_dpe_env_cfg),
    .COV_T(keymgr_dpe_env_cov)
  );

  `uvm_component_utils(keymgr_dpe_virtual_sequencer)

  local keymgr_dpe_sequencer m_sqr;

  extern function new (string name, uvm_component parent);

  // Called by keymgr_dpe_base_test in its overridden configure_sequence() function to set the
  // handle of the sequencer.
  extern function void set_sequencer(keymgr_dpe_sequencer sqr);
  extern function keymgr_dpe_sequencer get_sequencer();
endclass

function keymgr_dpe_virtual_sequencer::new (string name, uvm_component parent);
  super.new(name, parent);
endfunction

function void keymgr_dpe_virtual_sequencer::set_sequencer(keymgr_dpe_sequencer sqr);
  if (sqr == null) `uvm_fatal("Null object", "sqr handle is null")

  m_sqr = sqr;
endfunction

function keymgr_dpe_sequencer keymgr_dpe_virtual_sequencer::get_sequencer();
  return m_sqr;
endfunction
