// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

package doe_intr_agent_pkg;
  import uvm_pkg::*;

  import dv_base_agent_pkg::dv_base_agent;
  import dv_base_agent_pkg::dv_base_agent_cfg;
  import dv_base_agent_pkg::dv_base_monitor;

  `include "uvm_macros.svh"
  `include "dv_macros.svh"

  `include "doe_intr_agent_cfg.svh"
  `include "doe_intr_config_seq_item.svh"
  `include "doe_intr_seq_item.svh"
  `include "doe_intr_monitor.svh"
  `include "doe_intr_agent.svh"
endpackage : doe_intr_agent_pkg
