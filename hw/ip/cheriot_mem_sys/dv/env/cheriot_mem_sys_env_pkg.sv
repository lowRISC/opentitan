// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// The cheriot_mem_sys UVM environment. Documents cited in comments are in hw/ip/cheriot_mem_sys/doc
// (theory_of_operation.md, programmers_guide.md, registers.md).
//
// The bench's one rule: prediction and checking use only what the agents' monitors see on the
// subsystem's ports. DUT-internal signals are used only for coverage, for debug prints
// (+cms_meta_trace) and in the fault-injection and mutation builds, which force them.
//
// Terms used throughout:
// - a capability is two 32-bit words in one 8-byte granule: W0 the lower word (its address), W1 the
//   upper word (permissions, bounds); the core writes it as W0 then W1;
// - a capability store to the NVM is not written but checked by the WTRC (write-to-read-and-compare
//   filter, theory_of_operation.md "WTRC"): W1 taken and its NVM read pending is the FSM state
//   CapW1, W1's tag being written is CapTagWr;
// - the meta SRAM holds the revocation bitmap and the tags (theory_of_operation.md "Meta SRAM
//   Address Map").

package cheriot_mem_sys_env_pkg;
  // dep packages
  import uvm_pkg::*;
  import top_pkg::*;
  import dv_utils_pkg::*;
  import dv_base_agent_pkg::*;
  import dv_lib_pkg::*;
  import tl_agent_pkg::*;
  import cip_base_pkg::*;
  import dv_base_reg_pkg::*;
  import csr_utils_pkg::*;
  import cheriot_mem_sys_regs_ral_pkg::*;
  import cheriot_mem_sys_core_agent_pkg::*;
  import mem_model_pkg::*;

  // macro includes
  `include "uvm_macros.svh"
  `include "dv_macros.svh"

  // parameters
  parameter uint   NUM_ALERTS = 2;
  parameter string LIST_OF_ALERTS[NUM_ALERTS] = {"fatal_fault", "recov_ctrl_update_err"};

  `include "cheriot_mem_sys_types.svh"

  // package sources
  `include "cheriot_mem_sys_run_state.sv"
  `include "cheriot_mem_sys_env_cfg.sv"
  `include "cheriot_mem_sys_negcheck_catcher.sv"
  `include "cheriot_mem_sys_cov_item.sv"
  `include "cheriot_mem_sys_env_cov.sv"
  `include "cheriot_mem_sys_exp_items.sv"
  `include "cheriot_mem_sys_mem_backdoor.sv"
  `include "cheriot_mem_sys_virtual_sequencer.sv"
  `include "cheriot_mem_sys_meta_monitor.sv"
  `include "cheriot_mem_sys_ref_model.sv"
  `include "cheriot_mem_sys_scoreboard.sv"
  `include "cheriot_mem_sys_feature_scoreboard.sv"
  `include "cheriot_mem_sys_env.sv"
  `include "cheriot_mem_sys_vseq_list.sv"

endpackage
