// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

package mbx_env_pkg;
  // dep packages
  import uvm_pkg::*;
  import top_pkg::*;
  import dv_utils_pkg::*;
  import dv_lib_pkg::*;
  import dv_base_reg_pkg::*;
  import prim_mubi_pkg::*;
  import mbx_core_ral_pkg::*;
  import mbx_soc_ral_pkg::*;
  import tl_agent_pkg::*;
  import cip_base_pkg::*;
  import dv_base_reg_pkg::*;
  import csr_utils_pkg::*;
  import mem_model_pkg::*;

  import doe_intr_agent_pkg::doe_intr_agent_cfg;
  import doe_intr_agent_pkg::doe_intr_seq_item;
  import doe_intr_agent_pkg::doe_intr_config_seq_item;
  import doe_intr_agent_pkg::doe_intr_agent;

  // macro includes
  `include "uvm_macros.svh"
  `include "dv_macros.svh"

  // parameters
  parameter int unsigned NUM_ALERTS = 2;
  parameter string LIST_OF_ALERTS[NUM_ALERTS] = {"fatal_fault", "recov_fault"};

  parameter int unsigned MBX_DV_DW_SIZE_BYTES = 4;
  parameter int unsigned MBX_DV_MAX_DW = 1024;

  // Addresses used by the mailbox DUT.
  typedef bit [top_pkg::TL_AW-1:0] mbx_addr_t;
  // Mailbox specification is in terms of 32-bit DWORDs.
  typedef bit [31:0] mbx_dword_t;

  `include "mbx_seq_item.svh"


  typedef int unsigned uint_t;
  typedef enum bit {
    READ = 0,
    WRITE = 1
  } reg_op_e;
  typedef enum {
    MbxCoreReady,
    MbxCoreAbort,
    MbxCoreError
  } mbx_core_intr_e;
  typedef enum {
    MbxSocDOE
  } mbx_soc_intr_e;

  // functions

  // package sources
  `include "mbx_env_cfg.svh"
  `include "mbx_env_cov.svh"
  `include "mbx_virtual_sequencer.svh"
  `include "mbx_scoreboard.svh"
  `include "mbx_env.svh"
  `include "mbx_vseq_list.svh"

endpackage : mbx_env_pkg
