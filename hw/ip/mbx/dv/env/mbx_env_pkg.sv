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

  // What the predictor expects of one read of a register or of a window on a register interface
  typedef struct {
    tl_seq_item                item;    // The read as the monitor saw it
    uvm_reg                    csr;     // The register read, or null for a window
    string                     name;    // The name of the register or window
    logic [top_pkg::TL_DW-1:0] d_data;  // The read data, with x on the bits that are not checked
  } mbx_read_exp_t;

  // What the predictor expects of one access of the mailbox to the SRAM: the address and DWORD of a
  // write, or the address of a read
  typedef struct {
    tl_seq_item   item;         // The access as the monitor saw it
    tl_channels_e channel;      // The channel of the item
    bit           valid;        // The mailbox may make this access
    mbx_addr_t    addr;         // The address of the access
    mbx_dword_t   data;         // The DWORD of a write
    // The range that the address must fall in, the Inbox for a write and the Outbox for a read
    mbx_addr_t    range_base;
    mbx_addr_t    range_limit;
  } mbx_sram_exp_t;

  // A register access that the predictor took, a write on the A channel or a read on the D channel,
  // with what it did to the transfer and, for an INTR_TEST write, INTR_STATE as the write left it
  typedef struct {
    tl_seq_item          item;        // The access as the monitor saw it
    uvm_reg              csr;         // The register accessed
    bit                  presented;   // The write set SOC_CONTROL.GO and presented a request
    bit [MbxCoreError:0] intr_state;  // INTR_STATE with every event of the clock edge
  } mbx_reg_access_t;

  // functions

  // package sources
  `include "mbx_env_cfg.svh"
  `include "mbx_env_cov.svh"
  `include "mbx_virtual_sequencer.svh"
  `include "mbx_predictor.svh"
  `include "mbx_scoreboard.svh"
  `include "mbx_env.svh"
  `include "mbx_vseq_list.svh"

endpackage : mbx_env_pkg
