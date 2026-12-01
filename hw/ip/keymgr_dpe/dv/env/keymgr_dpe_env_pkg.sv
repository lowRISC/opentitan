// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

package keymgr_dpe_env_pkg;
  // dep packages
  import uvm_pkg::*;
  import top_pkg::*;
  import dv_utils_pkg::*;
  import dv_lib_pkg::*;
  import tl_agent_pkg::*;
  import cip_base_pkg::*;
  import dv_base_reg_pkg::*;
  import csr_utils_pkg::*;
  import keymgr_dpe_ral_pkg::*;
  import kmac_app_agent_pkg::*;
  import keymgr_dpe_agent_pkg::*;
  import sec_cm_pkg::*;
  import keymgr_dpe_reg_pkg::NumSwBindingReg;
  import keymgr_dpe_reg_pkg::NumOutReg;
  import keymgr_dpe_pkg::*;

  // macro includes
  `include "uvm_macros.svh"
  `include "dv_macros.svh"

  `uvm_analysis_imp_decl(_kmac_txn)

  `uvm_analysis_imp_decl(_otbn_txn)

  `uvm_analysis_imp_decl(_sideload_ports)

  // Define default values for all blocklevel dv parameter
  `ifndef DEF_DV_BOOT_STAGES
   `define DEF_DV_BOOT_STAGES 4
  `endif
  `ifndef DEF_DV_DPE_NUM_SLOT
   `define DEF_DV_DPE_NUM_SLOT 4
  `endif
  `ifndef DEF_DV_NUM_ROM_DIGEST
   `define DEF_DV_NUM_ROM_DIGEST 1
  `endif

  // Avoid using defines throughout the DV code by introducing the following
  // parameters.
  parameter int DvBootStages = `DEF_DV_BOOT_STAGES;
  parameter int DvNumInstHwSlot = `DEF_DV_DPE_NUM_SLOT;
  parameter int DvNumRomDigestInputs = `DEF_DV_NUM_ROM_DIGEST;

  // Advance width calculation
  // When deriving from the UDS the following data are consumed (Not ordered):
  //   - Software binding
  //   - Revision seed
  //   - OTP device ID
  //   - LC keymgr diversification value
  //   - ROM digests
  //   - Creator seed (only if DvBootStages == 2)
  parameter int DvDpeAdvDataWidth = keymgr_dpe_pkg::SwBindingWidth +
      keymgr_dpe_pkg::SeedWidth + keymgr_dpe_pkg::SeedWidth * (DvBootStages == 2) +
      lc_ctrl_pkg::LcKeymgrDivWidth + keymgr_dpe_pkg::DeviceIdWidth +
      keymgr_dpe_pkg::SeedWidth * DvNumRomDigestInputs;

  localparam int DvNumInstHwSlotWidth = prim_util_pkg::vbits(DvNumInstHwSlot);
  typedef logic [DvNumInstHwSlotWidth-1:0] dv_keymgr_dpe_slot_idx_e;

  // parameters and types
  parameter uint NUM_ALERTS = 2;
  parameter string LIST_OF_ALERTS[NUM_ALERTS] = {"recov_operation_err", "fatal_fault_err"};
  parameter uint NUM_EDN = 1;
  parameter uint SW_OUTPUT_WORD_NUM = keymgr_dpe_reg_pkg::NumOutReg;
  parameter uint SW_OUTPUT_WIDTH = SW_OUTPUT_WORD_NUM * TL_DW;

  typedef virtual keymgr_dpe_if keymgr_dpe_vif;
  typedef bit [keymgr_dpe_pkg::Shares-1:0][keymgr_dpe_pkg::HwKeyWidth-1:0] hw_key_shares_t;
  typedef bit [keymgr_dpe_pkg::Shares-1:0][keymgr_dpe_pkg::InternalKeyWidth-1:0]
      internal_key_shares_t;
  typedef bit [keymgr_dpe_pkg::Shares-1:0][keymgr_dpe_pkg::WideHwKeyWidth-1:0]
      wide_hw_key_shares_t;
  typedef bit [keymgr_dpe_pkg::Shares-1:0][kmac_pkg::AppDigestW-1:0] kmac_digests_t;
  typedef enum {
    IntrOpDone,
    NumKeyMgrDpeIntr
  } keymgr_dpe_intr_e;

  typedef enum {
    Sealing,
    Attestation
  } keymgr_dpe_cdi_type_e;

  typedef enum {
    OtpRootKeyInvalid,
    OtpRootKeyValidLow,
    LcStateInvalid,
    OtpDevIdInvalid,
    RomDigestInvalid,
    RomDigestValidLow
  } keymgr_dpe_invalid_hw_input_type_e;

  typedef enum bit[1:0] {
    SideLoadNotAvail,
    SideLoadAvail,
    SideLoadClear
  } keymgr_dpe_sideload_status_e;

  typedef enum int {
    FaultOpNotOnehot,
    FaultOpNotConsistent,
    FaultOpNotExist,
    FaultKmacDoneError,
    FaultSideloadNotConsistent,
    FaultKeyIntgError
  } keymgr_dpe_fault_inject_type_e;

  typedef struct{
    dv_keymgr_dpe_slot_idx_e src_slot;
    dv_keymgr_dpe_slot_idx_e dst_slot;
  } keymgr_dpe_key_slot_t;

  parameter int unsigned MAX_NUM_SLOTS   = 8;
  parameter int unsigned NUM_HW_SLOTS    = 4;
  parameter int unsigned NUM_BOOT_STAGES = DpeBootStagesWidth;

  typedef enum bit [2:0] {
    ADVANCE,
    ERASE,
    GEN_SW_OUT,
    GEN_HW_OUT,
    DISABLE,
    LOAD_ROOT_KEY,
    LOAD_SECONDARY_ROOT_KEY
  } operations_e;

  typedef struct packed {
    bit                     sw_binding_only;
    bit [MAX_NUM_SLOTS-1:0] src_slot;
    bit [MAX_NUM_SLOTS-1:0] dst_slot;
    keymgr_dpe_key_dest_e   dst_sel;
    operations_e            op;
  } control_shadowed_t;

  typedef struct packed {
    keymgr_dpe_policy_t     slot_policy;
    keymgr_dpe_boot_stage_e boot_stage;
    bit                     valid;
  } metadata_high_t;

  typedef enum bit [1:0] {
    IDLE,
    WIP,
    DONE_SUCCESS,
    DONE_ERROR
  } op_status_e;

  typedef enum bit [1:0] {
    RESET,
    AVAILABLE,
    DISABLED,
    INVALID
  } working_state_e;

  typedef enum bit [prim_mubi_pkg::MuBi4Width-1:0] {
    KMAC = prim_mubi_pkg::MuBi4False,
    OTBN = prim_mubi_pkg::MuBi4True
  } kdf_engine_sel_t;

  string msg_id = "keymgr_dpe_env_pkg";
  // functions
  // exposed working states are StWorkDpeReset, StWorkDpeAvailable,
  //  StWorkDpeDisabled, StWorkDpeInvalid
  //  1st advance call brings state from StWorkDpeReset to StWorkDpeAvailable,
  //  where it will remain until a
  //  OpDpeDisable operation which then it will transition to OpDpeDisable state,
  //  or a fault transitions the fsm to StWorkDpeInvalid state
  //
  function automatic keymgr_dpe_pkg::keymgr_dpe_exposed_working_state_e get_next_state(
      keymgr_dpe_pkg::keymgr_dpe_exposed_working_state_e current_state,
      keymgr_dpe_pkg::keymgr_dpe_ops_e op
    );
    keymgr_dpe_pkg::keymgr_dpe_exposed_working_state_e next_state;
    case (current_state)
      keymgr_dpe_pkg::StWorkDpeReset: begin
        if (op == keymgr_dpe_pkg::OpDpeAdvance)
          next_state = keymgr_dpe_pkg::StWorkDpeAvailable;
        else
          next_state = current_state;
      end
      keymgr_dpe_pkg::StWorkDpeInvalid, keymgr_dpe_pkg::StWorkDpeDisabled: begin
          next_state = current_state;
      end
      keymgr_dpe_pkg::StWorkDpeAvailable: begin
        if (op == keymgr_dpe_pkg::OpDpeDisable)
          next_state = keymgr_dpe_pkg::StWorkDpeDisabled;
        else
          next_state = current_state;
      end
      default: begin
        `uvm_error("keymgr_dpe_env_pkg",
          $sformatf("unrecognized keymgr_dpe state %s", current_state.name))
      end
    endcase
    return next_state;
  endfunction

  // forward declaration
  // typedef class keymgr_dpe_scoreboard;
  // package sources
  `include "keymgr_dpe_env_cfg.sv"
  `include "keymgr_dpe_env_cov.sv"
  `include "keymgr_dpe_virtual_sequencer.sv"
  `include "keymgr_dpe_scoreboard.sv"
  `include "keymgr_dpe_env.sv"
  `include "keymgr_dpe_vseq_list.sv"

endpackage
