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
  import sec_cm_pkg::*;
  import keymgr_dpe_reg_pkg::NumSwBindingReg;
  import keymgr_dpe_pkg::InternalKeyWidth;
  import keymgr_dpe_pkg::HwKeyWidth;
  import keymgr_dpe_pkg::WideHwKeyWidth;
  import keymgr_dpe_pkg::SeedWidth;
  import keymgr_dpe_pkg::SwBindingWidth;
  import keymgr_dpe_agent_pkg::*;

  // macro includes
  `include "uvm_macros.svh"
  `include "dv_macros.svh"

  // The number of boot stages, ROM digests and HW slots are different for both Earlgrey and
  // Darjeeling tops. They are supplied by their respective keymge_dpe_*_sim_cfg.hjson. If not, used
  // the default ones define below.
  `ifndef NUM_BOOT_STAGES
   `define NUM_BOOT_STAGES 4
  `endif
  `ifndef NUM_HW_SLOTS
   `define NUM_HW_SLOTS 4
  `endif
  `ifndef NUM_ROM_DIGESTS
   `define NUM_ROM_DIGESTS 1
  `endif

  // Avoid using defines throughout the DV code by introducing the following
  // parameters.
  parameter int NUM_BOOT_STAGES = `NUM_BOOT_STAGES;
  parameter int NUM_HW_SLOTS = `NUM_HW_SLOTS;
  parameter int NUM_ROM_DIGESTS = `NUM_ROM_DIGESTS;

  // Advance width calculation
  // When deriving from the UDS the following data are consumed (Not ordered):
  //   - Software binding
  //   - Revision seed
  //   - OTP device ID
  //   - LC keymgr diversification value
  //   - ROM digests
  //   - Creator seed (only if NUM_BOOT_STAGES == 2)
  parameter int DvDpeAdvDataWidth = keymgr_dpe_pkg::SwBindingWidth +
      keymgr_dpe_pkg::SeedWidth + keymgr_dpe_pkg::SeedWidth * (NUM_BOOT_STAGES == 2) +
      lc_ctrl_pkg::LcKeymgrDivWidth + keymgr_dpe_pkg::DeviceIdWidth +
      keymgr_dpe_pkg::SeedWidth * NUM_ROM_DIGESTS;

  localparam int DvNumInstHwSlotWidth = prim_util_pkg::vbits(NUM_HW_SLOTS);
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
  typedef class keymgr_dpe_scoreboard;
  // package sources
  `include "keymgr_dpe_env_cfg.svh"
  `include "keymgr_dpe_env_cov.svh"
  `include "keymgr_dpe_virtual_sequencer.svh"
  `include "keymgr_dpe_scoreboard.svh"
  `include "keymgr_dpe_env.svh"
  `include "keymgr_dpe_vseq_list.svh"

endpackage
