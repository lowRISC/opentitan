// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// interface for input data from OTP

`ifndef LC_CTRL_FSM_PATH
`define LC_CTRL_FSM_PATH tb.dut.u_lc_ctrl_fsm
`endif

interface lc_ctrl_if #(
  parameter int NumRmaAckSigs = lc_ctrl_dv_utils_pkg::NUM_RMA_ACK_SIGS
) (
  input clk,
  input rst_n
);

  import uvm_pkg::*;
  import lc_ctrl_pkg::*;
  import lc_ctrl_reg_pkg::*;
  import lc_ctrl_state_pkg::*;
  import otp_ctrl_pkg::*;

  `include "uvm_macros.svh"

  logic tdo_oe;
  otp_lc_data_t otp_i;
  otp_device_id_t otp_device_id_i = 0;
  otp_device_id_t otp_manuf_state_i = 0;
  lc_token_t hashed_token;
  prim_mubi_pkg::mubi4_t scanmode_i = prim_mubi_pkg::MuBi4False;
  logic scan_rst_ni = 1;
  lc_tx_t lc_init_done_o;
  lc_tx_t lc_dft_en_o;
  lc_tx_t lc_nvm_debug_en_o;
  lc_tx_t lc_raw_test_rma_o;
  lc_tx_t lc_hw_debug_en_o;
  lc_tx_t lc_hw_debug_clr_o;
  lc_tx_t lc_cpu_en_o;
  lc_tx_t lc_creator_seed_sw_rw_en_o;
  lc_tx_t lc_owner_seed_sw_rw_en_o;
  lc_tx_t lc_iso_part_sw_rd_en_o;
  lc_tx_t lc_iso_part_sw_wr_en_o;
  lc_tx_t lc_seed_hw_rd_en_o;
  lc_tx_t lc_rma_state_o;
  lc_tx_t lc_keymgr_en_o;
  lc_tx_t lc_escalate_en_o;
  lc_tx_t lc_check_byp_en_o;

  lc_tx_t clk_byp_req_o;
  lc_tx_t clk_byp_ack_i;
  lc_tx_t nvm_rma_req_o;
  lc_tx_t [NumRmaAckSigs-1:0] nvm_rma_ack_i;

  lc_keymgr_div_t keymgr_div_o;
  lc_nvm_rma_seed_t nvm_rma_seed_o;

  // OTP test signals
  logic [CsrOtpTestCtrlWidth-1:0] otp_vendor_test_ctrl_o;
  logic [CsrOtpTestStatusWidth-1:0] otp_vendor_test_status_i;

  logic strap_en_override_o;

  event lc_fsm_state_backdoor_write_ev;
  event lc_fsm_state_backdoor_read_ev;
  event kmac_fsm_state_backdoor_write_ev;
  event kmac_fsm_state_backdoor_read_ev;
  event state_backdoor_write_ev;
  event state_backdoor_read_ev;
  event count_backdoor_write_ev;
  event count_backdoor_read_ev;


  //
  // Whitebox signals - these come from within the RTL
  //

  // Decoded mutex claim signal for JTAG and TL
  logic mutex_claim_jtag;
  logic mutex_claim_tl;

  // FSM state
  lc_ctrl_pkg::fsm_state_e lc_ctrl_fsm_state;
  // Token mux control
  bit [TokenIdxWidth-1:0] token_idx0;
  bit [TokenIdxWidth-1:0] token_idx1;
  // Token Mux data
  lc_token_t hashed_token_i;
  lc_token_t hashed_token_mux;
  bit token_hash_ack_i;


  // Debug signals
  lc_ctrl_env_pkg::lc_ctrl_err_inj_t err_inj;
  lc_ctrl_env_pkg::lc_ctrl_test_phase_e test_phase;
  bit [79:0][7:0] test_sequence_typename;

  task automatic init(lc_state_e                        lc_state = LcStRaw,
                      lc_cnt_e                          lc_cnt = LcCnt0,
                      lc_tx_t                           clk_byp_ack = Off,
                      lc_tx_t [NumRmaAckSigs-1:0]       nvm_rma_ack = {NumRmaAckSigs{Off}},
                      logic                             otp_partition_err = 0,
                      otp_device_id_t                   otp_device_id = 0,
                      logic                             otp_lc_data_i_valid = 1,
                      otp_device_id_t                   otp_manuf_state = 0,
                      logic [CsrOtpTestStatusWidth-1:0] otp_vendor_test_status = 0,
                      lc_tx_t                           otp_secrets_valid = Off,
                      lc_tx_t                           otp_test_tokens_valid = On,
                      lc_tx_t                           otp_rma_token_valid = On);
    otp_i.valid             = otp_lc_data_i_valid;
    otp_i.error             = otp_partition_err;
    otp_i.state             = lc_state;
    otp_i.count             = lc_cnt;
    otp_i.test_unlock_token = lc_ctrl_env_pkg::get_random_token();
    otp_i.test_exit_token   = lc_ctrl_env_pkg::get_random_token();
    otp_i.rma_token         = lc_ctrl_env_pkg::get_random_token();
    otp_i.secrets_valid     = otp_secrets_valid;
    otp_i.test_tokens_valid = otp_test_tokens_valid;
    otp_i.rma_token_valid   = otp_rma_token_valid;


    clk_byp_ack_i           = clk_byp_ack;
    nvm_rma_ack_i           = nvm_rma_ack;

    // Make sure we get a transition
    fork
      begin
        @(posedge clk);
        otp_device_id_i          = otp_device_id;
        otp_manuf_state_i        = otp_manuf_state;
        otp_vendor_test_status_i = otp_vendor_test_status;
      end
    join_none

  endtask

  task automatic set_clk_byp_ack(lc_tx_t val);
    clk_byp_ack_i = val;
  endtask

  // Set the channels of nvm_rma_ack_i to val.
  //
  // To allow a bit more staggering between the different channels than we already get from CDC, the
  // caller may pass nonzero values in wait_lens (which defaults to all zero). The task will then
  // wait the given number of clock cycles before updating the respective channel.
  task automatic set_nvm_rma_ack(lc_tx_t val, int delay_lens[NumRmaAckSigs] = '{default: 0});
    fork begin : isolation_fork
      for (int i = 0; i < NumRmaAckSigs; i++) begin
        automatic int ii = i;
        fork begin
          repeat (delay_lens[ii]) @(posedge clk);
          nvm_rma_ack_i[ii] = val;
        end
        join_none
      end
      // Wait for each of the signals to be updated
      wait fork;
    end join

    // Check that we have correctly waited for all the channels to update
    `DV_CHECK_FATAL(nvm_rma_ack_i == {NumRmaAckSigs{val}}, , "lc_ctrl_if")
  endtask

  function automatic void clear_static_signals();
    otp_device_id_i = 0;
    otp_manuf_state_i = 0;
    otp_vendor_test_status_i = 0;
  endfunction

  function automatic void set_test_sequence_typename(string name);
    test_sequence_typename = name;
  endfunction

  function static void force_token_idx(input int idx, input logic [TokenIdxWidth-1:0] val);
    case (idx)
      0: force `LC_CTRL_FSM_PATH.token_idx0 = val;
      1: force `LC_CTRL_FSM_PATH.token_idx1 = val;
      default: begin
        `uvm_fatal($sformatf("%m"), $sformatf("force_token_idx: index %0d out of range", idx))
      end
    endcase
  endfunction

  function static void release_token_idx(input int idx);
    case (idx)
      0: release `LC_CTRL_FSM_PATH.token_idx0;
      1: release `LC_CTRL_FSM_PATH.token_idx1;
      default: begin
        `uvm_fatal($sformatf("%m"), $sformatf("release_token_idx: index %0d out of range", idx))
      end
    endcase
  endfunction

  function static void force_hashed_token(input int idx, input lc_token_t val);
    case (idx)
      0: force `LC_CTRL_FSM_PATH.hashed_token_i = val;
      1: force `LC_CTRL_FSM_PATH.hashed_token_mux = val;
      default: begin
        `uvm_fatal($sformatf("%m"), $sformatf("force_hashed_token: index %0d out of range", idx))
      end
    endcase
  endfunction

  function static void release_hashed_token(input int idx);
    case (idx)
      0: release `LC_CTRL_FSM_PATH.hashed_token_i;
      1: release `LC_CTRL_FSM_PATH.hashed_token_mux;
      default: begin
        `uvm_fatal($sformatf("%m"), $sformatf("release_hashed_token: index %0d out of range", idx))
      end
    endcase
  endfunction

  `ASSERT(StrapEnHigh_A, strap_en_override_o |=> strap_en_override_o, clk, !rst_n)

  `ASSERT(NvmRmaSeedStable_A
        , ((nvm_rma_req_o == On) |=> $stable(nvm_rma_seed_o))
        , clk, !rst_n)
  `COVER(NvmRmaReq_C, (nvm_rma_req_o == On), clk, !rst_n)

  // Single-bit versions of the lc_tx_t outputs. An invalid encoding counts as Off for the enables
  // and lc_init_done_o, and as On for lc_escalate_en_o and lc_hw_debug_clr_o.
  logic init_done, escalate_en, hw_debug_clr, hw_debug_en, any_en;
  assign init_done    = lc_tx_test_true_strict(lc_init_done_o);
  assign escalate_en  = lc_tx_test_true_loose(lc_escalate_en_o);
  assign hw_debug_clr = lc_tx_test_true_loose(lc_hw_debug_clr_o);
  assign hw_debug_en  = lc_tx_test_true_strict(lc_hw_debug_en_o);
  assign any_en       = hw_debug_en ||
                        lc_tx_test_true_strict(lc_raw_test_rma_o) ||
                        lc_tx_test_true_strict(lc_dft_en_o) ||
                        lc_tx_test_true_strict(lc_nvm_debug_en_o) ||
                        lc_tx_test_true_strict(lc_cpu_en_o) ||
                        lc_tx_test_true_strict(lc_creator_seed_sw_rw_en_o) ||
                        lc_tx_test_true_strict(lc_owner_seed_sw_rw_en_o) ||
                        lc_tx_test_true_strict(lc_iso_part_sw_rd_en_o) ||
                        lc_tx_test_true_strict(lc_iso_part_sw_wr_en_o) ||
                        lc_tx_test_true_strict(lc_seed_hw_rd_en_o) ||
                        lc_tx_test_true_strict(lc_rma_state_o) ||
                        lc_tx_test_true_strict(lc_keymgr_en_o);

  // Set once hw_debug_clr has been seen since the last reset
  logic hw_debug_clr_seen;
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) hw_debug_clr_seen <= 1'b0;
    else if (hw_debug_clr) hw_debug_clr_seen <= 1'b1;
  end

  `ASSERT(HwDebugClrSticky_A, hw_debug_clr |=> hw_debug_clr, clk, !rst_n)
  `ASSERT(HwDebugClrOnEsc_A, escalate_en |-> hw_debug_clr, clk, !rst_n)
  `ASSERT(HwDebugClrMeansAllOff_A, hw_debug_clr |-> !any_en, clk, !rst_n)
  `ASSERT(HwDebugEnOffAfterClr_A, hw_debug_clr_seen |-> !hw_debug_en, clk, !rst_n)
  `ASSERT(HwDebugOffBeforeInit_A, !init_done |-> !hw_debug_en && !hw_debug_clr, clk, !rst_n)
  `COVER(HwDebugEnOnBeforeClr_C, hw_debug_en ##1 hw_debug_clr, clk, !rst_n)
endinterface

`undef LC_CTRL_FSM_PATH
