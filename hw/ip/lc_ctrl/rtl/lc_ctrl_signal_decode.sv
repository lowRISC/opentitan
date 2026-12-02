// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Life cycle signal decoder and sender module.

`include "prim_assert.sv"

module lc_ctrl_signal_decode
  import lc_ctrl_pkg::*;
  import lc_ctrl_state_pkg::*;
#(
  // Random netlist constants
  // SCRAP, RAW, TEST_LOCKED*, INVALID
  parameter lc_keymgr_div_t RndCnstLcKeymgrDivInvalid      = LcKeymgrDivWidth'(0),
  // TEST_UNLOCKED*
  parameter lc_keymgr_div_t RndCnstLcKeymgrDivTestUnlocked = LcKeymgrDivWidth'(1),
  // DEV
  parameter lc_keymgr_div_t RndCnstLcKeymgrDivDev          = LcKeymgrDivWidth'(2),
  // PROD, PROD_END
  parameter lc_keymgr_div_t RndCnstLcKeymgrDivProduction   = LcKeymgrDivWidth'(3),
  // RMA
  parameter lc_keymgr_div_t RndCnstLcKeymgrDivRma          = LcKeymgrDivWidth'(4)
  ) (
  input                       clk_i,
  input                       rst_ni,
  // Life cycle state vector.
  input  logic                lc_state_valid_i,
  // Decoded state vector lanes.
  input  dec_lc_state_lanes_t dec_lc_state_lanes_i,
  // Main FSM state copy of each lane.
  input  fsm_state_lanes_t    fsm_state_lanes_i,
  input  lc_tx_t              secrets_valid_i,
  // Local life cycle signal
  output lc_tx_t              lc_raw_test_rma_o,
  // Life cycle broadcast outputs.
  output lc_tx_t              lc_init_done_o,
  output lc_tx_t              lc_dft_en_o,
  output lc_tx_t              lc_nvm_debug_en_o,
  output lc_tx_t              lc_hw_debug_clr_o,
  output lc_tx_t              lc_hw_debug_en_o,
  output lc_tx_t              lc_cpu_en_o,
  output lc_tx_t              lc_creator_seed_sw_rw_en_o,
  output lc_tx_t              lc_owner_seed_sw_rw_en_o,
  output lc_tx_t              lc_iso_part_sw_rd_en_o,
  output lc_tx_t              lc_iso_part_sw_wr_en_o,
  output lc_tx_t              lc_seed_hw_rd_en_o,
  output lc_tx_t              lc_rma_state_o,
  output lc_tx_t              lc_keymgr_en_o,
  output lc_tx_t              lc_escalate_en_o,
  // State group diversification value for keymgr
  output lc_keymgr_div_t      lc_keymgr_div_o
);

  //////////////////////////
  // Signal Decoder Logic //
  //////////////////////////

  // Each lane takes the state vector decoded by the corresponding lane and its FSM state copy,
  // both generated outside of this module. Lane 0 uses the valid signal directly, every other
  // lane an anchored copy.
  logic [DecLcStateNumLanes-1:0] lc_state_valid_lanes;
  assign lc_state_valid_lanes[0] = lc_state_valid_i;
  for (genvar i = 1; i < DecLcStateNumLanes; i++) begin : gen_lane_bufs
    prim_sec_anchor_buf u_prim_sec_anchor_buf_lc_state_valid (
      .in_i(lc_state_valid_i),
      .out_o(lc_state_valid_lanes[i])
    );
  end

  logic [TxWidth-1:0] lc_init_done_lanes, lc_raw_test_rma_lanes;
  logic [TxWidth-1:0] lc_dft_en_lanes, lc_nvm_debug_en_lanes, lc_hw_debug_clr_lanes;
  logic [TxWidth-1:0] lc_hw_debug_en_lanes, lc_cpu_en_lanes, lc_keymgr_en_lanes;
  logic [TxWidth-1:0] lc_escalate_en_lanes;
  logic [TxWidth-1:0] lc_creator_seed_sw_rw_en_lanes, lc_owner_seed_sw_rw_en_lanes;
  logic [TxWidth-1:0] lc_iso_part_sw_rd_en_lanes, lc_iso_part_sw_wr_en_lanes;
  logic [TxWidth-1:0] lc_seed_hw_rd_en_lanes, lc_rma_state_lanes;
  lc_keymgr_div_t lc_keymgr_div_lanes, lc_keymgr_div_q;

  for (genvar i = 0; i < DecLcStateNumLanes; i++) begin : gen_lanes
    dec_lc_state_e dec_lc_state;
    logic          lc_state_valid;
    fsm_state_e    fsm_state;
    assign dec_lc_state   = dec_lc_state_lanes_i[i];
    assign lc_state_valid = lc_state_valid_lanes[i];
    assign fsm_state      = fsm_state_lanes_i[i];

    logic [TxWidth-1:0] lc_init_done, lc_raw_test_rma;
    logic [TxWidth-1:0] lc_dft_en, lc_nvm_debug_en, lc_hw_debug_clr, lc_hw_debug_en, lc_cpu_en;
    logic [TxWidth-1:0] lc_keymgr_en, lc_escalate_en;
    logic [TxWidth-1:0] lc_creator_seed_sw_rw_en, lc_owner_seed_sw_rw_en, lc_iso_part_sw_rd_en;
    logic [TxWidth-1:0] lc_iso_part_sw_wr_en, lc_seed_hw_rd_en;
    logic [TxWidth-1:0] lc_rma_state;
    lc_keymgr_div_t lc_keymgr_div_d;

    always_comb begin : p_lc_signal_decode
      // Life cycle control signal defaults
      // This ensures that once lc_init_done has been set, it cannot go back to Off.
      lc_init_done             = lc_tx_or_hi(Off, lc_init_done_o);
      lc_raw_test_rma          = Off;
      lc_dft_en                = Off;
      lc_nvm_debug_en          = Off;
      lc_hw_debug_clr          = Off;
      lc_hw_debug_en           = Off;
      lc_cpu_en                = Off;
      lc_creator_seed_sw_rw_en = Off;
      lc_owner_seed_sw_rw_en   = Off;
      lc_iso_part_sw_rd_en     = Off;
      lc_iso_part_sw_wr_en     = Off;
      lc_seed_hw_rd_en         = Off;
      lc_rma_state             = Off;
      lc_keymgr_en             = Off;
      // This ensures that once escalation has been triggered, it cannot go back to Off.
      lc_escalate_en           = lc_tx_or_hi(Off, lc_escalate_en_o);
      // Set to invalid diversification value by default.
      lc_keymgr_div_d          = RndCnstLcKeymgrDivInvalid;

      unique case (fsm_state)
        ///////////////////////////////////////////////////////////////////
        // Don't broadcast anything in this state.
        ResetSt: ;
        ///////////////////////////////////////////////////////////////////
        // Broadcasting of most signals is only enabled during the following life cycle states.
        IdleSt,
        ClkMuxSt,
        CntIncrSt,
        CntProgSt,
        TransCheckSt,
        NvmRmaSt,
        TokenHashSt,
        TokenCheck0St,
        TokenCheck1St,
        TransProgSt: begin
          if (lc_state_valid) begin
            // After this, all life cycle controller broadcast signals are valid and based on the
            // OTP LC state.
            lc_init_done = On;
            unique case (dec_lc_state)
              ///////////////////////////////////////////////////////////////////
              // Only enable life cycle TAP register for OTP test mechanisms.
              DecLcStRaw,
              DecLcStTestLocked0,
              DecLcStTestLocked1,
              DecLcStTestLocked2,
              DecLcStTestLocked3,
              DecLcStTestLocked4,
              DecLcStTestLocked5,
              DecLcStTestLocked6: begin
                lc_raw_test_rma = On;
              end
              ///////////////////////////////////////////////////////////////////
              // Enable DFT and debug functionality, including the CPU in the
              // test unlocked states.
              DecLcStTestUnlocked0,
              DecLcStTestUnlocked1,
              DecLcStTestUnlocked2,
              DecLcStTestUnlocked3,
              DecLcStTestUnlocked4,
              DecLcStTestUnlocked5,
              DecLcStTestUnlocked6: begin
                lc_raw_test_rma      = On;
                lc_dft_en            = On;
                lc_nvm_debug_en      = On;
                lc_hw_debug_en       = On;
                lc_cpu_en            = On;
                lc_iso_part_sw_wr_en = On;
                lc_keymgr_div_d      = RndCnstLcKeymgrDivTestUnlocked;
              end
              ///////////////////////////////////////////////////////////////////
              // This is the last TEST_UNLOCKED state. The same feature set is enabled
              // as in the other TEST_UNLOCKED states above, except for NVM debug en,
              // which is disabled in this state.
              DecLcStTestUnlocked7: begin
                lc_raw_test_rma      = On;
                lc_dft_en            = On;
                lc_hw_debug_en       = On;
                lc_cpu_en            = On;
                lc_iso_part_sw_wr_en = On;
                lc_keymgr_div_d      = RndCnstLcKeymgrDivTestUnlocked;
              end
              ///////////////////////////////////////////////////////////////////
              // Enable production functions
              DecLcStProd,
              DecLcStProdEnd: begin
                lc_cpu_en              = On;
                lc_keymgr_en           = On;
                lc_owner_seed_sw_rw_en = On;
                lc_iso_part_sw_wr_en   = On;
                lc_iso_part_sw_rd_en   = On;
                lc_keymgr_div_d        = RndCnstLcKeymgrDivProduction;
                // Only allow provisioning if the device has not yet been personalized.
                // If secrets_valid_i is set to ON, we output OFF.
                // Note that we can convert ON to OFF with a bitwise inversion due to the encoding.
                lc_creator_seed_sw_rw_en = lc_tx_t'(~secrets_valid_i);
                // Only allow hardware to consume the seeds once personalized.
                // If secrets_valid_i is set to ON, we output ON.
                lc_seed_hw_rd_en = secrets_valid_i;
              end
              ///////////////////////////////////////////////////////////////////
              // Similar functions as PROD, with the following differences:
              // - hardware debug functionality (CPU TAP) is enabled,
              // - access to the isolated NVM partition is disabled.
              DecLcStDev: begin
                lc_hw_debug_en         = On;
                lc_cpu_en              = On;
                lc_keymgr_en           = On;
                lc_owner_seed_sw_rw_en = On;
                lc_iso_part_sw_wr_en   = On;
                lc_keymgr_div_d        = RndCnstLcKeymgrDivDev;
                // Only allow provisioning if the device has not yet been personalized.
                // If secrets_valid_i is set to ON, we output OFF.
                // Note that we can convert ON to OFF with a bitwise inversion due to the encoding.
                lc_creator_seed_sw_rw_en = lc_tx_t'(~secrets_valid_i);
                // Only allow hardware to consume the seeds once personalized.
                // If secrets_valid_i is set to ON, we output ON.
                lc_seed_hw_rd_en = secrets_valid_i;
              end
              ///////////////////////////////////////////////////////////////////
              // Enable all test and production functions.
              DecLcStRma: begin
                lc_raw_test_rma          = On;
                lc_dft_en                = On;
                lc_nvm_debug_en          = On;
                lc_hw_debug_en           = On;
                lc_cpu_en                = On;
                lc_keymgr_en             = On;
                lc_creator_seed_sw_rw_en = On;
                lc_owner_seed_sw_rw_en   = On;
                lc_iso_part_sw_wr_en     = On;
                lc_iso_part_sw_rd_en     = On;
                lc_seed_hw_rd_en         = On;
                lc_rma_state             = On;
                lc_keymgr_div_d          = RndCnstLcKeymgrDivRma;
              end
              ///////////////////////////////////////////////////////////////////
              // Invalid or scrapped life cycle state, make sure the escalation
              // signal is also asserted in this case.
              default: begin
                lc_escalate_en = On;
                lc_hw_debug_clr = On;
              end
            endcase // dec_lc_state
          end else begin
            lc_escalate_en = On;
            lc_hw_debug_clr = On;
          end
        end
        ///////////////////////////////////////////////////////////////////
        // Post-transition state. Behaves similarly to the virtual scrap
        // states below, with the exception that escalate_en is NOT asserted,
        // since that could trigger unwanted alerts / escalations and system resets.
        PostTransSt: begin
          // At this point, all life cycle controller broadcast signals are valid and based on the
          // OTP LC state
          lc_init_done = On;
          // Explicitly clear any flops holding the lc_hw_debug_en signal. Those flops would retain
          // their state if just the lc_hw_debug_en signal is switched off, in order to let debug
          // connections survive a reset of lc_ctrl.
          lc_hw_debug_clr = On;
        end
        ///////////////////////////////////////////////////////////////////
        // Virtual scrap states, make sure the escalation signal is
        // also asserted in this case.
        ScrapSt,
        EscalateSt,
        InvalidSt: begin
          // At this point, all life cycle controller broadcast signals are valid and based on the
          // OTP LC state.
          lc_init_done    = On;
          lc_escalate_en  = On;
          lc_hw_debug_clr = On;
        end
        default: begin
          lc_escalate_en = On;
          lc_hw_debug_clr = On;
        end
      endcase // fsm_state
    end

    for (genvar k = i; k < TxWidth; k += DecLcStateNumLanes) begin : gen_tx_bits
      assign lc_init_done_lanes[k]             = lc_init_done[k];
      assign lc_raw_test_rma_lanes[k]          = lc_raw_test_rma[k];
      assign lc_dft_en_lanes[k]                = lc_dft_en[k];
      assign lc_nvm_debug_en_lanes[k]          = lc_nvm_debug_en[k];
      assign lc_hw_debug_clr_lanes[k]          = lc_hw_debug_clr[k];
      assign lc_hw_debug_en_lanes[k]           = lc_hw_debug_en[k];
      assign lc_cpu_en_lanes[k]                = lc_cpu_en[k];
      assign lc_creator_seed_sw_rw_en_lanes[k] = lc_creator_seed_sw_rw_en[k];
      assign lc_owner_seed_sw_rw_en_lanes[k]   = lc_owner_seed_sw_rw_en[k];
      assign lc_iso_part_sw_rd_en_lanes[k]     = lc_iso_part_sw_rd_en[k];
      assign lc_iso_part_sw_wr_en_lanes[k]     = lc_iso_part_sw_wr_en[k];
      assign lc_seed_hw_rd_en_lanes[k]         = lc_seed_hw_rd_en[k];
      assign lc_rma_state_lanes[k]             = lc_rma_state[k];
      assign lc_keymgr_en_lanes[k]             = lc_keymgr_en[k];
      assign lc_escalate_en_lanes[k]           = lc_escalate_en[k];
    end
    for (genvar j = i; j < LcKeymgrDivWidth; j += DecLcStateNumLanes) begin : gen_keymgr_div_bits
      assign lc_keymgr_div_lanes[j] = lc_keymgr_div_d[j];
    end

    logic unused_lane_bits;
    assign unused_lane_bits = ^{lc_init_done, lc_raw_test_rma, lc_dft_en, lc_nvm_debug_en,
                                lc_hw_debug_clr, lc_hw_debug_en, lc_cpu_en, lc_keymgr_en,
                                lc_escalate_en, lc_creator_seed_sw_rw_en, lc_owner_seed_sw_rw_en,
                                lc_iso_part_sw_rd_en, lc_iso_part_sw_wr_en, lc_seed_hw_rd_en,
                                lc_rma_state, lc_keymgr_div_d};
  end

  /////////////////////////////////
  // Control signal output flops //
  /////////////////////////////////

  prim_lc_sender u_prim_lc_sender_init_done (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_tx_t'(lc_init_done_lanes)),
    .lc_en_o(lc_init_done_o)
  );
  prim_lc_sender u_prim_lc_sender_raw_test_rma (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_tx_t'(lc_raw_test_rma_lanes)),
    .lc_en_o(lc_raw_test_rma_o)
  );
  prim_lc_sender u_prim_lc_sender_dft_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_tx_t'(lc_dft_en_lanes)),
    .lc_en_o(lc_dft_en_o)
  );
  prim_lc_sender u_prim_lc_sender_nvm_debug_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_tx_t'(lc_nvm_debug_en_lanes)),
    .lc_en_o(lc_nvm_debug_en_o)
  );
  prim_lc_sender u_prim_lc_sender_hw_debug_clr (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_tx_t'(lc_hw_debug_clr_lanes)),
    .lc_en_o(lc_hw_debug_clr_o)
  );
  prim_lc_sender u_prim_lc_sender_hw_debug_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_tx_t'(lc_hw_debug_en_lanes)),
    .lc_en_o(lc_hw_debug_en_o)
  );
  prim_lc_sender u_prim_lc_sender_cpu_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_tx_t'(lc_cpu_en_lanes)),
    .lc_en_o(lc_cpu_en_o)
  );
  prim_lc_sender u_prim_lc_sender_creator_seed_sw_rw_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_tx_t'(lc_creator_seed_sw_rw_en_lanes)),
    .lc_en_o(lc_creator_seed_sw_rw_en_o)
  );
  prim_lc_sender u_prim_lc_sender_owner_seed_sw_rw_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_tx_t'(lc_owner_seed_sw_rw_en_lanes)),
    .lc_en_o(lc_owner_seed_sw_rw_en_o)
  );
  prim_lc_sender u_prim_lc_sender_iso_part_sw_rd_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_tx_t'(lc_iso_part_sw_rd_en_lanes)),
    .lc_en_o(lc_iso_part_sw_rd_en_o)
  );
  prim_lc_sender u_prim_lc_sender_iso_part_sw_wr_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_tx_t'(lc_iso_part_sw_wr_en_lanes)),
    .lc_en_o(lc_iso_part_sw_wr_en_o)
  );
  prim_lc_sender u_prim_lc_sender_seed_hw_rd_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_tx_t'(lc_seed_hw_rd_en_lanes)),
    .lc_en_o(lc_seed_hw_rd_en_o)
  );
  prim_lc_sender u_prim_lc_sender_rma_state (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_tx_t'(lc_rma_state_lanes)),
    .lc_en_o(lc_rma_state_o)
  );
  prim_lc_sender u_prim_lc_sender_keymgr_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_tx_t'(lc_keymgr_en_lanes)),
    .lc_en_o(lc_keymgr_en_o)
  );
  prim_lc_sender u_prim_lc_sender_escalate_en (
    .clk_i,
    .rst_ni,
    .lc_en_i(lc_tx_t'(lc_escalate_en_lanes)),
    .lc_en_o(lc_escalate_en_o)
  );

  assign lc_keymgr_div_o = lc_keymgr_div_q;

  prim_flop #(
    .Width(LcKeymgrDivWidth),
    .ResetValue(RndCnstLcKeymgrDivInvalid)
  ) u_prim_flop_keymgr_div (
    .clk_i  ( clk_i               ),
    .rst_ni ( rst_ni              ),
    .d_i    ( lc_keymgr_div_lanes ),
    .q_o    ( lc_keymgr_div_q     )
  );

  ////////////////
  // Assertions //
  ////////////////

  // Every lane must drive at least one bit of each output.
  `ASSERT_INIT(NumLanesValid_A, DecLcStateNumLanes inside {[2:TxWidth]})

  // Need to make sure that the random netlist constants are all unique.
  `ASSERT_INIT(LcKeymgrDivUnique0_A,
      !(RndCnstLcKeymgrDivInvalid inside {RndCnstLcKeymgrDivTestUnlocked,
                                          RndCnstLcKeymgrDivDev,
                                          RndCnstLcKeymgrDivRma,
                                          RndCnstLcKeymgrDivProduction}))
  `ASSERT_INIT(LcKeymgrDivUnique1_A,
      !(RndCnstLcKeymgrDivTestUnlocked inside {RndCnstLcKeymgrDivInvalid,
                                               RndCnstLcKeymgrDivDev,
                                               RndCnstLcKeymgrDivRma,
                                               RndCnstLcKeymgrDivProduction}))
  `ASSERT_INIT(LcKeymgrDivUnique2_A,
      !(RndCnstLcKeymgrDivDev inside {RndCnstLcKeymgrDivInvalid,
                                      RndCnstLcKeymgrDivTestUnlocked,
                                      RndCnstLcKeymgrDivRma,
                                      RndCnstLcKeymgrDivProduction}))
  `ASSERT_INIT(LcKeymgrDivUnique3_A,
      !(RndCnstLcKeymgrDivRma inside {RndCnstLcKeymgrDivInvalid,
                                      RndCnstLcKeymgrDivTestUnlocked,
                                      RndCnstLcKeymgrDivDev,
                                      RndCnstLcKeymgrDivProduction}))

  `ASSERT(SignalsAreOffWhenNotEnabled_A,
      !lc_state_valid_i
      |=>
      lc_tx_test_false_strict(lc_raw_test_rma_o) &&
      lc_tx_test_false_strict(lc_dft_en_o) &&
      lc_tx_test_false_strict(lc_nvm_debug_en_o) &&
      lc_tx_test_false_strict(lc_hw_debug_en_o) &&
      lc_tx_test_false_strict(lc_cpu_en_o) &&
      lc_tx_test_false_strict(lc_creator_seed_sw_rw_en_o) &&
      lc_tx_test_false_strict(lc_owner_seed_sw_rw_en_o) &&
      lc_tx_test_false_strict(lc_iso_part_sw_rd_en_o) &&
      lc_tx_test_false_strict(lc_iso_part_sw_wr_en_o) &&
      lc_tx_test_false_strict(lc_seed_hw_rd_en_o) &&
      lc_tx_test_false_strict(lc_rma_state_o) &&
      lc_tx_test_false_strict(lc_keymgr_en_o) &&
      lc_tx_test_false_strict(lc_dft_en_o) &&
      lc_keymgr_div_o == RndCnstLcKeymgrDivInvalid)


  `ASSERT(FsmInScrap_A,
      !(fsm_state_lanes_i[0] inside {ResetSt,
                                     TransProgSt,
                                     IdleSt,
                                     ClkMuxSt,
                                     CntIncrSt,
                                     CntProgSt,
                                     TransCheckSt,
                                     NvmRmaSt,
                                     TokenHashSt,
                                     TokenCheck0St,
                                     TokenCheck1St,
                                     PostTransSt})
      |=>
      lc_tx_test_true_strict(lc_escalate_en_o))

  `ASSERT(StateInScrap_A,
      lc_state_valid_i &&
      fsm_state_lanes_i[0] inside {IdleSt,
                                   ClkMuxSt,
                                   CntIncrSt,
                                   CntProgSt,
                                   TransCheckSt,
                                   NvmRmaSt,
                                   TokenHashSt,
                                   TokenCheck0St,
                                   TokenCheck1St} &&
      !(dec_lc_state_lanes_i[0] inside {DecLcStRaw,
                                        DecLcStTestUnlocked0,
                                        DecLcStTestUnlocked1,
                                        DecLcStTestUnlocked2,
                                        DecLcStTestUnlocked3,
                                        DecLcStTestUnlocked4,
                                        DecLcStTestUnlocked5,
                                        DecLcStTestUnlocked6,
                                        DecLcStTestUnlocked7,
                                        DecLcStTestLocked0,
                                        DecLcStTestLocked1,
                                        DecLcStTestLocked2,
                                        DecLcStTestLocked3,
                                        DecLcStTestLocked4,
                                        DecLcStTestLocked5,
                                        DecLcStTestLocked6,
                                        DecLcStDev,
                                        DecLcStProd,
                                        DecLcStProdEnd,
                                        DecLcStRma})
      |=>
      lc_tx_test_true_strict(lc_escalate_en_o))

endmodule : lc_ctrl_signal_decode
