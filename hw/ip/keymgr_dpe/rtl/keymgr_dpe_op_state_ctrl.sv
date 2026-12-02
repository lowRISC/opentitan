// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Key manager operation state control
//

`include "prim_assert.sv"

module keymgr_dpe_op_state_ctrl
  import keymgr_dpe_pkg::*;
  import keymgr_dpe_reg_pkg::*;
(
  input clk_i,
  input rst_ni,

  input adv_req_i,
  input gen_req_i,
  input erase_req_i,
  input dis_req_i,
  input load_req_i,
  input load_secondary_req_i,

  // `op_ack_o` signals to the top module that the requested operation is completed
  output logic op_ack_o,
  output logic op_busy_o,
  // `op_update_o` signals to the keygmr slot MUX that destination slot needs to be updated
  output logic op_update_o,

  input logic kmac_done_i,
  input logic erase_done_i,
  output logic adv_en_o,
  output logic gen_en_o,
  output logic erase_en_o,

  output logic op_fsm_err_o

);

  // Encoding generated at commit dab51fc10c using Python 3.12.13 with:
  // $ ./util/design/sparse-fsm-encode.py --language=sv \
  //     --seed 1155716906 --distance 5 --states 5 --bits 9
  //
  // Hamming distance histogram:
  //
  //  0: --
  //  1: --
  //  2: --
  //  3: --
  //  4: --
  //  5: |||||||||||||||||||| (60.00%)
  //  6: ||||||||||||| (40.00%)
  //  7: --
  //  8: --
  //  9: --
  //
  // Minimum Hamming distance: 5
  // Maximum Hamming distance: 6
  // Minimum Hamming weight: 3
  // Maximum Hamming weight: 5
  //
  localparam int OpStateWidth = 9;
  typedef enum logic [OpStateWidth-1:0] {
    StIdle = 9'b011001110,
    StAdv = 9'b010010011,
    StGen = 9'b101011001,
    StErase = 9'b110100000,
    StSingleCycle = 9'b000101101
  } state_e;

  state_e state_q, state_d;
  `PRIM_FLOP_SPARSE_FSM(u_state_regs, state_d, state_q, state_e, StIdle)

  logic gen_en;
  assign gen_en_o = gen_en & gen_req_i;

  always_comb begin
    state_d = state_q;
    op_update_o = 1'b0;
    op_ack_o = 1'b0;
    op_busy_o = 1'b0;

    // output to kmac interface
    adv_en_o = 1'b0;

    gen_en = 1'b0;
    erase_en_o = 1'b0;
    op_fsm_err_o = 1'b0;

    unique case (state_q)
      StIdle: begin
        unique case (1'b1)
          adv_req_i: state_d = StAdv;
          gen_req_i: state_d = StGen;
          erase_req_i: state_d = StErase;
          dis_req_i,
          load_req_i,
          load_secondary_req_i: state_d = StSingleCycle;
          default: ;
        endcase
      end

      // Disabling and loading root key happen in a single clock cycle in keymgr slot
      // MUX of ctrl, therefore:
      // `op_update_o` signal is used as input to MUX (so that MUX is activated to update the slot)
      // `op_ack_o` signal is used to communicate successful completion of command
      StSingleCycle: begin
        op_ack_o = 1'b1;
        op_update_o = 1'b1;
        state_d = StIdle;
      end

      // Advance operation
      StAdv: begin
        adv_en_o = 1'b1;
        op_busy_o = 1'b1;

        if (kmac_done_i) begin
          op_ack_o = 1'b1;
          op_update_o = 1'b1;
          state_d = StIdle;
        end
      end

      // Key generation operation
      StGen: begin
        gen_en = 1'b1;
        op_busy_o = 1'b1;

        if (kmac_done_i) begin
          op_ack_o = 1'b1;
          state_d = StIdle;
        end
      end

      // Erase operation
      StErase: begin
        erase_en_o = 1'b1;
        op_busy_o = 1'b1;
        op_update_o = 1'b1;

        if (erase_done_i) begin
          op_ack_o = 1'b1;
          state_d = StIdle;
        end
      end

      // error state
      default: begin
        // allow completion of transaction
        op_ack_o = 1'b1;
        op_fsm_err_o = 1'b1;
        op_busy_o = 1'b1;
      end

    endcase // unique case (adv_state_q)
  end


endmodule // keymgr_dpe_op_state_ctrl
