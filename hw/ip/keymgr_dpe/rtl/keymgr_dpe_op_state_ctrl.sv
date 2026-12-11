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
  // `op_update_o` signals to the keymgr slot MUX that destination slot needs to be updated
  output logic op_update_o,

  input logic adv_erase_req_i,
  input logic kmac_digest_valid_i,
  input logic kmac_done_i,
  input logic erase_done_i,
  output logic adv_en_o,
  output logic gen_en_o,
  output logic erase_en_o,
  output logic wait_for_digest_o,
  output logic write_digest_o,
  output logic verify_slot_o,
  output logic stall_digest_o,
  output logic freeze_metadata_o,

  output logic op_fsm_err_o

);

  // Encoding generated at commit 2a66840482 using Python 3.12.13 with:
  // $ ./util/design/sparse-fsm-encode.py --language=sv \
  //     --seed 1155716906 --distance 5 --states 9 --bits 10
  //
  // Hamming distance histogram:
  //
  //  0: --
  //  1: --
  //  2: --
  //  3: --
  //  4: --
  //  5: |||||||||||||||||||| (50.00%)
  //  6: ||||||||||||||||| (44.44%)
  //  7: || (5.56%)
  //  8: --
  //  9: --
  // 10: --
  //
  // Minimum Hamming distance: 5
  // Maximum Hamming distance: 7
  // Minimum Hamming weight: 2
  // Maximum Hamming weight: 7
  //
  localparam int StateWidth = 10;
  typedef enum logic [StateWidth-1:0] {
    StIdle = 10'b1110111000,
    StAdvWaitOnKdf = 10'b1111010011,
    StAdvEraseSlot = 10'b1100101111,
    StAdvStore = 10'b0000010100,
    StAdvVerifySlot = 10'b0111001100,
    StGenWaitOnKdf = 10'b0101100010,
    StGenVerifyKdfDigest = 10'b0001111001,
    StErase = 10'b0010001011,
    StSingleCycle = 10'b1011100101
  } state_e;

  state_e state_q, state_d;
  `PRIM_FLOP_SPARSE_FSM(u_state_regs, state_d, state_q, state_e, StIdle)

  // Signals all states in which the digest is stalled at the KDF interface (not acknowledged)
  assign stall_digest_o    = state_q inside {StAdvWaitOnKdf, StAdvEraseSlot, StAdvStore,
                                             StGenWaitOnKdf};
  // Signals all states in which the metadata copy is frozen while the underlying slot
  // may change
  assign freeze_metadata_o = state_q inside {StAdvEraseSlot, StAdvStore, StAdvVerifySlot};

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

    wait_for_digest_o = 1'b0;
    write_digest_o = 1'b0;
    verify_slot_o = 1'b0;

    op_fsm_err_o = 1'b0;

    unique case (state_q)
      StIdle: begin
        unique case (1'b1)
          adv_req_i: state_d = StAdvWaitOnKdf;
          gen_req_i: state_d = StGenWaitOnKdf;
          erase_req_i: state_d = StErase;
          dis_req_i,
          load_req_i,
          load_secondary_req_i: state_d = StSingleCycle;
          default: ;
        endcase
        // Immediately release the key to the kmac
        wait_for_digest_o = adv_req_i | gen_req_i;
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
      StAdvWaitOnKdf: begin
        adv_en_o = 1'b1;
        op_busy_o = 1'b1;
        // Indicate that the applied key on the kdf sideload interface
        // must be held stable.
        wait_for_digest_o = 1'b1;
        // If an in-place update is requested (retain_parent == 0) then we need to erase
        // the parent key first.
        if (kmac_digest_valid_i) begin
          if (adv_erase_req_i) begin
            state_d = StAdvEraseSlot;
          end else begin
            state_d = StAdvStore;
          end
        end else if (kmac_done_i) begin
          // The kmac interface signals done without a digest only on an error
          op_ack_o = 1'b1;
          state_d = StIdle;
        end
      end

      // Erase the parent with randomness before the child is stored into the same slot.
      // SEC_CM: SLOT.KEY.SCA
      StAdvEraseSlot: begin
        adv_en_o = 1'b1;
        op_busy_o = 1'b1;
        // slots are modified by erasing the old context
        op_update_o = 1'b1;
        erase_en_o = 1'b1;

        if (erase_done_i) begin
          state_d = StAdvStore;
        end
      end

      StAdvStore: begin
        adv_en_o = 1'b1;
        op_busy_o = 1'b1;
        // slots are modified by storing the new digest
        op_update_o = 1'b1;
        write_digest_o = kmac_digest_valid_i;

        // StAdvStore is a single cycle state and continues unconditionally.
        state_d = StAdvVerifySlot;
      end

      StAdvVerifySlot: begin
        adv_en_o = 1'b1;
        op_busy_o = 1'b1;
        op_ack_o = 1'b1;

        verify_slot_o = 1'b1;

        // StAdvVerifySlot is a single cycle state and continues unconditionally.
        state_d = StIdle;
      end

      // Key generation operation
      StGenWaitOnKdf: begin
        gen_en = 1'b1;
        op_busy_o = 1'b1;
        // Indicate that the applied key on the kdf sideload interface
        // must be held stable.
        wait_for_digest_o = 1'b1;
        // wait until the digest arrives
        if (kmac_digest_valid_i) begin
          state_d = StGenVerifyKdfDigest;
        end else if (kmac_done_i) begin
          // The kmac interface signals done without a digest only on an error
          op_ack_o = 1'b1;
          state_d = StIdle;
        end
      end

      // Verify the kmac digest for all-ones / all-zero shares.
      StGenVerifyKdfDigest: begin
        gen_en = 1'b1;
        op_busy_o = 1'b1;
        op_ack_o = 1'b1;

        // StGenVerifyKdfDigest is a single cycle state and continues unconditionally.
        state_d = StIdle;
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

    endcase
  end


endmodule // keymgr_dpe_op_state_ctrl
