// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Life cycle state decoder. This is a purely combinational module.

`include "prim_assert.sv"

module lc_ctrl_state_decode
  import lc_ctrl_pkg::*;
  import lc_ctrl_state_pkg::*;
(
  // Life cycle state vector.
  input  logic                lc_state_valid_i,
  input  lc_state_e           lc_state_i,
  input  lc_cnt_e             lc_cnt_i,
  input  lc_tx_t              secrets_valid_i,
  // Main FSM state copy of each lane.
  input  fsm_state_lanes_t    fsm_state_lanes_i,
  // Decoded state vector.
  output ext_dec_lc_state_t   dec_lc_state_o,
  // Decoded state vector of each lane.
  output dec_lc_state_lanes_t dec_lc_state_lanes_o,
  output dec_lc_id_state_e    dec_lc_id_state_o,
  output dec_lc_cnt_t         dec_lc_cnt_o,
  output logic [5:0]          state_invalid_error_o
);

  //////////////////////////
  // Signal Decoder Logic //
  //////////////////////////

  // The state vector is decoded by independent lanes, see `DecLcStateNumLanes` in lc_ctrl_pkg.
  // Lane 0 uses the state vector directly, every other lane an anchored copy. The FSM state copies
  // of the lanes are generated in `lc_ctrl_fsm`.
  lc_state_e [DecLcStateNumLanes-1:0] lc_state_lanes;
  assign lc_state_lanes[0] = lc_state_i;
  for (genvar i = 1; i < DecLcStateNumLanes; i++) begin : gen_lane_bufs
    logic [$bits(lc_state_e)-1:0] lc_state_buf;
    prim_sec_anchor_buf #(
      .Width($bits(lc_state_e))
    ) u_prim_sec_anchor_buf_lc_state (
      .in_i(lc_state_i),
      .out_o(lc_state_buf)
    );
    assign lc_state_lanes[i] = lc_state_e'(lc_state_buf);
  end

  // Maps the main FSM state and the decoded state vector to the internal representation.
  function automatic dec_lc_state_e decode_lc_state(fsm_state_e fsm_state,
                                                    dec_lc_state_e lc_state_vec);
    dec_lc_state_e dec_state = DecLcStInvalid;
    unique case (fsm_state)
      // Don't decode anything in ResetSt
      ResetSt: ;
      // These are temporary, terminal states that are not encoded
      // in the persistent LC state vector from OTP, hence we decode them first.
      EscalateSt:  dec_state = DecLcStEscalate;
      PostTransSt: dec_state = DecLcStPostTrans;
      InvalidSt:   dec_state = DecLcStInvalid;
      ScrapSt:     dec_state = DecLcStScrap;
      // Otherwise use the continuously decoded state vector, which is DecLcStInvalid if the
      // state vector is not valid.
      default:     dec_state = lc_state_vec;
    endcase // fsm_state
    return dec_state;
  endfunction : decode_lc_state

  // SEC_CM: STATE.CONFIG.SPARSE
  // The decoded life cycle state uses a redundant representation that is used internally
  // and in the CSR node. Replica k is driven by lane k % DecLcStateNumLanes, such that the
  // replicas disagree if a single lane is faulted.
  ext_dec_lc_state_t dec_lc_state;
  dec_lc_state_lanes_t dec_lc_state_vec;
  for (genvar i = 0; i < DecLcStateNumLanes; i++) begin : gen_lanes
    assign dec_lc_state_vec[i] = lc_state_match_to_dec(lc_state_match(lc_state_lanes[i]));

    dec_lc_state_e dec_lc_state_lane;
    assign dec_lc_state_lane = decode_lc_state(fsm_state_lanes_i[i], dec_lc_state_vec[i]);

    for (genvar k = i; k < DecLcStateNumRep; k += DecLcStateNumLanes) begin : gen_reps
      assign dec_lc_state[k] = dec_lc_state_lane;
    end
  end

  // The per-lane decoded state vectors are also consumed by `lc_ctrl_signal_decode`.
  assign dec_lc_state_lanes_o = dec_lc_state_vec;

  logic [$bits(ext_dec_lc_state_t)-1:0] dec_lc_state_buf;
  prim_sec_anchor_buf #(
    .Width($bits(ext_dec_lc_state_t))
  ) u_prim_sec_anchor_buf (
    .in_i(dec_lc_state),
    .out_o(dec_lc_state_buf)
  );

  // This cast is needed so that VCS does not throw warnings.
  for (genvar k = 0; k < DecLcStateNumRep; k++) begin : gen_enum_casts
    assign dec_lc_state_o[k] = dec_lc_state_e'(dec_lc_state_buf[k*DecLcStateWidth +:
                                                                DecLcStateWidth]);
  end
  // The decoder logic below decodes the life cycle state vector and counter
  // into a format that can be exposed in the CSRs. If the state is invalid,
  // this will be flagged as well.

  always_comb begin : p_lc_state_decode
    // Decoded state defaults
    dec_lc_cnt_o          = {DecLcCountWidth{1'b1}};
    dec_lc_id_state_o     = DecLcIdInvalid;
    state_invalid_error_o = '0;

    unique case (fsm_state_lanes_i[0])
      // Don't decode anything in ResetSt
      ResetSt: ;
      // These are temporary, terminal states that are not encoded
      // in the persistent LC state vector from OTP, hence we decode them first.
      EscalateSt,
      PostTransSt,
      InvalidSt,
      ScrapSt: ;
      // Otherwise check and decode the life cycle state continuously.
      default: begin
        // Note that we require that the valid signal from OTP is
        // asserted at all times except when the LC controller is in ResetSt.
        // This will trigger an invalid_state_error when the OTP partition
        // is corrupt and moved into an error state, where the valid bit is
        // deasserted.
        state_invalid_error_o[0] = ~lc_state_valid_i;

        // The life cycle state vector itself is decoded separately by each lane above.
        // SEC_CM: MANUF.STATE.BKGN_CHK
        for (int i = 0; i < DecLcStateNumLanes; i++) begin
          if (dec_lc_state_vec[i] == DecLcStInvalid ||
              dec_lc_state_vec[i] != dec_lc_state_vec[0]) begin
            state_invalid_error_o[1] = 1'b1;
          end
        end

        unique case (lc_cnt_i)
          LcCnt0:   dec_lc_cnt_o = 5'd0;
          LcCnt1:   dec_lc_cnt_o = 5'd1;
          LcCnt2:   dec_lc_cnt_o = 5'd2;
          LcCnt3:   dec_lc_cnt_o = 5'd3;
          LcCnt4:   dec_lc_cnt_o = 5'd4;
          LcCnt5:   dec_lc_cnt_o = 5'd5;
          LcCnt6:   dec_lc_cnt_o = 5'd6;
          LcCnt7:   dec_lc_cnt_o = 5'd7;
          LcCnt8:   dec_lc_cnt_o = 5'd8;
          LcCnt9:   dec_lc_cnt_o = 5'd9;
          LcCnt10:  dec_lc_cnt_o = 5'd10;
          LcCnt11:  dec_lc_cnt_o = 5'd11;
          LcCnt12:  dec_lc_cnt_o = 5'd12;
          LcCnt13:  dec_lc_cnt_o = 5'd13;
          LcCnt14:  dec_lc_cnt_o = 5'd14;
          LcCnt15:  dec_lc_cnt_o = 5'd15;
          LcCnt16:  dec_lc_cnt_o = 5'd16;
          LcCnt17:  dec_lc_cnt_o = 5'd17;
          LcCnt18:  dec_lc_cnt_o = 5'd18;
          LcCnt19:  dec_lc_cnt_o = 5'd19;
          LcCnt20:  dec_lc_cnt_o = 5'd20;
          LcCnt21:  dec_lc_cnt_o = 5'd21;
          LcCnt22:  dec_lc_cnt_o = 5'd22;
          LcCnt23:  dec_lc_cnt_o = 5'd23;
          LcCnt24:  dec_lc_cnt_o = 5'd24;
          // SEC_CM: TRANSITION.CTR.BKGN_CHK
          default:  state_invalid_error_o[2] = 1'b1;
        endcase // lc_cnt_i

        // SEC_CM: MANUF.STATE.BKGN_CHK
        unique case (secrets_valid_i)
          // If the secrets have not been provisioned, the ID state is "blank".
          Off:  dec_lc_id_state_o = DecLcIdBlank;
          // If the secrets have been provisioned, the ID state is "personalized".
          On:   dec_lc_id_state_o = DecLcIdPersonalized;
          default: state_invalid_error_o[3] = 1'b1;
        endcase // secrets_valid_i

        // Require that any non-raw state has a valid, nonzero
        // transition count.
        // SEC_CM: TRANSITION.CTR.BKGN_CHK
        if (lc_state_i != LcStRaw && lc_cnt_i == LcCnt0) begin
          state_invalid_error_o[4] = 1'b1;
        end

        // We can't have a personalized device that is
        // still in RAW or any of the test states.
        // SEC_CM: MANUF.STATE.BKGN_CHK
        if (lc_tx_test_true_strict(secrets_valid_i) &&
            !(lc_state_i inside {LcStDev,
                                 LcStProd,
                                 LcStProdEnd,
                                 LcStRma,
                                 LcStScrap})) begin
          state_invalid_error_o[5] = 1'b1;
        end
      end
    endcase // lc_id_state_i
  end

  ////////////////
  // Assertions //
  ////////////////

  // Every lane must drive at least one replica of the decoded state.
  `ASSERT_INIT(NumLanesValid_A, DecLcStateNumLanes inside {[2:DecLcStateNumRep]})

endmodule : lc_ctrl_state_decode
