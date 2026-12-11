// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Manage all sideload keys

`include "prim_assert.sv"

module keymgr_dpe_sideload_key_ctrl import keymgr_dpe_pkg::*;(
  input clk_i,
  input rst_ni,
  input init_i,
  input keymgr_dpe_sideload_clr_e clr_key_i, // clear key just deletes the key
  input wipe_key_i,  // wipe key deletes and renders sideloads useless until reboot
  input [Shares-1:0][RandWidth-1:0] entropy_i,
  input keymgr_dpe_key_dest_e dest_sel_i,
  input prim_mubi_pkg::mubi4_t hw_key_sel_i,
  input prim_mubi_pkg::mubi4_t otbn_as_kdf_engine_i,
  input data_en_i,
  input data_valid_i,
  input internal_key_t key_i,
  input [Shares-1:0][kmac_pkg::AppDigestW-1:0] data_i,
  output logic prng_en_o,
  output hw_key_req_t        aes_key_o,
  output hw_key_req_t        kmac_key_o,
  output wide_hw_key_req_t   hmac_key_o,
  output wide_hw_key_req_t   otbn_key_o,
  output logic sideload_sel_err_o,
  output logic fsm_err_o
);

  // Encoding generated with:
  // $ ./util/design/sparse-fsm-encode.py -d 5 -m 4 -n 10 \
  //      -s 1700801647 --language=sv
  //
  // Hamming distance histogram:
  //
  //  0: --
  //  1: --
  //  2: --
  //  3: --
  //  4: --
  //  5: |||||||||||||||||||| (33.33%)
  //  6: |||||||||| (16.67%)
  //  7: |||||||||||||||||||| (33.33%)
  //  8: |||||||||| (16.67%)
  //  9: --
  // 10: --
  //
  // Minimum Hamming distance: 5
  // Maximum Hamming distance: 8
  // Minimum Hamming weight: 3
  // Maximum Hamming weight: 7
  //
  localparam int SideloadStateWidth = 10;
  typedef enum logic [SideloadStateWidth-1:0] {
    StSideloadReset = 10'b0011111011,
    StSideloadIdle  = 10'b0101000101,
    StSideloadWipe  = 10'b1110110010,
    StSideloadStop  = 10'b1000001010
  } keymgr_dpe_sideload_e;

  keymgr_dpe_sideload_e state_q, state_d;

  // SEC_CM: SIDELOAD_CTRL.FSM.SPARSE
  // This primitive is used to place a size-only constraint on the
  // flops in order to prevent FSM state encoding optimizations.
  `PRIM_FLOP_SPARSE_FSM(u_state_regs, state_d, state_q, keymgr_dpe_sideload_e, StSideloadReset)

  logic keys_en;
  logic [Shares-1:0][HwKeyWidth-1:0] data_truncated;
  logic [Shares-1:0][WideHwKeyWidth-1:0] data_truncated_wide;
  for(genvar i = 0; i < Shares; i++) begin : gen_truncate_data
    assign data_truncated[i]      = data_i[i][HwKeyWidth-1:0];
    assign data_truncated_wide[i] = data_i[i][WideHwKeyWidth-1:0];
  end

  // clear all keys when:
  // - selected by software
  // - wipe command is received
  // - in the init sequence of the keymgr_dpe
  logic clr_all_keys;
  logic [LastIdx-1:0] slot_clr;
  assign clr_all_keys = wipe_key_i | init_i |
                        !(clr_key_i inside {SideLoadClrIdle,
                                            SideLoadClrAes,
                                            SideLoadClrKmac,
                                            SideLoadClrOtbn,
                                            SideLoadClrHmac});

  assign slot_clr[AesIdx]  = clr_all_keys | (clr_key_i == SideLoadClrAes);
  assign slot_clr[KmacIdx] = clr_all_keys | (clr_key_i == SideLoadClrKmac);
  assign slot_clr[OtbnIdx] = clr_all_keys | (clr_key_i == SideLoadClrOtbn);
  assign slot_clr[HmacIdx] = clr_all_keys | (clr_key_i == SideLoadClrHmac);

  logic clr;
  assign clr = |slot_clr;

  always_comb begin
    keys_en = 1'b0;
    state_d = state_q;
    fsm_err_o = 1'b0;

    unique case (state_q)
      StSideloadReset: begin
        if (init_i) begin
          state_d = StSideloadIdle;
        end
      end

      // when clear is received, delete the selected key
      // when wipe is received, delete the key and disable sideload until reboot.
      StSideloadIdle: begin
        keys_en = 1'b1;
        if (wipe_key_i) begin
          state_d = StSideloadWipe;
        end
      end

      StSideloadWipe: begin
        keys_en = 1'b0;
        if (!wipe_key_i) begin
          state_d = StSideloadStop;
        end
      end

      // intentional terminal state
      StSideloadStop: begin
        keys_en = 1'b0;
      end

      default: begin
        fsm_err_o = 1'b1;
      end

    endcase // unique case (state_q)
  end

  import prim_mubi_pkg::mubi4_test_true_strict;
  import prim_mubi_pkg::mubi4_test_false_strict;
  prim_mubi_pkg::mubi4_t [LastIdx-1:0] hw_key_sel;
  prim_mubi4_sync #(
    .NumCopies(int'(LastIdx)),
    .AsyncOn(0) // clock/reset below is only used for SVAs.
  ) u_mubi_buf (
    .clk_i,
    .rst_ni,
    .mubi_i(hw_key_sel_i),
    .mubi_o(hw_key_sel)
  );

  logic [LastIdx-1:0] slot_sel;
  assign slot_sel[AesIdx] = (dest_sel_i == Aes) & mubi4_test_true_strict(hw_key_sel[AesIdx]);
  assign slot_sel[KmacIdx] = (dest_sel_i == Kmac) & mubi4_test_true_strict(hw_key_sel[KmacIdx]);
  assign slot_sel[OtbnIdx] = (dest_sel_i == Otbn) & mubi4_test_true_strict(hw_key_sel[OtbnIdx]);
  assign slot_sel[HmacIdx] = (dest_sel_i == Hmac) & mubi4_test_true_strict(hw_key_sel[HmacIdx]);

  hw_key_req_t aes_sideload_key;
  keymgr_dpe_sideload_key #(
    .Width(HwKeyWidth)
  ) u_aes_key (
    .clk_i,
    .rst_ni,
    .en_i(keys_en),
    .set_en_i(data_en_i),
    .set_i(data_valid_i & slot_sel[AesIdx]),
    .clr_i(slot_clr[AesIdx]),
    .entropy_i(entropy_i),
    .key_i(data_truncated),
    .valid_o(aes_sideload_key.valid),
    .key_o(aes_sideload_key.key)
  );

  wide_hw_key_req_t otbn_sideload_key;
  keymgr_dpe_sideload_key #(
    .Width(WideHwKeyWidth)
  ) u_otbn_key (
    .clk_i,
    .rst_ni,
    .en_i(keys_en),
    .set_en_i(data_en_i),
    .set_i(data_valid_i & slot_sel[OtbnIdx]),
    .clr_i(slot_clr[OtbnIdx]),
    .entropy_i(entropy_i),
    .key_i(data_truncated_wide),
    .valid_o(otbn_sideload_key.valid),
    .key_o(otbn_sideload_key.key)
  );

  wide_hw_key_req_t hmac_sideload_key;
  keymgr_dpe_sideload_key #(
    .Width(WideHwKeyWidth)
  ) u_hmac_key (
    .clk_i,
    .rst_ni,
    .en_i(keys_en),
    .set_en_i(data_en_i),
    .set_i(data_valid_i & slot_sel[HmacIdx]),
    .clr_i(slot_clr[HmacIdx]),
    .entropy_i(entropy_i),
    .key_i(data_truncated_wide),
    .valid_o(hmac_sideload_key.valid),
    .key_o(hmac_sideload_key.key)
  );

  hw_key_req_t kmac_sideload_key;
  keymgr_dpe_sideload_key #(
    .Width(HwKeyWidth)
  ) u_kmac_key (
    .clk_i,
    .rst_ni,
    .en_i(keys_en),
    .set_en_i(data_en_i),
    .set_i(data_valid_i & slot_sel[KmacIdx]),
    .clr_i(slot_clr[KmacIdx]),
    .entropy_i(entropy_i),
    .key_i(data_truncated),
    .valid_o(kmac_sideload_key.valid),
    .key_o(kmac_sideload_key.key)
  );

  logic [LastIdx-1:0] valid_tracking_q;
  for (genvar i = int'(AesIdx); i < LastIdx; i++) begin : gen_tracking_valid
    always_ff @(posedge clk_i or negedge rst_ni) begin
      if (!rst_ni) begin
        valid_tracking_q[i] <= '0;
      end else if (slot_clr[i]) begin
        valid_tracking_q[i] <= '0;
      end else if (slot_sel[i])begin
        valid_tracking_q[i] <= 1'b1;
      end
    end
  end

  // SEC_CM: SIDE_LOAD_SEL.CTRL.CONSISTENCY
  logic [LastIdx-1:0] valids;
  assign valids[AesIdx]  = aes_sideload_key.valid;
  assign valids[KmacIdx] = kmac_sideload_key.valid;
  assign valids[OtbnIdx] = otbn_sideload_key.valid;
  assign valids[HmacIdx] = hmac_sideload_key.valid;

  // If valid tracking claims a valid should be 0 but 1 is observed, it is
  // an error.
  // Note the sideload error is not a direct constant comparison. Instead
  // it provides hint when valids is allowed to be valid.  If valid becomes
  // 1 outside that window, then an error is triggered.
  assign sideload_sel_err_o = |(~valid_tracking_q & valids);

  // when clearing, request prng
  assign prng_en_o = clr;

  ///////////////////
  //  Output Stage
  ///////////////////

  // Widen the internal key to the width of the OTBN sideload key.
  // OTBN expects a `WideHwKeyWidth` key in the sideload interface while the
  // size of the internal key is `InternalKeyWidth`.
  wide_hw_key_req_t padded_key_in;
  assign padded_key_in.valid = key_i.valid;
  for (genvar i = 0; i < Shares; i++) begin : gen_padded_input_key
    assign padded_key_in.key[i] = WideHwKeyWidth'(key_i.key[i]);
  end

  // KMAC expects a `HwKeyWidth` key in the sideload interface while the size of the
  // internal key is `InternalKeyWidth`. Truncate the internal key accordingly.
  hw_key_req_t trunc_key_in;
  assign trunc_key_in.valid = key_i.valid;
  for (genvar i = 0; i < Shares; i++) begin : gen_trunc_input_key
    assign trunc_key_in.key[i] = key_i.key[i][HwKeyWidth-1:0];
  end

  // Forward the internal key to the kdf engine selected by `otbn_as_kdf_engine_i`.
  // Otherwise, the respective sideload key is output.
  assign kmac_key_o = key_i.valid & mubi4_test_false_strict(otbn_as_kdf_engine_i) ?
                          trunc_key_in : kmac_sideload_key;
  assign otbn_key_o = key_i.valid & mubi4_test_true_strict(otbn_as_kdf_engine_i) ?
                          padded_key_in : otbn_sideload_key;

  // Directly assign the aes / hmac sideload key
  assign aes_key_o = aes_sideload_key;
  assign hmac_key_o = hmac_sideload_key;


  /////////////////////////////////////
  //  Assertions
  /////////////////////////////////////

  // When updating a sideload key, the secret key state must have been valid in the last cycle
  `ASSERT(KmacKeySource_a, data_valid_i |-> $past(key_i.valid))

  // The sideload keys are truncated from the KMAC output. Hence the width of the KMAC
  // output needs to be at least size of the largest key.
  `ASSERT_INIT(WideHwKeyFitsInDigest_A, WideHwKeyWidth <= kmac_pkg::AppDigestW)
  `ASSERT_INIT(InternalKeyFitsInDigest_A, InternalKeyWidth <= kmac_pkg::AppDigestW)
  `ASSERT_INIT(KeyFitsInDigest_A, HwKeyWidth <= kmac_pkg::AppDigestW)

  // Verify the following relationship: WideHwKeyWidth >= InternalKeyWidth >= HwKeyWidth
  `ASSERT_INIT(WideHwKeyWidth_A, WideHwKeyWidth >= InternalKeyWidth)
  `ASSERT_INIT(HwKeyWidth_A, InternalKeyWidth >= HwKeyWidth)

endmodule // keymgr_dpe_sideload_key_ctrl
