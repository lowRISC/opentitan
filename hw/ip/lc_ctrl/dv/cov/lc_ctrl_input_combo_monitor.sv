// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Not for merging. Bound into lc_ctrl_fsm to show which input combinations from issue #29968 happen
// in the existing tests. Search a run.log for "COMBO HIT" and "COMBO TOTAL".
module lc_ctrl_input_combo_monitor
  import lc_ctrl_pkg::*;
  import lc_ctrl_state_pkg::*;
(
  input logic              clk_i,
  input logic              rst_ni,
  // lc_ctrl_fsm registers these three and connects them to the lc_state_valid_i, lc_state_i and
  // lc_cnt_i ports that the issue names.
  input logic              lc_state_valid_q,
  input lc_state_e         lc_state_q,
  input lc_cnt_e           lc_cnt_q,
  input lc_tx_t            secrets_valid_i,
  input fsm_state_e        fsm_state_q,
  input logic              volatile_raw_unlock_i,
  input logic              trans_cmd_i,
  input ext_dec_lc_state_t dec_lc_state_o,
  input ext_dec_lc_state_t trans_target_i
);
  // Number of clock cycles in which each combination was seen
  int unsigned cycles[string];

  // Count the combination, and print a message the first time it happens in a run.
  function automatic void check(string name, bit happened);
    if (!cycles.exists(name)) cycles[name] = 0;
    if (!happened) return;
    if (cycles[name] == 0) begin
      $display("COMBO HIT: %s | time %0t fsm=%s state=%s cnt=%s", name, $time, fsm_state_q.name(),
               lc_state_q.name(), lc_cnt_q.name(), " valid=%b secrets=%s cmd=%b target=%0d",
               lc_state_valid_q, secrets_valid_i.name(), trans_cmd_i, trans_target_i[0]);
    end
    cycles[name]++;
  endfunction

  // lc_state_q and lc_cnt_q only hold their reset values until the FSM has left ResetSt.
  wire after_init = fsm_state_q != ResetSt;
  // The state in which lc_ctrl_state_transition first checks the target
  wire target_checked = fsm_state_q == TransCheckSt;
  wire from_raw = dec_lc_state_o == {DecLcStateNumRep{DecLcStRaw}};

  always @(posedge clk_i) if (rst_ni === 1'b1) begin
    ////////////////////////////////////
    // Issue: "lc_ctrl_state_decode"  //
    ////////////////////////////////////

    // "lc_state_valid_i=0 with secrets_valid_i=1"
    check("valid=0 with secrets_valid=On", !lc_state_valid_q && secrets_valid_i == On);
    // The same with any value of secrets_valid_i
    check("valid=0 after init", !lc_state_valid_q && after_init);

    // "lc_state_valid_i=1 with lc_state_i at boundary values"
    // The encoding of RAW is all zeros and the encoding of SCRAP is all ones.
    check("valid=1 with state RAW", lc_state_valid_q && after_init && lc_state_q == LcStRaw);
    check("valid=1 with state SCRAP", lc_state_valid_q && after_init && lc_state_q == LcStScrap);

    // "secrets_valid_i=0 with fsm_state_i in non-idle states"
    check("secrets_valid=Off with FSM not idle",
          secrets_valid_i == Off && after_init && fsm_state_q != IdleSt);

    ////////////////////////////////////////
    // Issue: "lc_ctrl_state_transition"  //
    ////////////////////////////////////////

    // "volatile_raw_unlock_i=1 with trans_cmd_i at invalid values"
    // trans_cmd_i is a single bit and has no invalid value, so this only looks at the first half.
    check("volatile_raw_unlock=1", volatile_raw_unlock_i === 1'b1);

    // "trans_target_i at boundary values combined with dec_lc_state_i=0"
    // dec_lc_state_i=0 is RAW. The boundaries are RAW (0), SCRAP (the highest valid target) and
    // anything above SCRAP. The last one is checked from any state.
    check("RAW with target RAW",
          target_checked && from_raw && trans_target_i == {DecLcStateNumRep{DecLcStRaw}});
    check("RAW with target SCRAP",
          target_checked && from_raw && trans_target_i == {DecLcStateNumRep{DecLcStScrap}});
    check("target above SCRAP", target_checked && trans_target_i[0] > DecLcStScrap);

    // "lc_cnt_i at maximum value during transition"
    check("count at maximum during a transition", fsm_state_q == CntIncrSt && lc_cnt_q == LcCnt24);

    // "trans_cmd_i issued with fsm_state_i in error state"
    check("command with FSM in an error state",
          trans_cmd_i && fsm_state_q inside {EscalateSt, InvalidSt});
  end

  final foreach (cycles[name]) $display("COMBO TOTAL: %s | %0d cycles", name, cycles[name]);
endmodule
