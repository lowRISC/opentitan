// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

/**
 * Operation control for OTBN
 *
 * Tracks the operational state of OTBN and provides the value of the STATUS register.
 */
module otbn_op_ctrl
  import otbn_pkg::*;
(
  input  logic                  clk_i,
  input  logic                  rst_ni,

  input  logic                  start_i,
  input  logic                  dmem_sec_wipe_i,
  input  logic                  imem_sec_wipe_i,
  input  logic                  wfi_resume_i,
  input  logic                  lock_i,
  input  logic                  sec_wipe_running_i,
  input  logic                  wfi_pending_i,
  input  logic                  dmem_key_req_busy_i,
  input  logic                  imem_key_req_busy_i,

  output logic                  intr_done_o,
  output status_e               status_o,
  output logic                  state_error_o
);

  op_ctrl_state_e state_d, state_q;
  logic           op_running_d, op_running_q;

  // SEC_CM: OP_CTRL.FSM.SPARSE
  `PRIM_FLOP_SPARSE_FSM(u_state_regs, state_d, state_q, op_ctrl_state_e, OpCtrlBusySecWipeInt)

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      op_running_q <= 1'b0;
    end else begin
      op_running_q <= op_running_d;
    end
  end

  always_comb begin
    state_d      = state_q;
    // An operation started by a command runs until OTBN is idle again.
    op_running_d = op_running_q;

    unique case (state_q)
      OpCtrlIdle: begin
        if (start_i) begin
          op_running_d = 1'b1;
          state_d      = OpCtrlBusyExecute;
        end else if (dmem_sec_wipe_i) begin
          op_running_d = 1'b1;
          state_d      = OpCtrlBusySecWipeDmem;
        end else if (imem_sec_wipe_i) begin
          op_running_d = 1'b1;
          state_d      = OpCtrlBusySecWipeImem;
        end
      end
      OpCtrlBusyExecute: begin
        if (sec_wipe_running_i) begin
          state_d = OpCtrlBusySecWipeInt;
        // The core still signals wfi_pending in the cycle after a resume.
        end else if (wfi_pending_i && !wfi_resume_i) begin
          state_d = OpCtrlPaused;
        end
      end
      OpCtrlPaused: begin
        if (sec_wipe_running_i) begin
          state_d = OpCtrlBusySecWipeInt;
        end else if (wfi_resume_i) begin
          state_d = OpCtrlBusyExecute;
        end
      end
      OpCtrlBusySecWipeDmem: begin
        if (!dmem_key_req_busy_i) begin
          op_running_d = 1'b0;
          state_d      = OpCtrlIdle;
        end
      end
      OpCtrlBusySecWipeImem: begin
        if (!imem_key_req_busy_i) begin
          op_running_d = 1'b0;
          state_d      = OpCtrlIdle;
        end
      end
      OpCtrlBusySecWipeInt: begin
        if (!sec_wipe_running_i) begin
          op_running_d = 1'b0;
          state_d      = OpCtrlIdle;
        end
      end
      OpCtrlLocked: begin
        // Terminal state
      end
      default: begin
        // SEC_CM: OP_CTRL.FSM.LOCAL_ESC
        // We should never get here. If we do, error out immediately.
        state_d = OpCtrlLocked;
      end
    endcase

    // SEC_CM: OP_CTRL.FSM.GLOBAL_ESC, OP_CTRL.FSM.LOCAL_ESC
    if (lock_i) begin
      state_d = OpCtrlLocked;
    end
  end

  // An invalid state is a fault. This is kept out of the FSM's always_comb, as the error feeds back
  // into lock_i through the escalation in otbn.sv.
  assign state_error_o = !(state_q inside {OpCtrlIdle, OpCtrlBusyExecute, OpCtrlPaused,
                                           OpCtrlBusySecWipeDmem, OpCtrlBusySecWipeImem,
                                           OpCtrlBusySecWipeInt, OpCtrlLocked});

  // Done is raised when an operation becomes idle, paused or locked.
  assign intr_done_o = op_running_q & (state_d != state_q) &
                       (state_d inside {OpCtrlIdle, OpCtrlPaused, OpCtrlLocked});

  assign status_o = op_ctrl_state_to_status(state_q);

  `ASSERT(OtbnOpCtrlLocalEscCntrMeasure_A, state_error_o |=> state_q == OpCtrlLocked)
  `ASSERT(OtbnOpCtrlLockedTerminal_A, state_q == OpCtrlLocked |=> state_q == OpCtrlLocked)

endmodule
