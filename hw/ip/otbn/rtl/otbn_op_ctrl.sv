// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

/**
 * Operation control for OTBN
 *
 * Tracks the operational state of OTBN, accepts commands from software and provides the value of
 * the STATUS register.
 */
module otbn_op_ctrl
  import otbn_pkg::*;
(
  input  logic                  clk_i,
  input  logic                  rst_ni,

  input  logic                  cmd_valid_i,
  input  logic [7:0]            cmd_i,

  input  logic                  lock_i,
  input  logic                  mems_sec_wipe_i,
  input  logic                  sec_wipe_running_i,
  input  logic                  wfi_pending_i,
  input  logic                  dmem_key_req_busy_i,
  input  logic                  imem_key_req_busy_i,

  output logic                  start_o,
  output logic                  wfi_resume_o,
  output logic                  dmem_sec_wipe_o,
  output logic                  imem_sec_wipe_o,
  output logic                  intr_done_o,
  output logic                  exec_done_o,
  output logic                  idle_o,
  output status_e               status_o,
  output logic                  state_error_o
);

  op_ctrl_state_e state_d, state_q;
  logic           start_d, start_q;
  logic           wfi_resume_d, wfi_resume_q;
  logic           op_running_d, op_running_q;
  logic           idle_d, idle_q;

  // The start is registered to avoid long timing paths into the core.
  assign start_o = start_q;

  logic cmd_execute, cmd_sec_wipe_dmem, cmd_sec_wipe_imem, cmd_resume;
  assign cmd_execute       = cmd_valid_i && !lock_i && (cmd_i == CmdExecute);
  assign cmd_sec_wipe_dmem = cmd_valid_i && !lock_i && (cmd_i == CmdSecWipeDmem);
  assign cmd_sec_wipe_imem = cmd_valid_i && !lock_i && (cmd_i == CmdSecWipeImem);
  assign cmd_resume        = cmd_valid_i && (cmd_i == CmdResume);

  // SEC_CM: OP_CTRL.FSM.SPARSE
  `PRIM_FLOP_SPARSE_FSM(u_state_regs, state_d, state_q, op_ctrl_state_e, OpCtrlBusySecWipeInt)

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      start_q      <= 1'b0;
      wfi_resume_q <= 1'b0;
      op_running_q <= 1'b0;
      idle_q       <= 1'b0;
    end else begin
      start_q      <= start_d;
      wfi_resume_q <= wfi_resume_d;
      op_running_q <= op_running_d;
      idle_q       <= idle_d;
    end
  end

  assign wfi_resume_o = wfi_resume_q;
  assign idle_o       = idle_q;

  always_comb begin
    state_d         = state_q;
    start_d         = 1'b0;
    wfi_resume_d    = 1'b0;
    dmem_sec_wipe_o = 1'b0;
    imem_sec_wipe_o = 1'b0;
    // An operation started by a command runs until OTBN is idle again.
    op_running_d    = op_running_q;

    unique case (state_q)
      OpCtrlIdle: begin
        if (cmd_execute) begin
          start_d      = 1'b1;
          op_running_d = 1'b1;
          state_d      = OpCtrlBusyExecute;
        end else if (cmd_sec_wipe_dmem) begin
          dmem_sec_wipe_o = 1'b1;
          op_running_d    = 1'b1;
          state_d         = OpCtrlBusySecWipeDmem;
        end else if (cmd_sec_wipe_imem) begin
          imem_sec_wipe_o = 1'b1;
          op_running_d    = 1'b1;
          state_d         = OpCtrlBusySecWipeImem;
        end
      end
      OpCtrlBusyExecute: begin
        if (sec_wipe_running_i) begin
          state_d = OpCtrlBusySecWipeInt;
        // The core still signals wfi_pending in the cycle after a resume.
        end else if (wfi_pending_i && !wfi_resume_q) begin
          state_d = OpCtrlPaused;
        end
      end
      OpCtrlPaused: begin
        if (sec_wipe_running_i) begin
          state_d = OpCtrlBusySecWipeInt;
        end else if (cmd_resume) begin
          wfi_resume_d = 1'b1;
          state_d      = OpCtrlBusyExecute;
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

    // The core requests a rekey of both memories when it locks during an execution.
    if (mems_sec_wipe_i && op_running_q &&
        !(state_q inside {OpCtrlBusySecWipeDmem, OpCtrlBusySecWipeImem})) begin
      dmem_sec_wipe_o = 1'b1;
      imem_sec_wipe_o = 1'b1;
    end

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

  // An execution ends when its operation ends, unless it only got paused.
  assign exec_done_o = intr_done_o && (state_d != OpCtrlPaused) &&
                       !(state_q inside {OpCtrlBusySecWipeDmem, OpCtrlBusySecWipeImem});

  // OTBN is idle (and may be clock gated) when in the idle or locked state. Pending scrambling key
  // requests keep it busy so the OTP key interface handshake can complete, and a running secure
  // wipe keeps it busy so the wipe can complete.
  assign idle_d = (state_d inside {OpCtrlIdle, OpCtrlLocked}) & ~sec_wipe_running_i &
                  ~dmem_key_req_busy_i & ~imem_key_req_busy_i;

  assign status_o = op_ctrl_state_to_status(state_q);

  `ASSERT(OtbnOpCtrlLocalEscCntrMeasure_A, state_error_o |=> state_q == OpCtrlLocked)
  `ASSERT(OtbnOpCtrlLockedTerminal_A, state_q == OpCtrlLocked |=> state_q == OpCtrlLocked)
  `ASSERT(OtbnOpCtrlNoStartWhenLocking_A, lock_i |-> !start_d)

endmodule
