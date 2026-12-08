// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0

/**
 * Operation control for OTBN
 *
 * Tracks the operational state of OTBN, accepts commands from software, handles lock and RMA
 * requests and provides the value of the STATUS register.
 */
module otbn_op_ctrl
  import otbn_pkg::*;
(
  input  logic                  clk_i,
  input  logic                  rst_ni,

  input  logic                  cmd_valid_i,
  input  logic [7:0]            cmd_i,

  input  prim_mubi_pkg::mubi4_t rma_req_i,
  output prim_mubi_pkg::mubi4_t rma_ack_o,

  input  prim_mubi_pkg::mubi4_t ext_lock_req_i,
  input  logic                  core_lock_req_i,
  input  logic                  sec_wipe_running_i,
  input  logic                  sec_wipe_done_i,
  input  logic                  wfi_pending_i,
  input  logic                  sens_key_dmem_wipe_i,
  input  logic                  dmem_key_req_busy_i,
  input  logic                  imem_key_req_busy_i,

  output logic                  start_o,
  output logic                  wfi_resume_o,
  output prim_mubi_pkg::mubi4_t core_lock_o,
  output logic                  mem_lock_o,
  output logic                  dmem_sec_wipe_o,
  output logic                  imem_sec_wipe_o,
  output logic                  intr_done_o,
  output logic                  exec_done_o,
  output logic                  idle_o,
  output status_e               status_o,
  output logic                  state_error_o
);

  op_ctrl_state_e state_d, state_q;
  logic           lock_d, lock_q;
  logic           start_d, start_q;
  logic           wfi_resume_d, wfi_resume_q;
  logic           op_running_d, op_running_q;
  logic           idle_d, idle_q;
  logic           wiped_d, wiped_q;
  logic           rma_ack;

  prim_mubi_pkg::mubi4_t rma_ack_d, rma_ack_q;

  // OTBN locks on an escalation, a fatal error reported by the core or an RMA request.
  // Commands are ignored once OTBN is locking.
  logic rma_req, top_lock_req, lock_req;
  assign rma_req      = prim_mubi_pkg::mubi4_test_true_strict(rma_req_i);
  assign top_lock_req = prim_mubi_pkg::mubi4_test_true_loose(ext_lock_req_i) | rma_req;
  assign lock_req     = top_lock_req | core_lock_req_i;
  assign lock_d       = lock_q | lock_req;

  // The start is registered to avoid long timing paths into the core. The core ignores a start that
  // arrives together with a lock request, as it sees the same lock request.
  assign start_o = start_q;

  assign mem_lock_o = lock_d;

  // The lock command to the core is registered so that it does not depend combinationally on the
  // core's own fatal error.
  assign core_lock_o = prim_mubi_pkg::mubi4_bool_to_mubi(lock_q | top_lock_req);

  // The internal state is wiped from the end of a secure wipe until the next execution starts.
  assign wiped_d = sec_wipe_done_i | (wiped_q & ~(start_o & ~lock_req));

  logic cmd_execute, cmd_sec_wipe_dmem, cmd_sec_wipe_imem, cmd_resume;
  assign cmd_execute       = cmd_valid_i && !lock_d && (cmd_i == CmdExecute);
  assign cmd_sec_wipe_dmem = cmd_valid_i && !lock_d && (cmd_i == CmdSecWipeDmem);
  assign cmd_sec_wipe_imem = cmd_valid_i && !lock_d && (cmd_i == CmdSecWipeImem);
  assign cmd_resume        = cmd_valid_i && !lock_d && (cmd_i == CmdResume);

  // SEC_CM: OP_CTRL.FSM.SPARSE
  `PRIM_FLOP_SPARSE_FSM(u_state_regs, state_d, state_q, op_ctrl_state_e, OpCtrlBusySecWipeInt)

  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) begin
      lock_q       <= 1'b0;
      start_q      <= 1'b0;
      wfi_resume_q <= 1'b0;
      op_running_q <= 1'b0;
      idle_q       <= 1'b0;
      wiped_q      <= 1'b0;
    end else begin
      lock_q       <= lock_d;
      start_q      <= start_d;
      wfi_resume_q <= wfi_resume_d;
      op_running_q <= op_running_d;
      idle_q       <= idle_d;
      wiped_q      <= wiped_d;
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
          // SEC_CM: DATA.MEM.SEC_WIPE
          // Wipe DMEM at the end of an execution that was started with a sensitive key.
          dmem_sec_wipe_o = sens_key_dmem_wipe_i;
          state_d         = OpCtrlBusySecWipeInt;
        // The core still signals wfi_pending in the cycle after a resume.
        end else if (wfi_pending_i && !wfi_resume_q) begin
          state_d = OpCtrlPaused;
        end
      end
      OpCtrlPaused: begin
        if (cmd_resume) begin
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
          if (lock_d) begin
            state_d = OpCtrlLocked;
          // After an execution, also wait for a DMEM wipe to get its new key.
          end else if (!(op_running_q && dmem_key_req_busy_i)) begin
            op_running_d = 1'b0;
            state_d      = OpCtrlIdle;
          end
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
    // A lock request rekeys both memories and locks OTBN. If the core may hold data of an
    // execution, OTBN first waits for the core's internal secure wipe.
    // Rekey once, such that the keys become invalid when the state changes.
    if (lock_req && !lock_q) begin
      dmem_sec_wipe_o = 1'b1;
      imem_sec_wipe_o = 1'b1;
    end

    if (lock_d) begin
      if (state_q inside {OpCtrlBusyExecute, OpCtrlPaused}) begin
        state_d = OpCtrlBusySecWipeInt;
      end else if (state_q != OpCtrlBusySecWipeInt) begin
        state_d = OpCtrlLocked;
      end
    end

    // An invalid RMA acknowledge is a fault and locks OTBN.
    if (prim_mubi_pkg::mubi4_test_invalid(rma_ack_q)) begin
      state_d = OpCtrlLocked;
    end
  end

  // An invalid state or RMA acknowledge is a fault. This is kept out of the FSM's always_comb,
  // which reads lock_req, as the error feeds back into lock_req through the escalation in otbn.sv.
  assign state_error_o = !(state_q inside {OpCtrlIdle, OpCtrlBusyExecute, OpCtrlPaused,
                                           OpCtrlBusySecWipeDmem, OpCtrlBusySecWipeImem,
                                           OpCtrlBusySecWipeInt, OpCtrlLocked}) ||
                         prim_mubi_pkg::mubi4_test_invalid(rma_ack_q);

  // RMA is acknowledged once OTBN is locked with its internal state wiped.
  assign rma_ack   = prim_mubi_pkg::mubi4_test_true_strict(rma_ack_q);
  assign rma_ack_d = prim_mubi_pkg::mubi4_bool_to_mubi(
      rma_ack || (rma_req && wiped_q && (state_q == OpCtrlLocked)));

  prim_mubi4_sender #(
    .AsyncOn(1'b1),
    .EnSecBuf(1'b1),
    .ResetValue(prim_mubi_pkg::MuBi4False)
  ) u_prim_mubi4_sender_rma_ack (
    .clk_i,
    .rst_ni,
    .mubi_i(rma_ack_d),
    .mubi_o(rma_ack_q)
  );

  assign rma_ack_o = rma_ack_q;

  // Done is raised when an operation becomes idle, paused or locked.
  assign intr_done_o = op_running_q & (state_d != state_q) &
                       (state_d inside {OpCtrlIdle, OpCtrlPaused, OpCtrlLocked});

  // An execution ends when its operation ends, unless it only got paused. This includes an
  // execution that was locked before it began, and one ended by a fault in this FSM.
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
  `ASSERT(OtbnOpCtrlNoStartWhenLocking_A, lock_d |-> !start_d)

endmodule
