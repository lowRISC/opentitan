// Copyright lowRISC contributors (OpenTitan project).
// Licensed under the Apache License, Version 2.0, see LICENSE for details.
// SPDX-License-Identifier: Apache-2.0
//
// Functional coverage of the I3C block from its internal signals, bound by i3c_cov_bind.

interface i3c_cov_if #(
  parameter int unsigned NumTargets     = 2,
  parameter int unsigned ClkFreq        = 50_000_000,  // In Hz.
  parameter bit          PrimaryCtrl    = 1'b1,
  parameter bit          Target         = 1'b1,
  parameter bit          SWDirectMsgBuf = 1'b1,
  parameter bit          SWDirEnIFetch  = 1'b0,
  parameter bit          HalfCycleScl   = 1'b0,
  parameter bit          TargetExt      = 1'b0
) (
  input logic clk_i,
  input logic rst_ni
);
  import i3c_fifo_pkg::*;
  import i3c_controller_pkg::*;
  import i3c_target_pkg::*;
  import i3c_consts_pkg::*;
  import i3c_async_event_pkg::*;
  `include "dv_fcov_macros.svh"
  // The Target error types TE0-TE6 and the Controller error types CE0-CE3 (I3C Basic 4.3.8).
  localparam int unsigned NumTe = 7;
  localparam int unsigned NumCe = 4;
  // The queue size, in words, from which a queue counts as large.
  localparam int unsigned BufLargeWords = 16;
  // The clock cycles in 1 us.
  localparam int unsigned CyclesPerUs = ClkFreq / 1_000_000;
  // The stall lengths in cycles: the shortest Target stall counted, 100 us (I3C Basic Table 112),
  // 1 ms, and the 15 ms limit.
  localparam int unsigned StallMinCyc = 2 * CyclesPerUs;
  localparam int unsigned Stall100UsCyc = 100 * CyclesPerUs;
  localparam int unsigned Stall1MsCyc = 1_000 * CyclesPerUs;
  localparam int unsigned StallMaxCyc = 15_000 * CyclesPerUs;
  // The Bus Free (pure, Fm+, Fm), Bus Available and Bus Idle times in ns (I3C Basic 4.3.3.2).
  localparam int unsigned FreePureNs = 38;
  localparam int unsigned FreeFmpNs = 500;
  localparam int unsigned FreeFmNs = 1_300;
  localparam int unsigned AvalNs = 1_000;
  localparam int unsigned IdleNs = 200_000;
  // The hard reset (rst_ni), and each software reset.
  typedef enum int {
    RstHard,
    RstCtrlSoft,
    RstTargSoft,
    RstCmdQueue,
    RstRespQueue,
    RstIbiQueue,
    RstTxFifo,
    RstRxFifo,
    RstTargTxBuf,
    RstTargRxBuf,
    RstTargIbiBuf,
    RstAsyncEvtQ,
    RstBufClear
  } rst_type_e;
  // The Target transceiver's states, in groups (its own state enum is local to i3c_target_trx).
  typedef enum int {
    TargIdle,
    TargArbCont,
    TargArbCede,
    TargAckAddr,
    TargRxCcc,
    TargRxPriv,
    TargTxSdr,
    TargStop,
    TargHdr,
    TargIgnore
  } targ_phase_e;
  typedef enum int {
    OccEmpty,
    OccPartial,
    OccFull
  } occ_e;
  typedef enum int {
    AddrSetdasa,
    AddrSetaasa,
    AddrSetnewda,
    AddrRstdaa,
    AddrEntdaa,
    AddrTargSoftRst,
    AddrHardRst
  } addr_event_e;
  // The operations, requests and reset scopes (TXBUF_CLEAR, SW_RESET, rst_ni) of a Virtual Target.
  typedef enum int {
    VtPrivWrite,
    VtGroupWrite,
    VtPrivRead,
    VtDirectCcc,
    VtBcastCcc,
    VtIbi,
    VtPendingRead,
    VtRstOne,
    VtRstSeveral,
    VtRstAll
  } vt_event_e;
  typedef enum int {
    GrpEmpty,
    GrpSingle,
    GrpPartial,
    GrpOverlapping,
    GrpFull
  } grp_pattern_e;
  // The commands that change a group's members, and those sent to a group address.
  typedef enum int {
    GrpSetgrpa,
    GrpRstgrpa,
    GrpRstgrpab,
    GrpRstdaa,
    GrpWrite,
    GrpDirectSet,
    GrpAddrCcc,
    GrpRead,
    GrpDirectGet
  } grp_cmd_e;
  // How a Controller transfer ended; I2cDataNack is status 9 for an I2C Target.
  typedef enum int {
    EndStop,
    EndRepStart,
    EndNack,
    EndAborted,
    EndError,
    EndI2cDataNack
  } xfer_end_e;
  typedef enum int {
    SeqAck,
    SeqNackAck,
    SeqAllNack
  } retry_seq_e;
  // How the Controller ended a command descriptor: P or Sr (TOC), done (no TOC), or rejected.
  typedef enum int {
    TermStop,
    TermRepStart,
    TermDone,
    TermRejected
  } cmd_term_e;
  typedef enum int {
    PioCmd,
    PioRsp,
    PioIbi,
    PioTx,
    PioRx
  } pio_q_e;
  // A PIO threshold: the least, one that the queue size limits, or another.
  typedef enum int {
    ThldLow,
    ThldMid,
    ThldHigh
  } thld_lvl_e;
  // A DAT access: a read by the Controller, or a write by software while it is idle or busy, or to
  // the entry of the command in progress; a DCT write by the Controller, or a read by software.
  typedef enum int {
    DatHwRead,
    DatSwWriteIdle,
    DatSwWriteBusy,
    DatSwWriteInUse,
    DctHwWrite,
    DctSwRead
  } dat_access_e;
  // HC_CONTROL.ABORT, PIO_CONTROL.ABORT, HC_WARN_CMD_SEQ_STALL and HC_ERR_CMD_SEQ_TIMEOUT.
  typedef enum int {
    AbortHc,
    AbortPio,
    SeqStall,
    SeqTimeout
  } abort_e;
  typedef enum int {
    XferSdr,
    XferI2c,
    XferDdr
  } xfer_kind_e;
  // The stall points (I3C Basic Section 6.10.3); Other is a bit that the Section doesn't allow.
  typedef enum int {
    StallAck,
    StallAckBcast,
    StallWriteParity,
    StallReadTbit,
    StallReadTbitEnd,
    StallDaa,
    StallHdr,
    StallOther,
    StallOtherDaa
  } stall_phase_e;
  // What the Controller did as it ended a stall.
  typedef enum int {
    StallNextCont,
    StallNextStop,
    StallNextSr
  } stall_next_e;
  // How a private transfer to the DUT as Target ended.
  typedef enum int {
    TEndReadByTarget,
    TEndReadSr,
    TEndReadStop,
    TEndWriteSr,
    TEndWriteStop
  } tgt_end_e;
  // What i3c_ccc_limits_cg samples.
  typedef enum int {
    LimSet,
    LimGet,
    LimCap,
    LimXfer
  } lim_sample_e;
  // TARG_RW_LEN.MWL and .MRL, and TARG_IBI_LEN.
  typedef enum int {
    LimMwl,
    LimMrl,
    LimIbi
  } lim_reg_e;
  // The Direct GET formats (I3C Basic 5.1.9.3); Crhdly, Cr and Precr: defining byte 0x91.
  typedef enum int {
    FmtMrl,
    FmtMrlIbi,
    FmtMxds,
    FmtMxdsTurn,
    FmtMxdsCrhdly,
    FmtCaps,
    FmtCapsTestPat,
    FmtCapsCr,
    FmtCapsVt,
    FmtStatus,
    FmtStatusPrecr,
    FmtBcr
  } get_fmt_e;
  typedef enum int {
    LenBelow,
    LenLimitM1,
    LenAtLimit,
    LenLimitP1,
    LenAbove
  } len_vs_lim_e;
  // The events that a Target raises.
  typedef enum int {
    EvIbi,
    EvPrn,
    EvHotJoin,
    EvCtrlRole
  } tgt_event_e;
  // The Controller's own address when a Target wins arbitration.
  typedef enum int {
    OwnNone,
    OwnBcast,
    OwnI3cW,
    OwnI3cR,
    OwnI2cW,
    OwnI2cR
  } own_addr_e;
  // The samples of i3c_tgt_ibi_cg, the bus result of an IBI request, and why IBIs are suspended.
  typedef enum int {
    IbiSend,
    IbiOutcome,
    IbiSuspend
  } tgt_ibi_smp_e;
  typedef enum int {
    IbiLost,
    IbiNacked,
    IbiAcked
  } tgt_ibi_result_e;
  typedef enum int {
    SuspBadVt,
    SuspZeroLen,
    SuspAbort
  } ibi_susp_e;
  // The samples of i3c_reset_action_cg, and the reset detector's actions.
  typedef enum int {
    RstSmpStore,
    RstSmpCmd,
    RstSmpPattern
  } rst_smp_e;
  typedef enum int {
    DetNone,
    DetWake,
    DetPeriph,
    DetTarget,
    DetEscalated
  } rstdet_act_e;
  // The timing fields: CTRL_TIME_*, then from TmDeadBus the INTERVAL_TIME* adjustments.
  typedef enum int {
    TmSpTcas,
    TmSpTcbp,
    TmOdSclHi,
    TmOdSclLo,
    TmPpTchs,
    TmPpTchh,
    TmPpHcext,
    TmSdr0Tcls,
    TmSdr0Tclh,
    TmSdr1Tcls,
    TmSdr1Tclh,
    TmSdr2Tcls,
    TmSdr2Tclh,
    TmSdr3Tcls,
    TmSdr3Tclh,
    TmSdr4Tcls,
    TmSdr4Tclh,
    TmFmpSclHi,
    TmFmpSclLo,
    TmFmSclHi,
    TmFmSclLo,
    TmDeadBus,
    TmCtrlBusAvail,
    TmReadStalled,
    TmTargBusAvail,
    TmTargTrxRst,
    TmTe0Recov,
    TmTargBusIdle,
    TmCommandRetry,
    TmDeadTarg,
    TmDeadCtrl,
    TmPollTargets,
    TmIbiRetry,
    TmCount
  } timing_field_e;
  // A timing field's value; Default is an interval timer with no adjustment.
  typedef enum int {
    TmMin,
    TmMid,
    TmMax,
    TmDefault
  } timing_val_e;
  // The message buffer queue events, and the partition sizes (1 word, 2 to 15, 16 or more).
  typedef enum int {
    BufFull,
    BufEmpty,
    BufWrapW,
    BufWrapR
  } buf_event_e;
  typedef enum int {
    BufSizeOne,
    BufSizeSmall,
    BufSizeLarge
  } buf_size_e;
  // The interrupt groups (i3c_intr instances), and how a source set its status.
  typedef enum int {
    IntrHc,
    IntrPio,
    IntrStbyCr,
    IntrTarg
  } intr_grp_e;
  typedef enum int {
    IntrEvent,
    IntrForce,
    IntrMasked,
    IntrRace
  } intr_how_e;
  // The HDR-DDR faults, and the word or phase of one.
  typedef enum int {
    HdrParity,
    HdrCrc,
    HdrFrame,
    HdrUnsupported
  } hdr_fault_e;
  typedef enum int {
    HdrWordCmd,
    HdrWordData,
    HdrWordCrc,
    HdrWordEntry,
    HdrWordOther
  } hdr_word_e;
  typedef enum int {
    TeExitSr,
    TeExitStop,
    TeExitHdr
  } te_exit_e;
  // DAA methods, throughput kinds, Controller states at disable, and invalid Tx descriptors.
  typedef enum int {
    DaaEntdaa,
    DaaSetdasa,
    DaaSetaasa,
    DaaSetnewda
  } daa_method_e;
  typedef enum int {
    ThpWrite,
    ThpRead,
    ThpDdr,
    ThpB2b
  } thp_kind_e;
  typedef enum int {
    OffIdle,
    OffXfer,
    OffQueued,
    OffIbi
  } off_state_e;
  typedef enum int {
    DescZeroLen,
    DescOverMrl,
    DescPrnNoBcr
  } bad_desc_e;
  // The Controller's command in flight, as the FSM decodes it.
  typedef struct packed {
    i3c_ctrl_cmd_attrs_t a;
    bit                  sdr_priv;   // An SDR private transfer to an I3C Target?
    bit                  i2c_xfer;   // A transfer to an I2C Target?
    logic [1:0]          dat_retry;  // The DAT entry's retry count.
    logic [2:0]          nacks;      // Address NACKs over all tries.
  } ctrl_cmd_t;
  // The FSMs, the Target's CCC and Asynchronous Event logic, and the transceivers.
  `define I3C_COV_TFSM u_core.u_target.u_target_fsm
  `define I3C_COV_TCCC `I3C_COV_TFSM.u_target_ccc
  `define I3C_COV_TAEV `I3C_COV_TFSM.u_async_evt
  `define I3C_COV_CFSM u_core.u_controller.u_ctrl_fsm
  `define I3C_COV_CTRX u_core.u_ctrl_trx
  `define I3C_COV_TTRX u_core.u_targ_trx
  // The Target transceiver's phase; the bus counts as idle from a STOP.
  function automatic targ_phase_e targ_phase();
    if (`I3C_COV_TTRX.stop_det) return TargIdle;
    unique case (`I3C_COV_TTRX.state_q)
      `I3C_COV_TTRX.State_Idle: return TargIdle;
      `I3C_COV_TTRX.State_ArbCont: return TargArbCont;
      `I3C_COV_TTRX.State_ArbCede: return TargArbCede;
      `I3C_COV_TTRX.State_AckAddr, `I3C_COV_TTRX.State_WaitAck: return TargAckAddr;
      `I3C_COV_TTRX.State_RxSDR: begin
        return (`I3C_COV_TTRX.ccc_state_q == CCC_Private) ? TargRxPriv : TargRxCcc;
      end
      `I3C_COV_TTRX.State_TxSDR: return TargTxSdr;
      `I3C_COV_TTRX.State_PreStop, `I3C_COV_TTRX.State_WaitSrP: return TargStop;
      `I3C_COV_TTRX.State_Ignore: return TargIgnore;
      default: return TargHdr;  // The HDR-DDR states.
    endcase
  endfunction
  // Whether reset rst clears queue q (i3c_core fifo_rst).
  function automatic bit rst_clears(rst_type_e rst, int unsigned q);
    bit hci = q inside {FIFO_CmdQ, FIFO_RspQ, FIFO_IBIQ, FIFO_IBIStD, FIFO_TxBuf, FIFO_RxBuf};
    unique case (rst)
      RstHard, RstBufClear: return 1'b1;
      RstCtrlSoft:   return hci;
      RstTargSoft:   return !hci;
      RstCmdQueue:   return q == FIFO_CmdQ;
      RstRespQueue:  return q == FIFO_RspQ;
      RstIbiQueue:   return q inside {FIFO_IBIQ, FIFO_IBIStD};
      RstTxFifo:     return q == FIFO_TxBuf;
      RstRxFifo:     return q == FIFO_RxBuf;
      RstTargTxBuf:  return q inside {[FIFO_TxTarg0 : FIFO_TxTarg3],
                                      [FIFO_TxDTarg0 : FIFO_TxDTarg3]};
      RstTargRxBuf:  return q inside {FIFO_RxTarg, FIFO_RxDTarg};
      RstTargIbiBuf: return q inside {FIFO_IBITarg, FIFO_IBIDTarg};
      RstAsyncEvtQ:  return q == FIFO_AsyncTarg;
      default:       return 1'b0;
    endcase
  endfunction
  // The occupancy of queue i.
  function automatic occ_e queue_occ(int unsigned i);
    if (u_core.fifo_state[i].full) return OccFull;
    return u_core.fifo_state[i].empty ? OccEmpty : OccPartial;
  endfunction
  // The occupancy of PIO queue q, and its PIO_INTR_STATUS threshold event.
  function automatic occ_e pio_occ(pio_q_e q);
    int unsigned fifo[PioRx+1] = '{FIFO_CmdQ, FIFO_RspQ, FIFO_IBIStD, FIFO_TxBuf, FIFO_RxBuf};
    return queue_occ(fifo[q]);
  endfunction
  function automatic bit pio_thld(pio_q_e q);
    bit thlds[PioRx+1] = '{
        u_core.pio_interrupts.cmd_queue_ready,
        u_core.pio_interrupts.resp_ready,
        u_core.pio_interrupts.ibi_status_thld,
        u_core.pio_interrupts.tx_thld,
        u_core.pio_interrupts.rx_thld
    };
    return thlds[q];
  endfunction
  // The level of PIO queue q's threshold. The Command and Response Queue thresholds are clamped
  // to the queue size; a data buffer threshold of N is 2^(N+1) DWORDs, as is its size.
  function automatic thld_lvl_e pio_thld_lvl(pio_q_e q);
    int unsigned val, size;
    unique case (q)
      PioCmd: begin
        val  = u_core.reg2hw_i.queue_thld_ctrl.cmd_empty_buf_thld.q;
        size = u_core.reg2hw_i.command_queue_config.size_val.q;
      end
      PioRsp: begin
        val  = u_core.reg2hw_i.queue_thld_ctrl.resp_buf_thld.q;
        size = u_core.reg2hw_i.response_queue_config.size_val.q;
      end
      PioTx: begin
        val  = u_core.reg2hw_i.data_buffer_thld_ctrl.tx_buf_thld.q;
        size = u_core.reg2hw_i.ctrl_txbuf_config.size_val.q;
      end
      PioRx: begin
        val  = u_core.reg2hw_i.data_buffer_thld_ctrl.rx_buf_thld.q;
        size = u_core.reg2hw_i.ctrl_rxbuf_config.size_val.q;
      end
      default: begin  // The IBI Status Queue has no size in descriptors.
        val  = u_core.reg2hw_i.queue_thld_ctrl.ibi_status_thld.q;
        size = '1;
      end
    endcase
    if (val >= size) return ThldHigh;
    return (val == ((q inside {PioTx, PioRx}) ? 0 : 1)) ? ThldLow : ThldMid;
  endfunction
  // The format of Direct GET ccc of which bytes were read: 0 if i3c_ccc_limits_cg has none.
  function automatic bit get_format(logic [7:0] ccc, bit defb_set, logic [7:0] defb,
                                    int unsigned bytes, output get_fmt_e fmt);
    unique case (ccc)
      GETMRL:  fmt = (bytes >= 3) ? FmtMrlIbi : FmtMrl;
      GETBCR:  fmt = FmtBcr;
      GETMXDS: begin
        if (!defb_set) fmt = (bytes >= 5) ? FmtMxdsTurn : FmtMxds;
        else if (defb == 8'h91) fmt = FmtMxdsCrhdly;
        else return 1'b0;
      end
      GETCAPS: begin
        if (!defb_set) fmt = FmtCaps;
        else if (defb == 8'h5a) fmt = FmtCapsTestPat;
        else if (defb == 8'h91) fmt = FmtCapsCr;
        else if (defb == 8'h93) fmt = FmtCapsVt;
        else return 1'b0;
      end
      GETSTATUS: begin
        if (!defb_set) fmt = FmtStatus;
        else if (defb == 8'h91) fmt = FmtStatusPrecr;
        else return 1'b0;
      end
      default: return 1'b0;
    endcase
    return 1'b1;
  endfunction
  // A length of bytes against the limit lim: below, one under, at, one over or above it.
  function automatic len_vs_lim_e len_vs_lim(int unsigned bytes, int unsigned lim);
    if (bytes + 1 < lim) return LenBelow;
    if (bytes + 1 == lim) return LenLimitM1;
    if (bytes == lim) return LenAtLimit;
    if (bytes == lim + 1) return LenLimitP1;
    return LenAbove;
  endfunction
  // Whether the Target completes an addressing CCC now, and its event; SETDASA and SETNEWDA count
  // elsewhere.
  function automatic bit tgt_addr_ccc();
    return `I3C_COV_TCCC.wr_commit && `I3C_COV_TCCC.ccc inside {SETAASA, RSTDAA, ENTDAA};
  endfunction
  function automatic addr_event_e tgt_addr_ccc_ev();
    return (`I3C_COV_TCCC.ccc == SETAASA) ? AddrSetaasa :
           (`I3C_COV_TCCC.ccc == RSTDAA) ? AddrRstdaa : AddrEntdaa;
  endfunction
  // Whether the Target transceiver ACKs or NACKs an address on this cycle.
  bit tgt_addressed_q;
  always @(posedge clk_i) begin
    tgt_addressed_q <= `I3C_COV_TTRX.state_q inside {`I3C_COV_TTRX.State_ArbCont,
                                                      `I3C_COV_TTRX.State_ArbCede};
  end
  function automatic bit tgt_addr_answer();
    return tgt_addressed_q && `I3C_COV_TTRX.state_q inside {`I3C_COV_TTRX.State_AckAddr,
                                                            `I3C_COV_TTRX.State_WaitSrP};
  endfunction
  // The Virtual Targets with addr in their static or dynamic address register, valid or not.
  function automatic logic [NumTargets-1:0] tgt_addr_vts(logic [6:0] addr);
    logic [NumTargets-1:0] vts;
    for (int unsigned t = 0; t < NumTargets; t++) begin
      vts[t] = u_core.reg2hw_i.targ_addr[t].static_addr.q == addr ||
               u_core.reg2hw_i.targ_addr[t].dynamic_addr.q == addr;
    end
    return vts;
  endfunction
  // Whether the Target FSM passes the winner of its arbitration to the transceiver on this cycle.
  function automatic bit tgt_arb_issue();
    return `I3C_COV_TFSM.enable_i && !`I3C_COV_TFSM.sw_reset_i && `I3C_COV_TFSM.ibi_arb_valid &&
           !`I3C_COV_TFSM.ibi_completion && !`I3C_COV_TFSM.ibi_consume_data &&
           (`I3C_COV_TFSM.arb_toggle_o == `I3C_COV_TFSM.prev_arb_toggle);
  endfunction
  // The members of group slot g: none, one, some, all, or shared with another slot.
  function automatic grp_pattern_e grp_pattern(int unsigned g);
    logic [NumTargets-1:0] members = u_core.reg2hw_i.targ_group[g].targets.q[NumTargets-1:0];
    logic [NumTargets-1:0] others = '0;
    for (int unsigned h = 0; h < i3c_pkg::NumGroups; h++) begin
      if (h != g) others |= u_core.reg2hw_i.targ_group[h].targets.q[NumTargets-1:0];
    end
    if (members == '0) return GrpEmpty;
    if (&members) return GrpFull;
    if (|(members & others)) return GrpOverlapping;
    return ($countones(members) == 1) ? GrpSingle : GrpPartial;
  endfunction
  // The command of a transfer to a group address. An Sr keeps a Direct CCC going (CCC_SegAddr).
  function automatic grp_cmd_e grp_xfer_cmd();
    if (`I3C_COV_TTRX.ccc_state_q != CCC_SegAddr) begin
      return `I3C_COV_TTRX.trans.rnw ? GrpRead : GrpWrite;
    end
    if (`I3C_COV_TTRX.trans.rnw) return GrpDirectGet;
    return (`I3C_COV_TTRX.trans.cmd inside {SETDASA, SETNEWDA,
                                            SETGRPA}) ? GrpAddrCcc : GrpDirectSet;
  endfunction
  // The group slots with address addr, empty or not.
  function automatic logic [i3c_pkg::NumGroups-1:0] grp_slots(logic [6:0] addr);
    logic [i3c_pkg::NumGroups-1:0] slots;
    for (int unsigned g = 0; g < i3c_pkg::NumGroups; g++) begin
      slots[g] = (u_core.reg2hw_i.targ_group[g].group_addr.q == addr);
    end
    return slots;
  endfunction
  // Whether a Controller stall counts, from its last request (not a START, STOP or HDR unit), and
  // its phase.
  function automatic bit ctrl_stall_counts();
    return `I3C_COV_CTRX.req_q.req inside {CReqType_Address, CReqType_ArbAddr, CReqType_DynAddr,
                                           CReqType_ArbDAA, CReqType_SDRBytes, CReqType_AckNack};
  endfunction
  function automatic stall_phase_e ctrl_stall_phase();
    case (`I3C_COV_CTRX.req_q.req)
      // ENTDAA reads the Target's 8 bytes as two units; the assigned address follows the second.
      CReqType_Address, CReqType_ArbAddr, CReqType_DynAddr: return StallAck;
      CReqType_ArbDAA: return (`I3C_COV_CFSM.ccc_idx == 4'h2) ? StallDaa : StallOtherDaa;
      // A byte stalls at its ninth bit: the parity bit, or the T-bit.
      CReqType_SDRBytes: return `I3C_COV_CTRX.req_q.rx ? StallReadTbit : StallWriteParity;
      default: return StallOther;
    endcase
  endfunction
  // The phase at which SCL holds the Target transceiver: StallOther if the Controller may not
  // stall there.
  function automatic stall_phase_e tgt_stall_phase();
    // A data byte stalls only at its ninth bit, its last_bit.
    if (`I3C_COV_TTRX.state_q inside {`I3C_COV_TTRX.State_RxSDR, `I3C_COV_TTRX.State_TxSDR} &&
        !`I3C_COV_TTRX.last_bit) begin
      return StallOther;
    end
    case (`I3C_COV_TTRX.state_q)
      `I3C_COV_TTRX.State_AckAddr: begin
        return (`I3C_COV_TTRX.trans.targ_id == TargIDBroadcast) ? StallAckBcast : StallAck;
      end
      `I3C_COV_TTRX.State_RxSDR: return StallWriteParity;
      `I3C_COV_TTRX.State_TxSDR: return `I3C_COV_TTRX.sda_i[0] ? StallReadTbit : StallReadTbitEnd;
      `I3C_COV_TTRX.State_TxPreDDR, `I3C_COV_TTRX.State_TxDataDDR,
      `I3C_COV_TTRX.State_TxCRCDDR, `I3C_COV_TTRX.State_TxNACKDDR,
      `I3C_COV_TTRX.State_RxCmdDDR, `I3C_COV_TTRX.State_RxPreDDR,
      `I3C_COV_TTRX.State_RxDataDDR, `I3C_COV_TTRX.State_RxCRCDDR,
      `I3C_COV_TTRX.State_RxRsvdDDR:
      return StallHdr;
      default: return StallOther;
    endcase
  endfunction
  // Whether the Controller's command is a private SDR or I2C transfer.
  function automatic bit ctrl_priv();
    return `I3C_COV_CFSM.cmd_attrs.attr inside {CmdAttr_RegTransfer, CmdAttr_ImmTransfer} &&
           !`I3C_COV_CFSM.cmd_attrs.is_ccc && !`I3C_COV_CFSM.cmd_attrs.ddr;
  endfunction
  // Timing field f; an INTERVAL_TIME adjustment is signed.
  function automatic int timing_field(timing_field_e f);
    i3c_reg_pkg::i3c_reg2hw_t r = u_core.reg2hw_i;
    int v[TmCount] = '{
        r.ctrl_time_sp.tcas_div2.q,
        r.ctrl_time_sp.tcbp_div2.q,
        r.ctrl_time_od.sclhi_div2.q,
        r.ctrl_time_od.scllo_div2.q,
        r.ctrl_time_pp.tchs.q,
        r.ctrl_time_pp.tchh.q,
        r.ctrl_time_pp.hcext.q,
        r.ctrl_time_sdr0.tcls.q,
        r.ctrl_time_sdr0.tclh.q,
        r.ctrl_time_sdr1.tcls.q,
        r.ctrl_time_sdr1.tclh.q,
        r.ctrl_time_sdr2.tcls.q,
        r.ctrl_time_sdr2.tclh.q,
        r.ctrl_time_sdr3.tcls.q,
        r.ctrl_time_sdr3.tclh.q,
        r.ctrl_time_sdr4.tcls.q,
        r.ctrl_time_sdr4.tclh.q,
        r.ctrl_time_fmp.sclhi_div2.q,
        r.ctrl_time_fmp.scllo_div2.q,
        r.ctrl_time_fm.sclhi_div2.q,
        r.ctrl_time_fm.scllo_div2.q,
        $signed(r.interval_time0.dead_bus.q),
        $signed(r.interval_time0.ctrl_bus_avail.q),
        $signed(r.interval_time0.read_stalled.q),
        $signed(r.interval_time0.targ_bus_avail.q),
        $signed(r.interval_time1.targ_trx_rst.q),
        $signed(r.interval_time1.te0_recov.q),
        $signed(r.interval_time1.targ_bus_idle.q),
        $signed(r.interval_time1.command_retry.q),
        $signed(r.interval_time2.dead_targ.q),
        $signed(r.interval_time2.dead_ctrl.q),
        $signed(r.interval_time2.poll_targets.q),
        $signed(r.interval_time2.ibi_retry.q)
    };
    return v[f];
  endfunction

  // Bin lists and coverpoints that several covergroups share.
  `define I3C_COV_DIR_BINS                                                                         \
    bins write = {1'b0};                                                                           \
    bins read  = {1'b1};
  `define I3C_COV_LEN_BINS                                                                         \
    bins zero  = {0};                                                                              \
    bins one   = {1};                                                                              \
    bins short = {[2:4]};                                                                          \
    bins mid   = {[5:16]};                                                                         \
    bins long  = {[17:255]};                                                                       \
    bins max   = {[256:$]};
  // The Controller FSM states, in the groups that i3c_controller_pkg lists them in.
  `define I3C_COV_CTRL_PHASE_BINS                                                                  \
    bins idle     = {Inactive, Idle};                                                              \
    bins setup    = {CmdBegin, DATCapt, CmdDecode};                                                \
    bins header   = {StartSDR, StopSDR, RepStSDR, RepStPriv, CmdAddr, CmdArb, WaitArb, WaitAckb};  \
    bins data     = {TxData, RxData};                                                              \
    bins hdr      = {EnterDDR, ExitHDR, ReStHDR, CmdWord, TxCRC, RxCRC};                           \
    bins ccc      = {CCC};                                                                         \
    bins ibi      = {SendAckb, IBICheck, IBIRxData, IBIRxWait, HotJoin, CRR};                      \
    bins targ_rst = {TargRst};                                                                     \
    bins direct   = {DirectDrv};                                                                   \
    bins error    = {CmdDecErr, ErrFatal};
  // The CCCs that both roles support. A CCC's code gives its form: broadcast below 0x80.
  `define I3C_COV_CCCS                                                                             \
    ENECB, ENEC, DISECB, DISEC, ENTAS0B, ENTAS0, ENTAS1B, ENTAS1, ENTAS2B, ENTAS2, ENTAS3B,        \
    ENTAS3, SETMWLB, SETMWL, SETMRLB, SETMRL, RSTACTB, RSTACT, RSTGRPAB, RSTGRPA, ENDXFERB,        \
    ENDXFER, RSTDAA, ENTDAA, SETAASA, SETDASA, SETNEWDA, SETGRPA, GETMWL, GETMRL, GETPID,          \
    GETBCR, GETDCR, GETSTATUS, GETCAPS, GETMXDS
  // Each RSTACT defining byte, and the other CCCs that take a defining byte, sent with one.
  `define I3C_COV_DEFB_CPS                                                                         \
    cp_rstact_defb: coverpoint defb iff (has_defb && ccc inside {RSTACTB, RSTACT}) {               \
      bins defb[] = {[RstAct_NoReset : RstAct_VirtualTargDet],                                     \
                     [RstAct_ResetPeriphTime : RstAct_VirtTargIndican]};                           \
    }                                                                                              \
    cp_defb_present: coverpoint ccc iff (has_defb) {                                               \
      bins with_defb[] = {ENDXFERB, ENDXFER, GETCAPS, GETMXDS};                                    \
    }
  // The CMD_ATTR values; U_ is [] to count each undefined value apart.
  `define I3C_COV_ATTR_BINS(U_)                                                                    \
    bins reg_xfer    = {CmdAttr_RegTransfer};                                                      \
    bins imm_xfer    = {CmdAttr_ImmTransfer};                                                      \
    bins addr_assign = {CmdAttr_AddrAssignment};                                                   \
    bins combo       = {CmdAttr_ComboTransfer};                                                    \
    bins undefined U_ = {[3'h4:3'h6]};                                                             \
    bins internal    = {CmdAttr_InternalCtrl};
  // The limits of ClkFreq in MHz (integration_notes.md) and Earl Grey's; and a time in us.
  `define I3C_COV_CLK_BINS                                                                         \
    bins min       = {50};                                                                         \
    bins earl_grey = {96};                                                                         \
    bins max       = {1500};
  `define I3C_COV_US_BINS                                                                          \
    bins under_1us   = {0};                                                                        \
    bins under_10us  = {[1:9]};                                                                    \
    bins under_100us = {[10:99]};                                                                  \
    bins longer      = {[100:$]};
  // The DUT parameters of the build under test (testplan: i3c_config_cg).
  covergroup i3c_config_cg with function sample (
      bit primary_ctrl,
      bit target,
      int unsigned num_targets,
      int unsigned clk_freq_mhz,
      bit half_cycle_scl,
      bit sw_direct_msg_buf,
      bit sw_dir_en_ifetch,
      bit target_ext
  );
    cp_role: coverpoint {primary_ctrl, target} {ignore_bins no_role = {2'b00};}
    cp_num_targets: coverpoint num_targets iff (target) {
      bins num[] = {[1 : i3c_reg_pkg::MaxTargets]};
    }
    cp_clk_freq_mhz: coverpoint clk_freq_mhz {`I3C_COV_CLK_BINS}
    cp_half_cycle_scl: coverpoint half_cycle_scl;
    cp_sw_direct_msg_buf: coverpoint sw_direct_msg_buf;
    cp_sw_dir_en_ifetch: coverpoint sw_dir_en_ifetch iff (sw_direct_msg_buf);
    cp_target_ext: coverpoint target_ext iff (target);
  endgroup : i3c_config_cg
  // Each reset in each role, crossed with the phase, and each queue it clears with its occupancy.
  covergroup i3c_reset_cg with function sample (
      rst_type_e rst, bit [1:0] role, i3c_ctrl_fsm_state_e ctrl_st, targ_phase_e targ_ph,
      int unsigned q, occ_e occ
  );
    cp_rst: coverpoint rst;
    // The roles enabled: {Controller, Target}.
    cp_role: coverpoint role {
      // Software enables one role at a time (design_parameters.md).
      ignore_bins both = {2'b11};
    }
    cp_ctrl_phase: coverpoint ctrl_st iff (role == 2'b10) {`I3C_COV_CTRL_PHASE_BINS}
    cp_targ_phase: coverpoint targ_ph iff (role == 2'b01);
    cp_queue: coverpoint q {
      bins queue[] = {[0 : FIFO_Count - 1]};
      // The Tx queues of Virtual Targets that the build doesn't have.
      ignore_bins no_vt = {[FIFO_TxTarg0:FIFO_TxTarg3], [FIFO_TxDTarg0:FIFO_TxDTarg3]}
                          with (item % i3c_reg_pkg::MaxTargets >= NumTargets);
    }
    cp_occ: coverpoint occ;
    cr_rst_role: cross cp_rst, cp_role{
      // BUFFER_CONTROL.CLEAR is for use only while both roles are disabled.
      ignore_bins buf_clear_enabled = binsof(cp_rst) intersect {RstBufClear} &&
                                      !binsof(cp_role) intersect {
        2'b00
      };
    }
    cr_rst_ctrl_phase: cross cp_rst, cp_ctrl_phase{
      ignore_bins buf_clear = binsof (cp_rst) intersect {RstBufClear};
    }
    cr_rst_targ_phase: cross cp_rst, cp_targ_phase{
      ignore_bins buf_clear = binsof (cp_rst) intersect {RstBufClear};
    }
    cr_rst_queue_occ: cross cp_rst, cp_queue, cp_occ{
      // A queue that the reset does not clear.
      ignore_bins not_cleared = cr_rst_queue_occ with (!rst_clears(cp_rst, cp_queue));
    }
  endgroup : i3c_reset_cg
  // Each addressing CCC and reset of a Virtual Target, crossed with its address state.
  covergroup i3c_tgt_addr_cg with function sample (addr_event_e ev, bit [1:0] addr_valid);
    cp_event: coverpoint ev;
    // TARG_ADDR {DYNAMIC_ADDR_VALID, STATIC_ADDR_VALID}.
    cp_state: coverpoint addr_valid {
      bins no_addr = {2'b00}; bins static_addr = {2'b01}; wildcard bins dynamic_addr = {2'b1?};
    }
    cr_event_state: cross cp_event, cp_state;
  endgroup : i3c_tgt_addr_cg
  // Each Virtual Target crossed with each operation and reset scope, and its contenders.
  covergroup i3c_virtual_target_cg with function sample (
      int unsigned vt, vt_event_e ev, int unsigned n_req = 0, logic [2:0] mix = '0
  );
    cp_vt: coverpoint vt {bins vt[] = {[0 : NumTargets - 1]};}
    cp_op: coverpoint ev {
      bins op[] = {VtPrivWrite, VtGroupWrite, VtPrivRead, VtDirectCcc, VtBcastCcc, VtIbi,
                   VtPendingRead};
    }
    cp_rst_scope: coverpoint ev {bins scope[] = {VtRstOne, VtRstSeveral, VtRstAll};}
    cp_contenders: coverpoint n_req iff (ev inside {VtIbi, VtPendingRead}) {
      bins one = {1}; bins two = {2}; bins more = {[3 : $]};
    }
    // The kinds of request that lost to an IBI; a Pending Read only beats other Pending Reads.
    cp_mix: coverpoint mix iff (ev == VtIbi) {
      bins ibi_prn    = {3'b101};
      bins ibi_hj     = {3'b110};
      bins ibi_hj_prn = {3'b111};
    }
    cr_vt_op: cross cp_vt, cp_op;
    cr_vt_rst_scope: cross cp_vt, cp_rst_scope;
    // The fixed-priority arbiter: an IBI that beat others, or a Pending Read that beat others.
    cr_op_contenders: cross cp_op, cp_contenders {
      // Only the arbitration samples carry a contender count.
      ignore_bins no_arb = !binsof (cp_op) intersect {VtIbi, VtPendingRead};
    }
  endgroup : i3c_virtual_target_cg
  // Each group slot crossed with its members before each command.
  covergroup i3c_group_cg with function sample (
      int unsigned slot, grp_pattern_e pat, grp_cmd_e cmd, bit ack = 1'b1
  );
    cp_slot: coverpoint slot {bins slot[] = {[0 : i3c_pkg::NumGroups - 1]};}
    cp_pat: coverpoint pat iff (slot < i3c_pkg::NumGroups) {
      // With two Virtual Targets, several members are all of them.
      ignore_bins no_partial = {GrpPartial} with (NumTargets < 3);
    }
    cp_cmd: coverpoint cmd iff (slot < i3c_pkg::NumGroups);
    // SETGRPA of a new group when every slot already holds one.
    cp_no_slot: coverpoint slot iff (cmd == GrpSetgrpa) {bins no_slot = {i3c_pkg::NumGroups};}
    // The Target's answer to a group address.
    cp_ack: coverpoint ack iff (cmd inside {GrpWrite, GrpRead, GrpDirectSet, GrpDirectGet,
                                            GrpAddrCcc});
    cr_cmd_ack: cross cp_cmd, cp_ack {
      // The CCCs that change a slot are sampled only once they are ACKed and done.
      ignore_bins committed = binsof (cp_cmd) intersect {GrpSetgrpa, GrpRstgrpa, GrpRstgrpab,
                                                         GrpRstdaa};
      // Group Addresses accept only Writes.
      ignore_bins read_ack = binsof (cp_cmd) intersect {GrpRead, GrpDirectGet} &&
                             binsof (cp_ack) intersect {1'b1};
    }
    cr_slot_pat_cmd: cross cp_slot, cp_pat, cp_cmd{
      // A reset counts only for the slots that hold a Virtual Target it addresses.
      ignore_bins rst_empty = binsof (cp_pat) intersect {GrpEmpty} && binsof (cp_cmd) intersect {
        GrpRstgrpa, GrpRstgrpab, GrpRstdaa
      };
    }
  endgroup : i3c_group_cg
  // Each SDR private transfer of the Controller.
  covergroup i3c_ctrl_sdr_xfer_cg with function sample (
      bit rnw, int unsigned len, xfer_end_e ending, i3c_xfer_mode_e mode
  );
    cp_dir: coverpoint rnw {`I3C_COV_DIR_BINS}
    cp_len: coverpoint len {`I3C_COV_LEN_BINS}
    cp_end: coverpoint ending {ignore_bins i2c = {EndI2cDataNack};}
    cp_speed: coverpoint mode {bins sdr[] = {[XferMode_SDR0 : XferMode_SDR4]};}
    cr_dir_len: cross cp_dir, cp_len;
    cr_dir_end: cross cp_dir, cp_end;
    // A read runs at the Target's timing for the mode as well.
    cr_speed_dir: cross cp_speed, cp_dir;
  endgroup : i3c_ctrl_sdr_xfer_cg
  // Each phase at which the Controller stalls SCL, crossed with the duration and what followed;
  // and, at the end of a command, its longest T-bit stall of 100 us or more with how it ended.
  covergroup i3c_ctrl_stall_cg with function sample (
      stall_phase_e phase, int unsigned cycles, stall_next_e next = StallNextCont,
      bit at_end = 1'b0, xfer_end_e ending = EndStop
  );
    cp_phase: coverpoint phase iff (!at_end) {
      bins phase[] = {StallAck, StallWriteParity, StallReadTbit, StallDaa};
    }
    cp_other: coverpoint phase iff (!at_end) {
      bins acknack = {StallOther};
      bins daa     = {StallOtherDaa};
    }
    // Either side of 100 us (I3C Basic Table 112), up to the 15 ms limit, and past it.
    cp_duration: coverpoint cycles iff (!at_end) {
      bins short      = {[1 : Stall100UsCyc - 1]};
      bins long       = {[Stall100UsCyc : Stall1MsCyc - 1]};
      bins very_long  = {[Stall1MsCyc : StallMaxCyc]};
      bins over_limit = {[StallMaxCyc + 1 : $]};
    }
    cp_next: coverpoint next iff (!at_end);
    cr_phase_duration: cross cp_phase, cp_duration;
    cr_phase_next: cross cp_phase, cp_next;
    cp_tbit_duration: coverpoint cycles iff (at_end) {
      bins long       = {[Stall100UsCyc : Stall1MsCyc - 1]};
      bins very_long  = {[Stall1MsCyc : StallMaxCyc]};
      bins over_limit = {[StallMaxCyc + 1 : $]};
    }
    cp_end: coverpoint ending iff (at_end) {ignore_bins i2c = {EndI2cDataNack};}
    cr_tbit_duration_end: cross cp_tbit_duration, cp_end;
  endgroup : i3c_ctrl_stall_cg
  // Each phase at which the Controller stalls the DUT as Target (2 us or more), and the duration.
  covergroup i3c_tgt_stall_cg with function sample (stall_phase_e phase, int unsigned cycles);
    cp_phase: coverpoint phase {ignore_bins other = {StallOther, StallOtherDaa};}
    cp_duration: coverpoint cycles {
      bins short = {[StallMinCyc : Stall100UsCyc - 1]};
      bins long = {[Stall100UsCyc : StallMaxCyc]};
    }
    cr_phase_duration: cross cp_phase, cp_duration;
  endgroup : i3c_tgt_stall_cg
  // Each private SDR transfer to the DUT as Target, with its queue's occupancy as it starts.
  covergroup i3c_tgt_sdr_xfer_cg with function sample (
      bit rnw, int unsigned len, occ_e service, tgt_end_e ending
  );
    cp_dir: coverpoint rnw {`I3C_COV_DIR_BINS}
    cp_len: coverpoint len {`I3C_COV_LEN_BINS}
    cp_service: coverpoint service;
    cp_end: coverpoint ending;
    cr_dir_len: cross cp_dir, cp_len;
    // A write fills the Rx queue; a read empties the Virtual Target's Tx queue.
    cr_dir_service: cross cp_dir, cp_service;
  endgroup : i3c_tgt_sdr_xfer_cg
  // Each transfer of the Controller to an I2C Target.
  covergroup i3c_i2c_xfer_cg with function sample (
      logic [2:0] mode, bit rnw, xfer_end_e ending, int unsigned len = 0
  );
    cp_speed: coverpoint mode {bins fm = {XferMode_I2CFM}; bins fm_plus = {XferMode_I2CFMPlus};}
    cp_dir: coverpoint rnw {`I3C_COV_DIR_BINS}
    cp_nack: coverpoint ending {
      bins none = {EndStop, EndRepStart}; bins address = {EndNack}; bins data = {EndI2cDataNack};
    }
    cp_len: coverpoint len {`I3C_COV_LEN_BINS}
    cr_speed_dir_nack: cross cp_speed, cp_dir, cp_nack {
      // An I2C read ends with the Controller's NACK of its last byte, which is no error.
      ignore_bins read_data = binsof (cp_dir.read) && binsof (cp_nack.data);
    }
    cr_dir_len: cross cp_dir, cp_len;
  endgroup : i3c_i2c_xfer_cg
  // Each CCC that the Controller sends, crossed with the outcome.
  covergroup i3c_ctrl_ccc_cg with function sample (
      i3c_ccc_e ccc, bit has_defb, logic [7:0] defb, xfer_end_e ending
  );
    cp_ccc: coverpoint ccc {bins ccc[] = {`I3C_COV_CCCS, SETROUTE};}
    cp_outcome: coverpoint ending {
      bins ok = {EndStop, EndRepStart}; bins nack = {EndNack}; bins error = {EndAborted, EndError};
    }
    cr_ccc_outcome: cross cp_ccc, cp_outcome;
    `I3C_COV_DEFB_CPS
    cp_form: coverpoint i3c_pkg::broadcast_ccc(ccc) {bins direct = {1'b0}; bins bcast = {1'b1};}
    cp_term: coverpoint ending iff (ending inside {EndStop, EndRepStart}) {
      bins stop = {EndStop}; bins sr = {EndRepStart};
    }
    // Only an HDR-DDR read can end with a parity or CRC-5 error.
    cp_fail: coverpoint ending {bins aborted = {EndAborted}; bins error = {EndError};}
    cr_form_term: cross cp_form, cp_term;
    cr_rstact_outcome: cross cp_rstact_defb, cp_outcome;
  endgroup : i3c_ctrl_ccc_cg
  // Each CCC that the DUT as Target supports, crossed with its ACK.
  covergroup i3c_tgt_ccc_cg with function sample (
      i3c_ccc_e ccc, bit has_defb, logic [7:0] defb, bit ack
  );
    cp_ccc: coverpoint ccc {bins ccc[] = {`I3C_COV_CCCS, ENTTM, ENTHDR0};}
    cp_outcome: coverpoint ack;
    cr_ccc_outcome: cross cp_ccc, cp_outcome{
      // A broadcast CCC is sampled as it completes, so always as ACKed.
      ignore_bins bcast_nack = binsof(cp_ccc) intersect {[ENECB : MLANEB]} &&
                               binsof(cp_outcome) intersect {
        1'b0
      };
    }
    `I3C_COV_DEFB_CPS
    // ENTTM's defining byte: 8'h00 leaves test mode, 8'h01 enters it, any other is ignored.
    cp_enttm_defb: coverpoint defb iff (has_defb && ccc == ENTTM) {
      bins exit    = {8'h00};
      bins enter   = {8'h01};
      bins ignored = {[8'h02 : 8'hff]};
    }
    // A Direct CCC that the Target does not support: it ignores the CCC, so NACKs the address.
    cp_unsupported: coverpoint ack iff (!i3c_pkg::broadcast_ccc(ccc) &&
                                        !(ccc inside {`I3C_COV_CCCS, ENTTM, ENTHDR0})) {
      bins nack = {1'b0};
    }
  endgroup : i3c_tgt_ccc_cg
  // Each Direct CCC of the Controller, crossed with the DAT retry count and the Target's answers.
  covergroup i3c_ccc_retry_cg with function sample (
      bit get, logic [1:0] dat_retry, retry_seq_e seq, int unsigned nacks = 0
  );
    cp_kind: coverpoint get;
    cp_dat: coverpoint dat_retry {bins cnt[] = {[0 : 3]};}
    cp_seq: coverpoint seq;
    cr_retry: cross cp_kind, cp_dat, cp_seq;
    cp_nacks: coverpoint nacks {bins n[] = {[0 : 4]};}
    // NACKs before the end: up to one more than the retries the DAT allows.
    cr_dat_nacks: cross cp_dat, cp_nacks {
      ignore_bins over0 = binsof (cp_dat) intersect {0} && binsof (cp_nacks) intersect {[2 : 4]};
      ignore_bins over1 = binsof (cp_dat) intersect {1} && binsof (cp_nacks) intersect {[3 : 4]};
      ignore_bins over2 = binsof (cp_dat) intersect {2} && binsof (cp_nacks) intersect {4};
    }
  endgroup : i3c_ccc_retry_cg
  // The Target's limits: SETMWL/SETMRL, GET formats, capability bits, transfers at the limits.
  covergroup i3c_ccc_limits_cg with function sample (
      lim_sample_e smp,
      lim_reg_e lim = LimMwl,
      int unsigned value = 0,
      get_fmt_e fmt = FmtMrl,
      int unsigned cap_bit = 0,
      bit cap_val = 1'b0,
      bit rnw = 1'b0,
      len_vs_lim_e len = LenBelow,
      bit bcr_ibi = 1'b0,
      bit tgt_end = 1'b0
  );
    cp_set_reg: coverpoint lim iff (smp == LimSet);
    cp_set_value: coverpoint value iff (smp == LimSet) {
      bins zero = {0}; bins one = {1}; bins mid = {[2 : 16'hfffe]}; bins max = {16'hffff};
    }
    cr_set: cross cp_set_reg, cp_set_value;
    cp_get_fmt: coverpoint fmt iff (smp == LimGet);
    // The BCR bits, and GETCAP1's HDR-DDR bit.
    cp_cap_bit: coverpoint cap_bit iff (smp == LimCap) {
      bins bcr[] = {[0 : 7]}; bins hdr_ddr = {8};
    }
    cp_cap_val: coverpoint cap_val iff (smp == LimCap);
    cr_cap: cross cp_cap_bit, cp_cap_val;
    cp_xfer_dir: coverpoint rnw iff (smp == LimXfer) {`I3C_COV_DIR_BINS}
    cp_xfer_len: coverpoint len iff (smp == LimXfer);
    cr_xfer: cross cp_xfer_dir, cp_xfer_len;
    // GETMRL returns its IBI byte only when BCR[2] says the Target has an IBI payload.
    cp_mrl_fmt: coverpoint fmt iff (smp == LimGet) {
      bins mrl = {FmtMrl}; bins mrl_ibi = {FmtMrlIbi};
    }
    cp_bcr_ibi: coverpoint bcr_ibi iff (smp == LimGet && fmt inside {FmtMrl, FmtMrlIbi});
    cr_mrl_bcr: cross cp_mrl_fmt, cp_bcr_ibi {
      ignore_bins no_ibi_byte = binsof (cp_mrl_fmt.mrl_ibi) && binsof (cp_bcr_ibi) intersect {0};
    }
    // Whether the Target ended a read with its T-bit.
    cp_rd_end: coverpoint tgt_end iff (smp == LimXfer && rnw);
    cr_rd_len_end: cross cp_xfer_len, cp_rd_end;
  endgroup : i3c_ccc_limits_cg
  // Each DAT entry crossed with its access, and each DCT entry.
  covergroup i3c_dat_dct_cg with function sample (bit dct, int unsigned idx, dat_access_e acc);
    cp_dat: coverpoint idx iff (!dct) {bins entry[] = {[0 : i3c_pkg::NumDATEntries - 1]};}
    cp_dat_access: coverpoint acc iff (!dct) {
      bins acc[] = {DatHwRead, DatSwWriteIdle, DatSwWriteBusy, DatSwWriteInUse};
    }
    cr_dat_access: cross cp_dat, cp_dat_access;
    cp_dct: coverpoint idx iff (dct) {bins entry[] = {[0 : i3c_pkg::NumDCTEntries - 1]};}
    cp_dct_access: coverpoint acc iff (dct) {
      bins hw_write = {DctHwWrite}; bins sw_read = {DctSwRead};
    }
  endgroup : i3c_dat_dct_cg
  // Each command descriptor type crossed with its kind, mode and ending.
  covergroup i3c_cmd_desc_cg with function sample (
      logic [2:0] attr, bit xfer, bit is_ccc, logic [2:0] mode, cmd_term_e term,
      logic [2:0] dtt = '0, logic [1:0] combo = '0
  );
    cp_attr: coverpoint attr {`I3C_COV_ATTR_BINS([])}
    cp_xfer_attr: coverpoint attr iff (xfer) {
      bins reg_xfer = {CmdAttr_RegTransfer};
      bins imm_xfer = {CmdAttr_ImmTransfer};
      bins combo = {CmdAttr_ComboTransfer};
    }
    cp_kind: coverpoint is_ccc iff (xfer);
    cp_mode: coverpoint mode iff (xfer) {bins mode[] = {[0 : 7]};}
    cp_term: coverpoint term;
    // An Immediate command's Data Transfer Type: 0-4 data bytes, or a Defining Byte and 0-2.
    cp_imm_dtt: coverpoint dtt iff (xfer && attr == CmdAttr_ImmTransfer) {bins dtt[] = {[0 : 7]};}
    // A Combo command's {RnW, 16-bit sub-offset}.
    cp_combo: coverpoint combo iff (xfer && attr == CmdAttr_ComboTransfer) {
      bins wr_8b = {2'b00};
      bins wr_16b = {2'b01};
      bins rd_8b = {2'b10};
      bins rd_16b = {2'b11};
    }
    cr_kind_mode: cross cp_kind, cp_mode;
    cr_xfer_kind: cross cp_xfer_attr, cp_kind{
      // A Combo command is a private transfer.
      ignore_bins combo_ccc = binsof (cp_xfer_attr.combo) && binsof (cp_kind) intersect {
        1'b1
      };
    }
    cr_xfer_mode: cross cp_xfer_attr, cp_mode;
    cr_attr_term: cross cp_attr, cp_term{
      ignore_bins undef_run = binsof (cp_attr.undefined) && !binsof (cp_term) intersect {
        TermRejected
      };
      ignore_bins xfer_done = binsof(cp_attr) intersect {CmdAttr_RegTransfer, CmdAttr_ImmTransfer,
                                                         CmdAttr_ComboTransfer} &&
                              binsof(cp_term) intersect {
        TermDone
      };
      ignore_bins other_toc = binsof(cp_attr) intersect {CmdAttr_AddrAssignment,
                                                         CmdAttr_InternalCtrl} &&
                              binsof(cp_term) intersect {
        TermStop, TermRepStart
      };
    }
  endgroup : i3c_cmd_desc_cg
  // Each response status crossed with the command type, and WROC with the outcome and posting.
  covergroup i3c_resp_status_cg with function sample (
      logic [3:0] status, logic [2:0] attr, bit wroc, bit posted, bit full, bit ddr = 1'b0
  );
    // 0xB is reserved (HCI Table 146).
    cp_status: coverpoint status {
      bins status[] = {[4'h0 : 4'hA], 4'hC, 4'hD};
    }
    cp_attr: coverpoint attr {`I3C_COV_ATTR_BINS()}
    cp_wroc: coverpoint wroc iff (attr != CmdAttr_InternalCtrl);
    cp_ok: coverpoint status {bins success = {4'h0}; bins failure = {[4'h1 : 4'hF]};}
    cp_posted: coverpoint posted;
    cp_full: coverpoint full iff (posted);
    cp_ddr: coverpoint ddr;
    cr_status_ddr: cross cp_status, cp_ddr{
      // Only HDR-DDR carries a CRC.
      ignore_bins sdr_crc = binsof (cp_status) intersect {4'h1} && binsof (cp_ddr) intersect {1'b0};
    }
    cr_ok_full: cross cp_ok, cp_full{
      // A WROC command starts only with room for its response; other successes are dropped.
      ignore_bins success_full = binsof (cp_ok.success) && binsof (cp_full) intersect {1'b1};
    }
    cr_status_attr: cross cp_status, cp_attr{
      // An undefined command type is always rejected with NOT_SUPPORTED.
      ignore_bins undef = binsof (cp_attr.undefined) && !binsof (cp_status) intersect {
        4'hA
      };
    }
    cr_wroc_ok_posted: cross cp_wroc, cp_ok, cp_posted{
      // Only a successful write with WROC clear is dropped.
      ignore_bins fail_dropped = binsof (cp_ok.failure) && binsof (cp_posted) intersect {
        1'b0
      };
      ignore_bins wroc_dropped = binsof (cp_wroc) intersect {1'b1} && binsof (cp_posted) intersect {
        1'b0
      };
    }
  endgroup : i3c_resp_status_cg
  // Each PIO queue crossed with its occupancy and threshold, and the bytes in a last data word.
  covergroup i3c_pio_queue_cg with function sample (
      pio_q_e q, occ_e occ = OccEmpty, bit thld = 1'b0, bit tail = 1'b0, logic [1:0] bytes = '0,
      thld_lvl_e lvl = ThldLow
  );
    cp_q: coverpoint q iff (!tail);
    cp_occ: coverpoint occ iff (!tail);
    cp_thld: coverpoint thld iff (!tail);
    cr_q_occ_thld: cross cp_q, cp_occ, cp_thld{
      // A threshold needs at least one used (Rsp, IBI, Rx) or free (Cmd, Tx) entry.
      ignore_bins none_used = binsof(cp_q) intersect {PioRsp, PioIbi, PioRx} &&
                              binsof(cp_occ) intersect {OccEmpty} &&
                              binsof(cp_thld) intersect {
        1'b1
      };
      ignore_bins none_free = binsof(cp_q) intersect {PioCmd, PioTx} &&
                              binsof(cp_occ) intersect {OccFull} &&
                              binsof(cp_thld) intersect {
        1'b1
      };
    }
    cp_data_q: coverpoint q iff (tail) {bins tx = {PioTx}; bins rx = {PioRx};}
    cp_bytes: coverpoint bytes iff (tail) {bins bytes[] = {[0 : 3]};}
    cr_data_bytes: cross cp_data_q, cp_bytes;
    cp_lvl: coverpoint lvl iff (thld && !tail);
    cr_q_lvl: cross cp_q, cp_lvl{
      // The IBI Status Queue threshold has no size to reach.
      ignore_bins ibi_high = binsof (cp_q) intersect {PioIbi} &&
                             binsof (cp_lvl) intersect {ThldHigh};
    }
  endgroup : i3c_pio_queue_cg
  // Each abort and command sequence timeout crossed with the phase, command and Command Queue.
  covergroup i3c_abort_timeout_cg with function sample (
      abort_e ev, i3c_ctrl_fsm_state_e st, xfer_kind_e kind, occ_e cmdq
  );
    cp_ev: coverpoint ev;
    cp_phase: coverpoint st {`I3C_COV_CTRL_PHASE_BINS}
    cp_kind: coverpoint kind iff (!(st inside {Inactive, Idle}));
    cp_cmdq: coverpoint cmdq;
    cr_ev_phase: cross cp_ev, cp_phase;
    cr_ev_kind: cross cp_ev, cp_kind;
    cr_ev_cmdq: cross cp_ev, cp_cmdq;
    // The address and data phases that SDR and I2C transfers share.
    cp_xfer_phase: coverpoint st {
      bins header = {StartSDR, StopSDR, RepStSDR, RepStPriv, CmdAddr, CmdArb, WaitArb, WaitAckb};
      bins data = {TxData, RxData};
    }
    cp_kind_sdr_i2c: coverpoint kind iff (!(st inside {Inactive, Idle})) {
      bins sdr = {XferSdr};
      bins i2c = {XferI2c};
    }
    cr_ev_phase_kind: cross cp_ev, cp_xfer_phase, cp_kind_sdr_i2c;
  endgroup : i3c_abort_timeout_cg
  // Each Asynchronous Event crossed with its source and the queue occupancy, and each one lost.
  covergroup i3c_async_event_cg with function sample (
      i3c_tti_async_event_e code, int unsigned src, occ_e occ, bit lost, bit merged = 1'b0
  );
    cp_type: coverpoint code iff (!lost) {bins kind[] = {[AsyncEv_CCC : AsyncEv_BusEvents]};}
    cp_vt: coverpoint src iff (!lost && !(code inside {AsyncEv_IBISuspend, AsyncEv_BusEvents})) {
      bins vt[] = {[0 : NumTargets - 1]};
    }
    cr_type_vt: cross cp_type, cp_vt{
      ignore_bins no_vt = binsof (cp_type) intersect {AsyncEv_IBISuspend, AsyncEv_BusEvents};
    }
    cp_bus_evt: coverpoint src iff (!lost && code == AsyncEv_BusEvents) {
      bins evt[] = {[0 : TTIBusEv_Count - 1]};
    }
    // One bus event in the entry, or several merged into it.
    cp_bus_merged: coverpoint merged iff (!lost && code == AsyncEv_BusEvents) {
      bins one = {1'b0};
      bins several = {1'b1};
    }
    cp_occ: coverpoint occ iff (!lost);
    cr_type_occ: cross cp_type, cp_occ;
    // IBI suspension is a flag, so a repeat loses nothing.
    cp_lost: coverpoint code iff (lost) {
      bins kind[] = {AsyncEv_CCC, AsyncEv_NotifyTx, AsyncEv_NotifyIBI, AsyncEv_TxSuspend,
                     AsyncEv_BusEvents};
    }
    cp_lost_occ: coverpoint occ iff (lost);
    cr_lost_occ: cross cp_lost, cp_lost_occ;
  endgroup : i3c_async_event_cg
  // Each event that a Target raises, crossed with its enable and activity state.
  covergroup i3c_event_state_cg with function sample (tgt_event_e ev, bit enabled, logic [1:0] as);
    cp_event: coverpoint ev {
      bins ev[] = {EvIbi, EvPrn, EvHotJoin};  // The Target never raises a Controller Role request.
    }
    cp_enabled: coverpoint enabled;
    cp_as: coverpoint as;
    cr_event_enabled_as: cross cp_event, cp_enabled, cp_as;
  endgroup : i3c_event_state_cg
  // Each request from a Target as the Controller looks it up, and each accepted IBI as it ends.
  covergroup i3c_ctrl_ibi_cg with function sample (
      bit done = 1'b0,
      tgt_event_e req = EvIbi,
      own_addr_e own = OwnNone,
      bit in_dat = 1'b0,
      bit sir_reject = 1'b0,
      bit payload = 1'b0,
      bit acked = 1'b0,
      occ_e stat_q = OccEmpty,
      int unsigned bytes = 0,
      bit split = 1'b0
  );
    cp_req: coverpoint req iff (!done) {
      bins req[] = {EvIbi, EvHotJoin, EvCtrlRole};  // A Pending Read Notification is an IBI.
    }
    cp_own_addr: coverpoint own iff (!done);
    cp_in_dat: coverpoint in_dat iff (!done);
    cp_acked: coverpoint acked iff (!done);
    cp_stat_q: coverpoint stat_q iff (!done && req == EvIbi);
    cp_sir_reject: coverpoint sir_reject iff (!done && req == EvIbi && in_dat);
    cp_payload: coverpoint payload iff (!done && req == EvIbi && in_dat);
    cr_req_own_addr: cross cp_req, cp_own_addr;
    cr_req_in_dat: cross cp_req, cp_in_dat{
      // A Hot-Join comes from the reserved address 7'h02, which is never a dynamic address.
      ignore_bins hj_hit = binsof (cp_req) intersect {EvHotJoin} && binsof (cp_in_dat) intersect {
        1'b1
      };
    }
    cr_req_acked: cross cp_req, cp_acked;
    cr_policy: cross cp_sir_reject, cp_payload;
    cr_stat_q_acked: cross cp_stat_q, cp_acked;
    cp_bytes: coverpoint bytes iff (done) {
      bins zero = {0}; bins mdb = {1}; bins few = {[2 : 4]}; bins many = {[5 : $]};
    }
    cp_split: coverpoint split iff (done);
    cr_bytes_split: cross cp_bytes, cp_split{
      ignore_bins short_split = binsof(cp_bytes) intersect {[0:4]} &&
                                binsof(cp_split) intersect {
        1
      };
    }
  endgroup : i3c_ctrl_ibi_cg
  // Each Target IBI as it leaves the queue, each bus result and each suspension.
  covergroup i3c_tgt_ibi_cg with function sample (
      tgt_ibi_smp_e smp,
      int unsigned vt = 0,
      logic [7:0] mdb = '0,
      len_vs_lim_e len = LenBelow,
      int unsigned delay_us = 0,
      tgt_ibi_result_e res = IbiLost,
      int unsigned attempt = 0,
      ibi_susp_e cause = SuspAbort,
      occ_e queued = OccEmpty
  );
    cp_vt: coverpoint vt iff (smp == IbiSend) {bins vt[] = {[0 : NumTargets - 1]};}
    cp_mdb_group: coverpoint mdb[7:5] iff (smp == IbiSend);
    cp_len: coverpoint len iff (smp == IbiSend);
    cp_delay: coverpoint delay_us iff (smp == IbiSend) {`I3C_COV_US_BINS}
    cr_vt_len: cross cp_vt, cp_len;
    cp_result: coverpoint res iff (smp == IbiOutcome);
    cp_out_vt: coverpoint vt iff (smp == IbiOutcome) {bins vt[] = {[0 : NumTargets - 1]};}
    cr_result_vt: cross cp_result, cp_out_vt;
    cp_attempt: coverpoint attempt iff (smp == IbiOutcome) {
      bins first = {1}; bins second = {2}; bins later = {[3 : $]};
    }
    cr_result_attempt: cross cp_result, cp_attempt;
    cp_cause: coverpoint cause iff (smp == IbiSuspend);
    cp_queued: coverpoint queued iff (smp == IbiSuspend);
    cr_cause_queued: cross cp_cause, cp_queued{
      // A bad descriptor is at the head of the queue.
      ignore_bins bad_desc_empty = binsof(cp_cause) intersect {SuspBadVt, SuspZeroLen} &&
                                   binsof(cp_queued) intersect {
        OccEmpty
      };
    }
  endgroup : i3c_tgt_ibi_cg
  // Each Hot-Join request that the Controller receives, and each that the Target sends.
  covergroup i3c_hot_join_cg with function sample (
      bit tgt, bit idle = 1'b0, bit acked = 1'b0, bit notify = 1'b0, tgt_ibi_result_e res = IbiLost,
      bit own_start = 1'b0
  );
    cp_idle: coverpoint idle iff (!tgt);
    cp_acked: coverpoint acked iff (!tgt);
    cp_notify: coverpoint notify iff (!tgt);
    cr_policy: cross cp_idle, cp_acked, cp_notify;
    cp_result: coverpoint res iff (tgt) {
      // A Hot-Join (7'h02) never loses arbitration.
      ignore_bins lost = {IbiLost};
    }
    // The Target sends 7'h02 after its own START (Standard), or in a Controller's header (Passive).
    cp_method: coverpoint own_start iff (tgt) {
      bins passive = {1'b0};
      bins standard = {1'b1};
    }
    cr_method: cross cp_method, cp_result;
  endgroup : i3c_hot_join_cg
  // Each RSTACT byte stored, Target Reset Pattern command, and pattern that the detector reports.
  covergroup i3c_reset_action_cg with function sample (
      rst_smp_e smp,
      logic [7:0] defb = '0,
      xfer_end_e ending = EndStop,
      i3c_reset_op_type_e op = RstOpType_Single,
      rstdet_act_e act = DetNone,
      bit clk_on = 1'b0
  );
    cp_store_defb: coverpoint defb iff (smp == RstSmpStore) {
      bins defb[] = {[RstAct_NoReset : RstAct_VirtualTargDet]};
    }
    cp_ending: coverpoint ending iff (smp == RstSmpStore) {
      bins stop = {EndStop}; bins rep_start = {EndRepStart};
    }
    cr_defb_ending: cross cp_store_defb, cp_ending;
    cp_op: coverpoint op iff (smp == RstSmpCmd) {
      bins op[] = {RstOpType_Single, RstOpType_RSTACT, RstOpType_Leave};
      ignore_bins reserved = {RstOpType_Reserved};
    }
    cp_pat_defb: coverpoint defb iff (smp == RstSmpPattern) {
      bins defb[] = {[RstAct_NoReset : RstAct_VirtualTargDet]};
    }
    cp_act: coverpoint act iff (smp == RstSmpPattern);
    cp_clk_on: coverpoint clk_on iff (smp == RstSmpPattern);
    cr_act_clk: cross cp_act, cp_clk_on;
    cr_defb_act: cross cp_pat_defb, cp_act {
      // The detector resets the Peripheral only for 8'h01, and the whole Target only for 8'h02.
      ignore_bins periph = binsof(cp_act) intersect {DetPeriph} &&
                           !binsof(cp_pat_defb) intersect {RstAct_ResetPeripheral};
      ignore_bins target = binsof(cp_act) intersect {DetTarget} &&
                           !binsof(cp_pat_defb) intersect {RstAct_ResetTarget};
    }
  endgroup : i3c_reset_action_cg
  // Each HDR fault crossed with the word and the role.
  covergroup i3c_hdr_fault_cg with function sample (hdr_fault_e fault, hdr_word_e word, bit tgt);
    cp_fault: coverpoint fault;
    cp_word: coverpoint word {ignore_bins other = {HdrWordOther};}
    cp_role: coverpoint tgt;
    cr_fault_word_role: cross cp_fault, cp_word, cp_role{
      // Parity covers the Command and Data Words, CRC-5 the CRC Word (I3C Basic Section 6.2).
      ignore_bins parity = binsof(cp_fault) intersect {HdrParity} &&
                           binsof(cp_word) intersect {HdrWordCrc, HdrWordEntry};
      ignore_bins crc = binsof (cp_fault) intersect {HdrCrc} && !binsof (cp_word) intersect {
        HdrWordCrc
      };
      ignore_bins unsup  = binsof(cp_fault) intersect {HdrUnsupported} &&
                           !binsof(cp_word) intersect {
        HdrWordEntry
      };
      // A preamble comes only before a Command, Data or CRC Word.
      ignore_bins frame = binsof(cp_fault) intersect {HdrFrame} &&
                          binsof(cp_word) intersect {HdrWordEntry};
      // The Controller sends the Command Word.
      ignore_bins ctrl_cmd = binsof (cp_role) intersect {1'b0} && binsof (cp_word) intersect {
        HdrWordCmd
      };
    }
  endgroup : i3c_hdr_fault_cg
  // Each Target error crossed with the Virtual Target (NumTargets for none), phase and exit.
  covergroup i3c_tgt_error_cg with function sample (
      int unsigned te, int unsigned vt, targ_phase_e phase, te_exit_e ending
  );
    cp_te: coverpoint te {bins te[] = {[0 : NumTe - 1]};}
    cp_vt: coverpoint vt {bins vt[] = {[0 : NumTargets - 1]}; bins none = {NumTargets};}
    cp_phase: coverpoint phase {
      bins header = {TargArbCont, TargArbCede};
      bins ccc = {TargRxCcc};
      bins write = {TargRxPriv};
      bins read = {TargTxSdr};
    }
    cp_exit: coverpoint ending;
    cr_te_vt_phase: cross cp_te, cp_vt, cp_phase{
      // TE0, TE4 (a header) and TE1 (a CCC code) address no Virtual Target.
      ignore_bins no_vt = binsof (cp_te) intersect {0, 1, 4} && binsof (cp_vt.vt);
      // The phase of each error type (I3C Basic Section 4.3.8.1).
      ignore_bins te0_te4 = binsof (cp_te) intersect {0, 4} && !binsof (cp_phase.header);
      ignore_bins te1_3_5 = binsof (cp_te) intersect {1, 3, 5} && !binsof (cp_phase.ccc);
      ignore_bins te2     = binsof(cp_te) intersect {2} &&
                            (binsof(cp_phase.header) || binsof(cp_phase.read));
      ignore_bins te6 = binsof (cp_te) intersect {6} && !binsof (cp_phase.read);
    }
    cr_te_exit: cross cp_te, cp_exit;
  endgroup : i3c_tgt_error_cg
  // Each Controller error crossed with the phase, the mode and the outcome of the next command.
  covergroup i3c_ctrl_error_cg with function sample (
      int unsigned ce, i3c_ctrl_fsm_state_e st, bit ddr, xfer_end_e next
  );
    cp_ce: coverpoint ce {bins ce[] = {[0 : NumCe - 1]};}
    cp_phase: coverpoint st {
      bins header = {StartSDR, StopSDR, RepStSDR, RepStPriv, CmdAddr, CmdArb, WaitArb, WaitAckb};
      bins data = {TxData, RxData};
      bins hdr = {EnterDDR, ExitHDR, ReStHDR, CmdWord, TxCRC, RxCRC};
      bins ccc = {CCC};
    }
    cp_mode: coverpoint ddr;
    cp_next: coverpoint next;
    cr_ce_phase_mode: cross cp_ce, cp_phase, cp_mode{
      // CE2 is the NACK of 7'h7E, in a header.
      ignore_bins ce2 = binsof (cp_ce) intersect {2} && !binsof (cp_phase.header);
      // The HDR-DDR phases belong only to an HDR-DDR command.
      ignore_bins hdr_sdr = binsof(cp_phase.hdr) && binsof(cp_mode) intersect {1'b0};
    }
    cr_ce_next: cross cp_ce, cp_next;
  endgroup : i3c_ctrl_error_cg
  // Each message buffer queue as it fills, empties and wraps, and each direct software access.
  covergroup i3c_msg_buffer_cg with function sample (
      bit sw = 1'b0,
      int unsigned q = 0,
      buf_event_e ev = BufFull,
      buf_size_e size = BufSizeOne,
      bit we = 1'b0
  );
    cp_queue: coverpoint q iff (!sw) {
      bins queue[] = {[0 : FIFO_Count - 1]};
      // The Tx queues of Virtual Targets that the build doesn't have.
      ignore_bins no_vt = {[FIFO_TxTarg0:FIFO_TxTarg3], [FIFO_TxDTarg0:FIFO_TxDTarg3]}
                          with (item % i3c_reg_pkg::MaxTargets >= NumTargets);
    }
    cp_event: coverpoint ev iff (!sw);
    cp_size: coverpoint size iff (!sw);
    cr_queue_event: cross cp_queue, cp_event;
    cr_queue_size: cross cp_queue, cp_size;
    cr_size_event: cross cp_size, cp_event{
      // A one-word queue has no pointer to wrap.
      ignore_bins wrap_one = binsof(cp_size) intersect {BufSizeOne} &&
                             binsof(cp_event) intersect {BufWrapW, BufWrapR};
    }
    cp_sw_dir: coverpoint we iff (sw);
    cp_sw_where: coverpoint q iff (sw) {
      bins partition[] = {[0 : FIFO_Count - 1]}; bins free = {FIFO_Count};
      ignore_bins no_vt = {[FIFO_TxTarg0:FIFO_TxTarg3], [FIFO_TxDTarg0:FIFO_TxDTarg3]}
                          with (item % i3c_reg_pkg::MaxTargets >= NumTargets);
    }
    cr_sw: cross cp_sw_dir, cp_sw_where;
  endgroup : i3c_msg_buffer_cg
  // Each interrupt source crossed with how its status was set, and its signal enable.
  covergroup i3c_intr_cg with function sample (
      intr_grp_e grp, int unsigned src, intr_how_e how, bit signal_en
  );
    cp_grp: coverpoint grp;
    cp_src: coverpoint src {bins src[] = {[0 : 18]};}
    cp_how: coverpoint how;
    cp_signal_en: coverpoint signal_en iff (how != IntrMasked);
    cr_src_how: cross cp_grp, cp_src, cp_how{
      // The groups have 5, 7, 13 and 19 sources.
      ignore_bins hc = binsof (cp_grp) intersect {IntrHc} && binsof (cp_src) intersect {
        [5 : $]
      };
      ignore_bins pio = binsof (cp_grp) intersect {IntrPio} && binsof (cp_src) intersect {[7 : $]};
      ignore_bins stby = binsof (cp_grp) intersect {IntrStbyCr} && binsof (cp_src) intersect {
        [13 : $]
      };
      // The Standby Controller group has no status enable.
      ignore_bins stby_masked = binsof(cp_grp) intersect {IntrStbyCr} &&
                                binsof(cp_how) intersect {
        IntrMasked
      };
      // Software can't clear a status that follows its condition.
      ignore_bins targ_race = binsof (cp_grp) intersect {IntrTarg} && binsof (cp_how) intersect {
        IntrRace
      };
      ignore_bins pio_race  = binsof(cp_grp) intersect {IntrPio} &&
                              binsof(cp_src) intersect {[0:4]} &&
                              binsof(cp_how) intersect {
        IntrRace
      };
    }
    cr_src_signal: cross cp_grp, cp_src, cp_signal_en{
      ignore_bins hc = binsof (cp_grp) intersect {IntrHc} && binsof (cp_src) intersect {[5 : $]};
      ignore_bins pio = binsof (cp_grp) intersect {IntrPio} && binsof (cp_src) intersect {[7 : $]};
      ignore_bins stby = binsof (cp_grp) intersect {IntrStbyCr} && binsof (cp_src) intersect {
        [13 : $]
      };
    }
    cr_how_signal: cross cp_how, cp_signal_en{
      // A masked event sets no status, so its signal enable doesn't apply.
      ignore_bins masked = binsof(cp_how) intersect {IntrMasked};
    }
  endgroup : i3c_intr_cg
  // Each timing field's value, and each STOP-to-START time that the Target sees.
  covergroup i3c_bus_timing_cg with function sample (
      bit gap = 1'b0, timing_field_e f = TmSpTcas, timing_val_e val = TmMin, int unsigned gap_ns = 0
  );
    cp_field: coverpoint f iff (!gap) {bins field[] = {[TmSpTcas : TmIbiRetry]};}
    cp_val: coverpoint val iff (!gap);
    cr_field_val: cross cp_field, cp_val{
      ignore_bins ctrl_default = binsof(cp_field) intersect {[TmSpTcas:TmFmSclLo]} &&
                                 binsof(cp_val) intersect {
        TmDefault
      };
      ignore_bins hcext_mid = binsof (cp_field) intersect {TmPpHcext} && binsof (cp_val) intersect {
        TmMid
      };
    }
    cp_gap: coverpoint gap_ns iff (gap) {
      bins free_pure = {[FreePureNs : 2 * FreePureNs]};
      bins free_fmp = {[FreeFmpNs : FreeFmpNs * 11 / 10]};
      bins free_fm = {[FreeFmNs : FreeFmNs * 11 / 10]};
      bins below_aval = {[AvalNs * 9 / 10 : AvalNs - 1]};
      bins above_aval = {[AvalNs : AvalNs * 11 / 10]};
      bins below_idle = {[IdleNs * 9 / 10 : IdleNs - 1]};
      bins above_idle = {[IdleNs : IdleNs * 11 / 10]};
      bins long = {[5 * IdleNs : $]};
    }
  endgroup : i3c_bus_timing_cg
  // Each Address Assignment of the Controller, and each bit at which a Target lost a DAA round.
  covergroup i3c_ctrl_daa_cg with function sample (
      bit arb = 1'b0,
      int unsigned lost_bit = 0,
      daa_method_e method = DaaEntdaa,
      int unsigned n = 0,
      bit used_all = 1'b0,
      xfer_end_e ending = EndStop,
      bit wrap = 1'b0
  );
    cp_method: coverpoint method iff (!arb);
    cp_end: coverpoint ending iff (!arb) {ignore_bins i2c = {EndI2cDataNack};}
    cr_method_end: cross cp_method, cp_end;
    cp_targets: coverpoint n iff (!arb && method == DaaEntdaa) {
      bins n[] = {[0 : 3]}; bins more = {[4 : $]};
    }
    cp_used_all: coverpoint used_all iff (!arb && method == DaaEntdaa);
    cp_wrap: coverpoint wrap iff (!arb && method == DaaEntdaa);
    cr_targets_used_all: cross cp_targets, cp_used_all;
    cr_used_all_wrap: cross cp_used_all, cp_wrap;
    cp_lost_bit: coverpoint lost_bit iff (arb) {bins pos[] = {[0 : 63]};}
  endgroup : i3c_ctrl_daa_cg
  // Each HDR-DDR transfer; endxfer is the Target's {WR_NACK, WR_EARLY_TERM, CRC_EARLY}.
  covergroup i3c_hdr_ddr_cg with function sample (
      bit tgt,
      bit rnw,
      int unsigned len,
      bit entry,
      xfer_end_e ending,
      logic [2:0] endxfer = '0,
      bit ctrl_end = 1'b0
  );
    cp_role: coverpoint tgt;
    cp_dir: coverpoint rnw {`I3C_COV_DIR_BINS}
    cp_len: coverpoint len {`I3C_COV_LEN_BINS}
    cp_entry: coverpoint entry;
    cp_end: coverpoint ending {ignore_bins i2c = {EndI2cDataNack};}
    cp_endxfer: coverpoint endxfer iff (tgt);
    cp_ctrl_end: coverpoint ctrl_end iff (tgt && rnw);
    cr_role_dir_len: cross cp_role, cp_dir, cp_len;
    cr_role_entry_end: cross cp_role, cp_entry, cp_end{
      ignore_bins tgt_err = binsof (cp_role) intersect {1'b1} && binsof (cp_end) intersect {
        EndAborted, EndError
      };
    }
    cr_endxfer_dir: cross cp_endxfer, cp_dir;
    cr_endxfer_end: cross cp_endxfer, cp_end{
      ignore_bins tgt_err = binsof(cp_end) intersect {EndAborted, EndError};
    }
    cr_ctrl_end_end: cross cp_ctrl_end, cp_end{
      ignore_bins tgt_err = binsof(cp_end) intersect {EndAborted, EndError};
      // A NACKed read sends no data to end early.
      ignore_bins nack_early = binsof(cp_ctrl_end) intersect {1'b1} &&
                               binsof(cp_end) intersect {EndNack};
    }
  endgroup : i3c_hdr_ddr_cg
  // Each TTI transfer, with its length against its buffer, and each invalid Tx descriptor.
  covergroup i3c_tti_stream_cg with function sample (
      bit bad,
      bit rnw = 1'b0,
      len_vs_lim_e len = LenBelow,
      occ_e service = OccEmpty,
      int unsigned vt = 0,
      bad_desc_e desc = DescZeroLen
  );
    cp_dir: coverpoint rnw iff (!bad) {`I3C_COV_DIR_BINS}
    cp_len: coverpoint len iff (!bad);
    cp_service: coverpoint service;
    cp_vt: coverpoint vt {bins vt[] = {[0 : NumTargets - 1]};}
    cr_dir_len_service: cross cp_dir, cp_len, cp_service;
    cr_vt_dir: cross cp_vt, cp_dir;
    cr_vt_len: cross cp_vt, cp_len;
    cp_bad: coverpoint desc iff (bad);
    cr_bad_vt: cross cp_bad, cp_vt;
    cr_bad_service: cross cp_bad, cp_service;
  endgroup : i3c_tti_stream_cg
  // Each Target sleep and Controller disable, with its start and whether clk_i or rst_ni dropped.
  covergroup i3c_sleep_wake_cg with function sample (
      bit tgt,
      targ_phase_e ph = TargIdle,
      off_state_e st = OffIdle,
      bit clk_off = 1'b0,
      bit rst = 1'b0
  );
    cp_tgt_phase: coverpoint ph iff (tgt);
    cp_ctrl_state: coverpoint st iff (!tgt);
    cp_clk_off: coverpoint clk_off;
    cp_rst: coverpoint rst;
    cr_tgt: cross cp_tgt_phase, cp_clk_off, cp_rst;
    cr_ctrl: cross cp_ctrl_state, cp_clk_off, cp_rst;
  endgroup : i3c_sleep_wake_cg
  // Each transfer at the top SCL rate, with ClkFreq and the slowest software service, in us.
  covergroup i3c_throughput_cg with function sample (bit tgt, thp_kind_e kind, int unsigned lat_us);
    cp_role: coverpoint tgt;
    cp_kind: coverpoint kind;
    cp_clk_mhz: coverpoint ClkFreq / 1_000_000 {`I3C_COV_CLK_BINS}
    cp_lat: coverpoint lat_us {`I3C_COV_US_BINS}
    cr_all: cross cp_role, cp_kind, cp_clk_mhz, cp_lat;
  endgroup : i3c_throughput_cg

  `DV_FCOV_INSTANTIATE_CG(i3c_config_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_reset_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_tgt_addr_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_virtual_target_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_group_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_ctrl_sdr_xfer_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_ctrl_stall_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_tgt_stall_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_tgt_sdr_xfer_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_i2c_xfer_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_ctrl_ccc_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_tgt_ccc_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_ccc_retry_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_ccc_limits_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_dat_dct_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_cmd_desc_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_resp_status_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_pio_queue_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_abort_timeout_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_async_event_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_event_state_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_ctrl_ibi_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_tgt_ibi_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_hot_join_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_reset_action_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_hdr_fault_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_tgt_error_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_ctrl_error_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_msg_buffer_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_intr_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_bus_timing_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_ctrl_daa_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_hdr_ddr_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_tti_stream_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_sleep_wake_cg)
  `DV_FCOV_INSTANTIATE_CG(i3c_throughput_cg)

  // Samples i3c_<CG_>_cg with the arguments ARGS_ (in parentheses), if the covergroup exists.
  `define I3C_COV_SAMPLE(CG_, ARGS_) \
    begin if (i3c_``CG_``_cg_inst != null) i3c_``CG_``_cg_inst.sample ARGS_; end
  // Samples reset rst once for each queue it clears; the hard reset clears every queue.
  function automatic void cg_reset_sample(rst_type_e rst);
    for (int unsigned i = 0; i < FIFO_Count; i++) begin
      if (rst_clears(rst, i) && (rst == RstHard || u_core.fifo_rst[i])) begin
        `I3C_COV_SAMPLE(reset, (rst, {u_core.ctrl_enabled, u_core.targ_enabled},
                                `I3C_COV_CFSM.state_q, targ_phase(), i, queue_occ(i)))
      end
    end
  endfunction
  // Samples ev for each Virtual Target in vts.
  function automatic void cg_tgt_addr_sample(addr_event_e ev, logic [NumTargets-1:0] vts);
    for (int unsigned t = 0; t < NumTargets; t++) begin
      if (vts[t]) begin
        `I3C_COV_SAMPLE(tgt_addr, (ev, {u_core.reg2hw_i.targ_addr[t].dynamic_addr_valid.q,
                                        u_core.reg2hw_i.targ_addr[t].static_addr_valid.q}))
      end
    end
  endfunction
  // Samples ev for each Virtual Target in vts.
  function automatic void cg_virtual_target_sample(logic [NumTargets-1:0] vts, vt_event_e ev);
    for (int unsigned t = 0; t < NumTargets; t++) begin
      if (vts[t]) `I3C_COV_SAMPLE(virtual_target, (t, ev))
    end
  endfunction
  // Samples the winner of the Target's IBI arbitration, with the requests it beat.
  function automatic void cg_virtual_target_arb_sample();
    logic [NumTargets+1:0] req = `I3C_COV_TFSM.ibi_arb_req;
    int unsigned n = $countones(req);
    // The kinds of request waiting: {IBI, Hot-Join/CRR, any Pending Read}.
    logic [2:0] mix = {req[0], req[1], |req[NumTargets+1:2]};
    // The winner: 0 the IBI queue, 1 Hot-Join/CRR, t+2 the Pending Read of Virtual Target t.
    int unsigned win = `I3C_COV_TFSM.ibi_arb_winner;
    if (win == 0) `I3C_COV_SAMPLE(virtual_target, (`I3C_COV_TFSM.ibi_targ_id, VtIbi, n, mix))
    if (win >= 2) `I3C_COV_SAMPLE(virtual_target, (win - 2, VtPendingRead, n))
  endfunction
  // Samples cmd for each group slot in slots; ack: the address was ACKed.
  function automatic void cg_group_sample(logic [i3c_pkg::NumGroups-1:0] slots, grp_cmd_e cmd,
                                          bit ack = 1'b1);
    for (int unsigned g = 0; g < i3c_pkg::NumGroups; g++) begin
      if (slots[g]) `I3C_COV_SAMPLE(group, (g, grp_pattern(g), cmd, ack))
    end
    // A SETGRPA that changes no slot found none free: a slot past the last stands for that.
    if (cmd == GrpSetgrpa && !(|slots)) begin
      `I3C_COV_SAMPLE(group, (i3c_pkg::NumGroups, GrpEmpty, cmd))
    end
  endfunction
  // Samples a Direct CCC of the Controller with its retries and how it ended.
  function automatic void cg_ccc_retry_sample(ctrl_cmd_t cmd, xfer_end_e ending);
    retry_seq_e seq;
    if (!cmd.a.is_ccc || i3c_pkg::broadcast_ccc(cmd.a.ccc)) return;
    unique case (ending)
      EndNack:              seq = SeqAllNack;
      EndStop, EndRepStart: seq = (cmd.nacks == 0) ? SeqAck : SeqNackAck;
      default:              return;
    endcase
    `I3C_COV_SAMPLE(ccc_retry, (i3c_pkg::direct_get(cmd.a.ccc), cmd.dat_retry, seq, cmd.nacks))
  endfunction
  // Samples limit register lim as SETMWL or SETMRL writes value; 255 is the IBI limit's maximum.
  function automatic void cg_ccc_limits_set_sample(lim_reg_e lim, int unsigned value);
    if (lim == LimIbi && value == 255) value = 16'hffff;
    `I3C_COV_SAMPLE(ccc_limits, (.smp(LimSet), .lim(lim), .value(value)))
  endfunction
  // Samples a Direct GET that the Controller read from Virtual Target vt, and its capability bits.
  function automatic void cg_ccc_limits_get_sample(logic [7:0] ccc, bit has_defb, logic [7:0] defb,
                                                   int unsigned bytes, int unsigned vt);
    get_fmt_e fmt;
    logic [8:0] caps;
    if (vt >= NumTargets || bytes == 0) return;
    if (!get_format(ccc, has_defb && defb != 8'h00, defb, bytes, fmt)) return;
    `I3C_COV_SAMPLE(ccc_limits, (.smp(LimGet), .fmt(fmt),
                                 .bcr_ibi(u_core.reg2hw_i.targ_char[vt].bcr.q[2])))
    caps = {u_core.reg2hw_i.targ_control.en_hdr_ddr.q, u_core.reg2hw_i.targ_char[vt].bcr.q};
    for (int b = 0; b < 9; b++) begin
      if (fmt == ((b < 8) ? FmtBcr : FmtCaps)) begin
        `I3C_COV_SAMPLE(ccc_limits, (.smp(LimCap), .fmt(fmt), .cap_bit(b), .cap_val(caps[b])))
      end
    end
  endfunction
  // Samples a transfer of bytes to Virtual Target vt against its MRL or MWL.
  function automatic void cg_ccc_limits_xfer_sample(bit rnw, int unsigned bytes, int unsigned vt,
                                                    bit tgt_end);
    int unsigned lim;
    if (vt >= NumTargets) return;
    lim = rnw ? u_core.reg2hw_i.targ_rw_len[vt].mrl.q : u_core.reg2hw_i.targ_rw_len[vt].mwl.q;
    `I3C_COV_SAMPLE(ccc_limits, (.smp(LimXfer), .rnw(rnw), .len(len_vs_lim(bytes, lim)),
                                 .tgt_end(tgt_end)))
  endfunction
  // Samples the command descriptor that the Controller decodes now.
  function automatic void cg_cmd_desc_sample();
    cmd_term_e term;
    bit        xfer;
    xfer = `I3C_COV_CFSM.cmd_attrs.attr inside {CmdAttr_RegTransfer,
                                                CmdAttr_ImmTransfer, CmdAttr_ComboTransfer};
    if (`I3C_COV_CFSM.state_q == CmdDecErr) term = TermRejected;
    else if (xfer) term = `I3C_COV_CFSM.cmd_attrs.toc ? TermStop : TermRepStart;
    else term = TermDone;
    `I3C_COV_SAMPLE(cmd_desc,
                    (`I3C_COV_CFSM.cmd_attrs.attr, xfer && !`I3C_COV_CFSM.cmd_attrs.i2c,
                     `I3C_COV_CFSM.cmd_attrs.is_ccc, `I3C_COV_CFSM.cmd_attrs.mode, term,
                     `I3C_COV_CFSM.cmd_imm.dtt,
                     {`I3C_COV_CFSM.cmd_combo.rnw, `I3C_COV_CFSM.cmd_combo.suboff_16b}))
  endfunction
  // The response status of the Controller's current command.
  function automatic logic [3:0] rsp_status();
    if (`I3C_COV_CFSM.rsp_info.dec_err) return ErrStatus_NotSupported;
    if (`I3C_COV_CFSM.rsp_info.nack_det) return ErrStatus_NACK;
    return `I3C_COV_CFSM.trx_rsp_i.err_status;
  endfunction
  // Samples abort or timeout ev with the Controller's state and command.
  function automatic void cg_abort_timeout_sample(abort_e ev);
    xfer_kind_e kind = `I3C_COV_CFSM.cmd_attrs.ddr ? XferDdr :
                       `I3C_COV_CFSM.cmd_attrs.i2c ? XferI2c : XferSdr;
    `I3C_COV_SAMPLE(abort_timeout, (ev, `I3C_COV_CFSM.state_q, kind, queue_occ(FIFO_CmdQ)))
  endfunction
  // Samples an event of type e from source src as it is written (lost clear), or its loss.
  function automatic void cg_async_event_sample(int unsigned e, int unsigned src, bit lost,
                                                bit merged = 1'b0);
    `I3C_COV_SAMPLE(async_event, (i3c_tti_async_event_e'(e), src, queue_occ(FIFO_AsyncTarg), lost,
                                  merged))
  endfunction
  // The activity state of each Virtual Target, from the writes to TARG_INFO.AS.
  logic [NumTargets-1:0][1:0] tgt_act_state;
  function automatic void cg_event_state_sample(tgt_event_e ev, int unsigned vt);
    bit en = (ev == EvHotJoin) ? u_core.reg2hw_i.targ_event_enable[vt].enhj.q
                               : u_core.reg2hw_i.targ_event_enable[vt].enint.q;
    `I3C_COV_SAMPLE(event_state, (ev, en, tgt_act_state[vt]))
  endfunction
  // The Controller's own address; no_cmd: it has no command (a Target drove the START).
  function automatic own_addr_e ctrl_own_addr(bit no_cmd);
    if (no_cmd) return OwnNone;
    if (`I3C_COV_CFSM.cmd_attrs.addr_bcst) return OwnBcast;
    if (`I3C_COV_CFSM.cmd_attrs.i2c) return `I3C_COV_CFSM.cmd_attrs.rnw ? OwnI2cR : OwnI2cW;
    return `I3C_COV_CFSM.cmd_attrs.rnw ? OwnI3cR : OwnI3cW;
  endfunction
  // Samples the request from a Target as the DAT Cache returns its verdict; no_cmd: on an idle bus.
  function automatic void cg_ctrl_ibi_req_sample(bit no_cmd);
    tgt_event_e req = `I3C_COV_CFSM.ibi_req     ? EvIbi     :
                      `I3C_COV_CFSM.hotjoin_req ? EvHotJoin : EvCtrlRole;
    `I3C_COV_SAMPLE(ctrl_ibi,
                    (.req(req), .own(ctrl_own_addr(no_cmd)),
        .stat_q(queue_occ(FIFO_IBIStD)), .in_dat(`I3C_COV_CFSM.datc_hit),
        .sir_reject(`I3C_COV_CFSM.ibi_reject), .payload(`I3C_COV_CFSM.ibi_payload),
        .acked(!`I3C_COV_CFSM.arb_nack)))
  endfunction
  // Samples a Target Reset Pattern; peri_q: a Peripheral Reset was active; clk_on: clk_i ran.
  function automatic void cg_reset_action_pattern_sample(bit peri_q, bit clk_on);
    rstdet_act_e act = DetNone;
    if (u_core.rstdet_i.wake_up_det) act = DetWake;
    if (u_core.rstdet_i.peri_rst_det) act = DetPeriph;
    if (u_core.rstdet_i.targ_rst_det) act = peri_q ? DetEscalated : DetTarget;
    `I3C_COV_SAMPLE(reset_action,
                    (.smp(RstSmpPattern), .defb(u_core.hw2reg_o.targ_status.rstact.d),
                                   .act(act), .clk_on(clk_on)))
  endfunction
  // The last Controller error; ctrl_err_wait: 0 none, 1 its command runs, 2 the next one runs.
  int unsigned         ctrl_err_ce;
  i3c_ctrl_fsm_state_e ctrl_err_st;
  bit                  ctrl_err_ddr;
  int unsigned         ctrl_err_wait;
  function automatic void cg_ctrl_error_sample(xfer_end_e ending);
    if (ctrl_err_wait == 2) begin
      `I3C_COV_SAMPLE(ctrl_error, (ctrl_err_ce, ctrl_err_st, ctrl_err_ddr, ending))
    end
  endfunction
  // Samples event ev of queue q, with the size of q.
  function automatic void cg_msg_buffer_sample(int unsigned q, buf_event_e ev);
    int unsigned words = u_core.fifo_cfg[q].size;
    buf_size_e size = (words <= 1) ? BufSizeOne :
                      ((words < BufLargeWords) ? BufSizeSmall : BufSizeLarge);
    `I3C_COV_SAMPLE(msg_buffer, (.q(q), .ev(ev), .size(size)))
  endfunction
  // Samples a direct software access to the message buffer, with the partition that holds it.
  function automatic void cg_msg_buffer_sw_sample(bit we, int unsigned addr);
    int unsigned q = FIFO_Count;
    for (int unsigned f = 0; f < FIFO_Count; f++) begin
      if (addr >= u_core.fifo_cfg[f].min_addr && addr <= u_core.fifo_cfg[f].max_addr) q = f;
    end
    `I3C_COV_SAMPLE(msg_buffer, (.sw(1'b1), .q(q), .we(we)))
  endfunction
  // Samples interrupt group grp: the sources set, or masked; clr: the sources cleared now.
  function automatic void cg_intr_sample(intr_grp_e grp, int unsigned width, logic [31:0] ev,
                                         logic [31:0] ev_q, logic [31:0] status_en,
                                         logic [31:0] frc, logic [31:0] set, logic [31:0] signal_en,
                                         logic [31:0] clr);
    for (int unsigned s = 0; s < width; s++) begin
      if (set[s]) begin
        `I3C_COV_SAMPLE(intr,
                        (grp, s, clr[s] ? IntrRace : frc[s] ? IntrForce : IntrEvent, signal_en[s]))
      end else if (ev[s] && !ev_q[s] && !status_en[s]) begin
        `I3C_COV_SAMPLE(intr, (grp, s, IntrMasked, signal_en[s]))
      end
    end
  endfunction
  // Samples timing field f with value v: 0 to 0x3FF, or an adjustment -128 to 127.
  function automatic void cg_bus_timing_sample(timing_field_e f, int v);
    timing_val_e val;
    if (f >= TmDeadBus) begin
      val = (v == 0) ? TmDefault : (v == -128) ? TmMin : (v == 127) ? TmMax : TmMid;
    end else begin
      val = (v == 0) ? TmMin : (v == ((f == TmPpHcext) ? 1 : 10'h3ff)) ? TmMax : TmMid;
    end
    `I3C_COV_SAMPLE(bus_timing, (.f(f), .val(val)))
  endfunction
  // The Targets that the current Address Assignment committed, and whether the DCT index wrapped.
  int unsigned daa_n;
  bit          daa_wrap;
  function automatic void cg_ctrl_daa_sample(ctrl_cmd_t cmd, xfer_end_e ending);
    daa_method_e m;
    if (cmd.a.attr == CmdAttr_AddrAssignment) m = (cmd.a.ccc == ENTDAA) ? DaaEntdaa : DaaSetdasa;
    else if (cmd.a.is_ccc && cmd.a.ccc == SETAASA) m = DaaSetaasa;
    else if (cmd.a.is_ccc && cmd.a.ccc == SETNEWDA) m = DaaSetnewda;
    else return;
    `I3C_COV_SAMPLE(ctrl_daa,
                    (.method(m), .n(daa_n), .ending(ending), .wrap(daa_wrap),
                               .used_all(~|`I3C_COV_CFSM.cmd_state.reps_left)))
  endfunction
  // Samples the Tx descriptor at the head of Virtual Target t's queue, if it is invalid.
  function automatic void cg_tti_bad_desc_sample(int unsigned t);
    i3c_tti_pkg::i3c_tti_tx_desc_t d = `I3C_COV_TFSM.tx_desc[t];
    bad_desc_e b;
    if (d.tx.notify && !u_core.reg2hw_i.targ_char[t].bcr.q[2]) b = DescPrnNoBcr;
    else if (!d.tx.notify && d.tx.data_length == 0) b = DescZeroLen;
    else if (!d.tx.notify && d.tx.data_length > u_core.reg2hw_i.targ_rw_len[t].mrl.q) begin
      b = DescOverMrl;
    end else return;
    `I3C_COV_SAMPLE(tti_stream,
                    (.bad(1'b1), .desc(b), .vt(t), .service(queue_occ(FIFO_TxTarg0 + t))))
  endfunction
  // The software service of a data queue: whether software starts to wait for it now (its
  // threshold rises while not waiting), and the slowest service in us, counting one done now.
  function automatic bit thp_start(bit thld, bit thld_q, bit waiting);
    return thld && !thld_q && !waiting;
  endfunction
  function automatic int unsigned thp_max(bit done, realtime since, int unsigned max_us);
    int unsigned lat = int'($floor(($realtime - since) / 1us));
    return (done && lat > max_us) ? lat : max_us;
  endfunction
  // Samples a transfer of kind, if fast (at the top SCL rate), with the slowest service max_us.
  function automatic void cg_throughput_sample(bit tgt, thp_kind_e kind, bit fast,
                                               int unsigned max_us);
    if (fast) `I3C_COV_SAMPLE(throughput, (tgt, kind, max_us))
  endfunction

  // When to sample: one block for each part of the DUT.
  // Whether software writes 1 to the single-bit field F_ of reg2hw on this cycle.
  `define I3C_COV_WR1(F_) (u_core.reg2hw_i.F_.qe && u_core.reg2hw_i.F_.q)
  // The parameters, the resets, and the CCCs that set the Target's addresses and groups.
  bit config_sampled, in_reset = 1'b1;
  // The Virtual Targets whose Tx queue software clears now: TXBUF_CLEAR clears only suspended
  // ones, as IBIBUF_CLEAR does IBIs.
  logic [i3c_reg_pkg::MaxTargets-1:0] txbuf_clr;
  assign txbuf_clr = {i3c_reg_pkg::MaxTargets{u_core.reg2hw_i.targ_pio_control.txbuf_clear.qe}} &
                     u_core.reg2hw_i.targ_pio_control.txbuf_clear.q &
                     u_core.reg2hw_i.targ_pio_control.tx_suspended.q;
  // The group slots that a CCC changes: any for SETGRPA, else those holding a Virtual Target.
  function automatic logic [i3c_pkg::NumGroups-1:0] grp_changed();
    logic [i3c_pkg::NumGroups-1:0] changed;
    for (int unsigned g = 0; g < i3c_pkg::NumGroups; g++) begin
      changed[g] = `I3C_COV_TFSM.grp_targ_de_o[g] && (`I3C_COV_TCCC.ccc == SETGRPA ||
                    |(u_core.reg2hw_i.targ_group[g].targets.q[NumTargets-1:0] &
                      `I3C_COV_TCCC.targets));
    end
    return changed;
  endfunction
  always @(posedge clk_i or negedge rst_ni) begin
    if (rst_ni !== 1'b1) begin
      if (!in_reset) begin
        cg_reset_sample(RstHard);
        cg_tgt_addr_sample(AddrHardRst, '1);
        cg_virtual_target_sample('1, VtRstAll);
      end
      in_reset <= 1'b1;
    end else begin
      in_reset <= 1'b0;
      if (!config_sampled) begin
        `I3C_COV_SAMPLE(
            config,
            (PrimaryCtrl, Target, NumTargets, ClkFreq / 1_000_000, HalfCycleScl, SWDirectMsgBuf,
             SWDirEnIFetch, TargetExt))
      end
      config_sampled <= 1'b1;
      if (u_core.ctrl_sw_reset) cg_reset_sample(RstCtrlSoft);
      if (u_core.targ_sw_reset) begin
        cg_reset_sample(RstTargSoft);
        cg_tgt_addr_sample(AddrTargSoftRst, '1);
        cg_virtual_target_sample('1, VtRstAll);
      end
      if (`I3C_COV_WR1(reset_control.cmd_queue_rst)) cg_reset_sample(RstCmdQueue);
      if (`I3C_COV_WR1(reset_control.resp_queue_rst)) cg_reset_sample(RstRespQueue);
      if (`I3C_COV_WR1(reset_control.ibi_queue_rst)) cg_reset_sample(RstIbiQueue);
      if (`I3C_COV_WR1(reset_control.tx_fifo_rst)) cg_reset_sample(RstTxFifo);
      if (`I3C_COV_WR1(reset_control.rx_fifo_rst)) cg_reset_sample(RstRxFifo);
      if (`I3C_COV_WR1(targ_pio_control.rxbuf_clear)) cg_reset_sample(RstTargRxBuf);
      if (u_core.async_evt_rst) cg_reset_sample(RstAsyncEvtQ);
      if (`I3C_COV_WR1(buffer_control.clear)) cg_reset_sample(RstBufClear);
      if (
          `I3C_COV_WR1(targ_pio_control.ibibuf_clear)
          && u_core.reg2hw_i.targ_pio_control.ibi_suspended.q) begin
        cg_reset_sample(RstTargIbiBuf);
      end
      if (|txbuf_clr) cg_reset_sample(RstTargTxBuf);
      if (|NumTargets'(txbuf_clr)) begin
        cg_virtual_target_sample(NumTargets'(txbuf_clr), ($countones(NumTargets'(txbuf_clr)
                                 ) == 1) ? VtRstOne : VtRstSeveral);
      end
      // A write: the first Rx descriptor, with Targets (bits 26:23) and IsGroup (bit 15).
      if (u_core.fifo_in[FIFO_RxDTarg].wvalid && u_core.fifo_out[FIFO_RxDTarg].wready &&
          u_core.fifo_in[FIFO_RxDTarg].wdata[31]) begin
        cg_virtual_target_sample(
            u_core.fifo_in[FIFO_RxDTarg].wdata[23+:NumTargets],
            u_core.fifo_in[FIFO_RxDTarg].wdata[15] ? VtGroupWrite : VtPrivWrite);
      end
      // A read: a Virtual Target drops its descriptor (Notify clear), not suspended or emptied.
      for (int unsigned t = 0; t < NumTargets; t++) begin
        if (u_core.fifo_in[FIFO_TxDTarg0 + t].rready && u_core.fifo_out[FIFO_TxDTarg0 + t].rvalid &&
            !u_core.fifo_out[FIFO_TxDTarg0 + t].rdata[31] &&
            !u_core.reg2hw_i.targ_pio_control.tx_suspended.q[t] &&
            !`I3C_COV_TFSM.sink_rready[2 * (t + 1) + 1]) begin
          cg_virtual_target_sample(NumTargets'(1) << t, VtPrivRead);
        end
      end
      if (tgt_arb_issue()) cg_virtual_target_arb_sample();
      if (tgt_addr_ccc()) cg_tgt_addr_sample(tgt_addr_ccc_ev(), `I3C_COV_TCCC.targets);
      // A Direct CCC is counted when its address is ACKed, in the tgt_ccc_cg sample below.
      if (`I3C_COV_TCCC.wr_commit && i3c_pkg::broadcast_ccc(`I3C_COV_TCCC.ccc)) begin
        cg_virtual_target_sample(`I3C_COV_TCCC.targets, VtBcastCcc);
      end
      if (`I3C_COV_TCCC.wr_commit && |`I3C_COV_TCCC.targets) begin
        unique case (`I3C_COV_TCCC.ccc)
          SETGRPA:  cg_group_sample(grp_changed(), GrpSetgrpa);
          RSTGRPA:  cg_group_sample(grp_changed(), GrpRstgrpa);
          RSTGRPAB: cg_group_sample(grp_changed(), GrpRstgrpab);
          RSTDAA:   cg_group_sample(grp_changed(), GrpRstdaa);
          default:  ;
        endcase
      end
      if (tgt_addr_answer()) begin
        // An empty slot's address counts only if it is no Virtual Target's nor 7'h7E.
        if (`I3C_COV_TTRX.trans.targ_id == TargIDNoMatch) begin
          cg_group_sample(grp_slots(`I3C_COV_TTRX.trans.addr), grp_xfer_cmd(),
                          `I3C_COV_TTRX.state_q == `I3C_COV_TTRX.State_AckAddr);
        end
        // SETDASA and SETNEWDA, ACKed or NACKed, for each Virtual Target with the address.
        if (`I3C_COV_TTRX.ccc_state_q == CCC_SegAddr &&
            `I3C_COV_TTRX.trans.cmd inside {SETDASA, SETNEWDA}) begin
          cg_tgt_addr_sample((`I3C_COV_TTRX.trans.cmd == SETDASA) ? AddrSetdasa : AddrSetnewda,
                             tgt_addr_vts(`I3C_COV_TTRX.trans.addr));
        end
      end
    end
  end

  // The Controller. The command is kept from CmdDecode: the queue moves on before it ends.
  ctrl_cmd_t    cmd_q;
  logic [2:0]   rsp_attr_q;  // Type, WROC and DDR of the response that the FSM waits to post.
  bit rsp_wroc_q, rsp_ddr_q, rsp_post_q;  // rsp_post stays high until the response is written.
  bit [NumCe-1:0] ctrl_err_q;
  stall_phase_e ctrl_stall_ph;
  bit ctrl_stall_counted, ctrl_hj_q, ctrl_hdr_par_q, ctrl_hdr_crc_q, pio_abort_q;
  int unsigned ctrl_stall_cycles, ctrl_ibi_bytes;  // IBI payload bytes written so far.
  int unsigned ctrl_tbit_max;  // The longest read T-bit stall of this command.
  occ_e       pio_occ_q                                                               [PioRx+1];
  bit         pio_thld_q                                                              [PioRx+1];
  bit         ctrl_ibi_no_cmd;  // Did the Controller leave Idle with no command?
  bit         ctrl_ibi_split;  // Has the IBI payload filled a segment before its end?
  bit         ctrl_in_hdr;  // Did the last command end in HDR-DDR with a Restart?
  bit         ctrl_off_armed;  // Has software disabled the Controller?
  off_state_e ctrl_off_st;
  logic [63:0] daa_id, daa_prev;  // PID, BCR and DCR: this Target's and the last.
  // The AON edges so far at which clk_i had stopped, or rst_ni was active; and their counts as
  // software disabled the Controller.
  int unsigned aon_clk_off_cnt, aon_rst_cnt, ctrl_off_clk_cnt, ctrl_off_rst_cnt;
  // The software service of the Controller's data queues, by rnw: Tx (0) and Rx (1).
  logic [1:0] ctrl_thp_thld, ctrl_thp_srv, ctrl_thp_start, ctrl_thp_done;
  bit [1:0] ctrl_thp_thld_q, ctrl_thp_wait;
  realtime ctrl_thp_t[2];
  int unsigned ctrl_thp_max_us[2];
  assign ctrl_thp_thld  = {u_core.pio_interrupts.rx_thld, u_core.pio_interrupts.tx_thld};
  assign ctrl_thp_srv   = {u_core.fifo_in[FIFO_RxBuf].rready && u_core.fifo_out[FIFO_RxBuf].rvalid,
                           u_core.fifo_in[FIFO_TxBuf].wvalid && u_core.fifo_out[FIFO_TxBuf].wready};
  assign ctrl_thp_start = ctrl_thp_thld & ~ctrl_thp_thld_q & ~ctrl_thp_wait;
  assign ctrl_thp_done  = ctrl_thp_srv & (ctrl_thp_wait | ctrl_thp_start);
  // The slowest service of the Controller's Tx (0) or Rx (1) queue, counting one now.
  function automatic int unsigned ctrl_thp_max_now(bit rnw);
    return thp_max(ctrl_thp_done[rnw], ctrl_thp_start[rnw] ? $realtime : ctrl_thp_t[rnw],
                   ctrl_thp_max_us[rnw]);
  endfunction
  // Whether the FSM posts a response now; it stays posted until the response is written.
  function automatic bit ctrl_post_rise();
    return `I3C_COV_CFSM.rsp_post && !rsp_post_q;
  endfunction
  // Whether the Controller's command ends now: its response is dropped, or posted. A command
  // that fails decoding is no transfer.
  function automatic bit ctrl_ended();
    return `I3C_COV_CFSM.rsp_drop || (ctrl_post_rise() && !`I3C_COV_CFSM.rsp_info.dec_err);
  endfunction
  // How the Controller's command ends now.
  function automatic xfer_end_e ctrl_ending();
    if (!ctrl_post_rise() || `I3C_COV_CFSM.rsp_info.dec_err) begin
      return cmd_q.a.toc ? EndStop : EndRepStart;
    end
    unique case (rsp_status())
      ErrStatus_SUCCESS:    return cmd_q.a.toc ? EndStop : EndRepStart;
      ErrStatus_NACK:       return EndNack;
      ErrStatus_HCAborted:  return EndAborted;
      ErrStatus_BusAborted: return cmd_q.i2c_xfer ? EndI2cDataNack : EndAborted;
      default:              return EndError;
    endcase
  endfunction
  // Whether the Controller decodes a new command now; a retry decodes it again.
  function automatic bit ctrl_cmd_new();
    return `I3C_COV_CFSM.state_q == CmdDecode && !`I3C_COV_CFSM.cmd_state.started;
  endfunction
  // The longest read T-bit stall of this command, before a stall that ends now.
  function automatic int unsigned ctrl_tbit_now();
    return (ctrl_ended() || ctrl_cmd_new()) ? 0 : ctrl_tbit_max;
  endfunction
  // The Targets that this Address Assignment committed, before one that commits now.
  function automatic int unsigned daa_n_now();
    return ctrl_cmd_new() ? 0 : daa_n;
  endfunction
  // The ID that DAA commits now: its upper half came first.
  function automatic logic [63:0] daa_id_now();
    logic [63:0] id = daa_id;
    id[31:0] = `I3C_COV_CFSM.trx_rdata_i.rdata;
    return id;
  endfunction
  // The highest bit at which the ID that DAA commits now differs from the Target before it.
  function automatic int unsigned daa_lost_bit();
    logic [63:0] x = daa_id_now() ^ daa_prev;
    int unsigned lost;
    for (int b = 0; b < $bits(x); b++) if (x[b]) lost = b;
    return lost;
  endfunction
  // The IBI payload bytes written so far, and whether the payload has filled a segment before its
  // end; each counts a write now.
  function automatic int unsigned ctrl_ibi_bytes_now();
    return ((`I3C_COV_CFSM.state_q == WaitArb) ? 0 : ctrl_ibi_bytes) +
           (`I3C_COV_CFSM.ibi_write ? `I3C_COV_CFSM.rx_len : 0);
  endfunction
  function automatic bit ctrl_ibi_split_now();
    return ((`I3C_COV_CFSM.state_q == WaitArb) ? 1'b0 : ctrl_ibi_split) ||
           (`I3C_COV_CFSM.ibi_write && `I3C_COV_CFSM.ibi_segmax && !`I3C_COV_CFSM.ibi_rlast);
  endfunction
  // What follows a Controller stall that ends now.
  function automatic stall_next_e ctrl_stall_next();
    case (`I3C_COV_CTRX.req_q.req)
      CReqType_SDRStop:     return StallNextStop;
      CReqType_SDRRepStart: return StallNextSr;
      default:              return StallNextCont;
    endcase
  endfunction
  // The HDR-DDR word that the Controller transceiver handles now.
  function automatic hdr_word_e ctrl_hdr_word();
    case (`I3C_COV_CTRX.req_q.req)
      CReqType_CommandWord: return HdrWordCmd;
      CReqType_DataWord:    return HdrWordData;
      CReqType_CRCWord:     return HdrWordCrc;
      default:              return HdrWordOther;
    endcase
  endfunction
  // Samples the Controller's command as it ends.
  function automatic void cg_ctrl_end_sample(xfer_end_e ending);
    if (cmd_q.sdr_priv) begin
      `I3C_COV_SAMPLE(ctrl_sdr_xfer, (cmd_q.a.rnw, cmd_q.a.data_len, ending, cmd_q.a.mode))
    end
    if (cmd_q.i2c_xfer) begin
      `I3C_COV_SAMPLE(i2c_xfer, (cmd_q.a.mode, cmd_q.a.rnw, ending, cmd_q.a.data_len))
    end
    if (cmd_q.a.is_ccc) begin
      `I3C_COV_SAMPLE(ctrl_ccc, (cmd_q.a.ccc, cmd_q.a.has_defb, cmd_q.a.defb, ending))
    end
    cg_ccc_retry_sample(cmd_q, ending);
    // The bytes in the last data word; an Immediate command has no queued data.
    if (cmd_q.a.data_len != 0 &&
        cmd_q.a.attr inside {CmdAttr_RegTransfer, CmdAttr_ComboTransfer}) begin
      `I3C_COV_SAMPLE(pio_queue,
                      (.q(cmd_q.a.rnw ? PioRx : PioTx), .tail(1), .bytes(cmd_q.a.data_len[1:0])))
    end
    if (ctrl_tbit_max >= Stall100UsCyc) begin
      `I3C_COV_SAMPLE(ctrl_stall, (.phase(StallReadTbit), .cycles(ctrl_tbit_max), .at_end(1),
                                   .ending(ending)))
    end
    cg_ctrl_error_sample(ending);
    cg_ctrl_daa_sample(cmd_q, ending);
    if (cmd_q.a.ddr) begin
      `I3C_COV_SAMPLE(hdr_ddr, (1'b0, cmd_q.a.rnw, cmd_q.a.data_len, !ctrl_in_hdr, ending))
    end
    if (cmd_q.sdr_priv || cmd_q.a.ddr) begin
      cg_throughput_sample(1'b0,
                           cmd_q.a.ddr ? ThpDdr : (ending == EndRepStart) ? ThpB2b :
                           cmd_q.a.rnw ? ThpRead : ThpWrite,
                           cmd_q.a.ddr || cmd_q.a.mode == XferMode_SDR0,
                           ctrl_thp_max_now(cmd_q.a.rnw));
    end
  endfunction
  always @(posedge clk_i) begin
    if (rst_ni !== 1'b1) begin
      cmd_q             <= '0;
      rsp_attr_q        <= '0;
      rsp_wroc_q        <= 1'b0;
      rsp_ddr_q         <= 1'b0;
      rsp_post_q        <= 1'b0;
      ctrl_err_q        <= '0;
      ctrl_err_wait     <= 0;
      ctrl_stall_cycles <= 0;
      ctrl_tbit_max     <= 0;
      pio_occ_q         <= '{default: OccEmpty};
      pio_thld_q        <= '{default: 1'b0};
      pio_abort_q       <= 1'b0;
      ctrl_hj_q         <= 1'b0;
      ctrl_hdr_par_q    <= 1'b0;
      ctrl_hdr_crc_q    <= 1'b0;
      ctrl_thp_thld_q   <= '0;
      ctrl_thp_wait     <= '0;
    end else begin
      for (int i = 0; i < 2; i++) begin
        if (ctrl_thp_start[i]) ctrl_thp_t[i] <= $realtime;
        ctrl_thp_max_us[i] <= ctrl_thp_max_now(i);
      end
      ctrl_thp_wait   <= (ctrl_thp_wait | ctrl_thp_start) & ~ctrl_thp_done;
      ctrl_thp_thld_q <= ctrl_thp_thld;
      rsp_post_q      <= `I3C_COV_CFSM.rsp_post;
      if (ctrl_ended()) begin
        cg_ctrl_end_sample(ctrl_ending());
        ctrl_tbit_max <= 0;
        if (ctrl_err_wait != 0) ctrl_err_wait <= (ctrl_err_wait + 1) % 3;
        ctrl_in_hdr <= cmd_q.a.ddr && ctrl_ending() == EndRepStart;
        if (cmd_q.sdr_priv || cmd_q.a.ddr) ctrl_thp_max_us[cmd_q.a.rnw] <= 0;
      end
      // Each Controller error as it rises, after the endings above. A reset or disable drops it.
      if (u_core.ctrl_sw_reset || !u_core.ctrl_enabled) ctrl_err_wait <= 0;
      for (int i = 0; i < NumCe; i++) begin
        if (`I3C_COV_CFSM.ctrl_error_o[i] && !ctrl_err_q[i]) begin
          ctrl_err_ce   <= i;
          ctrl_err_st   <= `I3C_COV_CFSM.state_q;
          ctrl_err_ddr  <= `I3C_COV_CFSM.cmd_attrs.ddr;
          ctrl_err_wait <= 1;
        end
      end
      ctrl_err_q <= `I3C_COV_CFSM.ctrl_error_o;
      if (`I3C_COV_CFSM.cmd_complete) cg_cmd_desc_sample();
      if (ctrl_post_rise()) begin
        `I3C_COV_SAMPLE(
            resp_status,
            (rsp_status(), rsp_attr_q, rsp_wroc_q, 1'b1, `I3C_COV_CFSM.rsp_desc_wfull_i,
             rsp_ddr_q))
      end
      if (`I3C_COV_CFSM.rsp_drop) begin
        `I3C_COV_SAMPLE(resp_status, (ErrStatus_SUCCESS, rsp_attr_q, rsp_wroc_q, 1'b0, 1'b0,
                                     rsp_ddr_q))
      end
      if (`I3C_COV_CFSM.rsp_next.pending && !`I3C_COV_CFSM.rsp_info.pending) begin
        rsp_attr_q <= `I3C_COV_CFSM.cmd_attrs.attr;
        rsp_wroc_q <= `I3C_COV_CFSM.cmd_attrs.wroc;
        rsp_ddr_q  <= `I3C_COV_CFSM.cmd_attrs.ddr;
      end
      if (`I3C_COV_CFSM.state_q == WaitAckb && `I3C_COV_CFSM.trx_avalid_i &&
          `I3C_COV_CFSM.trx_arb_i.nack && `I3C_COV_CFSM.trans_type == TransType_Cmd) begin
        cmd_q.nacks <= cmd_q.nacks + 1;
      end
      if (`I3C_COV_CFSM.state_q == CmdDecode) begin
        cmd_q.sdr_priv <= ctrl_priv() && !`I3C_COV_CFSM.cmd_attrs.i2c;
        cmd_q.i2c_xfer <= ctrl_priv() && `I3C_COV_CFSM.cmd_attrs.i2c;
        cmd_q.a        <= `I3C_COV_CFSM.cmd_attrs;
        // A retry decodes the command again; keep its count from the first try.
        if (ctrl_cmd_new()) begin
          ctrl_tbit_max   <= 0;
          cmd_q.dat_retry <= `I3C_COV_CFSM.dat_entry.dev_nack_retry_cnt;
          cmd_q.nacks     <= '0;
          daa_n           <= 0;
          daa_wrap        <= 1'b0;
        end
        // A Target Reset Pattern command; CmdDecode lasts one cycle.
        if (`I3C_COV_CFSM.state_d != CmdDecErr &&
            `I3C_COV_CFSM.cmd_attrs.attr == CmdAttr_InternalCtrl &&
            `I3C_COV_CFSM.cmd_intn.mipi_cmd == MIPICmd_TargRstPattern) begin
          `I3C_COV_SAMPLE(reset_action,
                          (.smp(RstSmpCmd), .op(i3c_reset_op_type_e'(
                                         `I3C_COV_CFSM.cmd_intn.mipi_reserved[13:12]))))
        end
      end
      // Each Target that DAA commits, with the first bit that differs from the Target before it.
      if (`I3C_COV_CFSM.dct_we_o && !`I3C_COV_CFSM.dct_wupper) begin
        daa_id[63:32] <= `I3C_COV_CFSM.trx_rdata_i.rdata;
      end
      if (`I3C_COV_CFSM.dct_we_o && `I3C_COV_CFSM.dct_wupper) begin
        daa_id[31:0] <= `I3C_COV_CFSM.trx_rdata_i.rdata;
        if (daa_n_now() != 0 && daa_id_now() != daa_prev) begin
          `I3C_COV_SAMPLE(ctrl_daa, (.arb(1'b1), .lost_bit(daa_lost_bit())))
        end
        if (`I3C_COV_CFSM.dct_idx_o == i3c_pkg::NumDCTEntries - 1) daa_wrap <= 1'b1;
        daa_prev <= daa_id_now();
        daa_n    <= daa_n_now() + 1;
      end
      // Each disable of the Controller, sampled as software enables it again.
      if (`I3C_COV_WR1(hc_control.bus_enable) && ctrl_off_armed) begin
        `I3C_COV_SAMPLE(sleep_wake,
                        (.tgt(1'b0), .st(ctrl_off_st),
                         .clk_off(aon_clk_off_cnt != ctrl_off_clk_cnt),
                         .rst(aon_rst_cnt != ctrl_off_rst_cnt)))
        ctrl_off_armed <= 1'b0;
      end
      if (u_core.reg2hw_i.hc_control.bus_enable.qe &&
          !u_core.reg2hw_i.hc_control.bus_enable.q) begin
        ctrl_off_armed   <= 1'b1;
        ctrl_off_clk_cnt <= aon_clk_off_cnt;
        ctrl_off_rst_cnt <= aon_rst_cnt;
        ctrl_off_st      <= (`I3C_COV_CFSM.state_q inside {SendAckb, IBICheck, IBIRxData, IBIRxWait,
                                                          HotJoin}) ? OffIbi :
                            !(`I3C_COV_CFSM.state_q inside {Idle, Inactive}) ? OffXfer :
                            !u_core.fifo_state[FIFO_CmdQ].empty ? OffQueued : OffIdle;
      end
      // Each stall of the transceiver as it ends, with its phase as it started.
      if (`I3C_COV_CTRX.state_q == `I3C_COV_CTRX.State_Stalling) begin
        if (ctrl_stall_cycles == 0) begin
          ctrl_stall_counted <= ctrl_stall_counts();
          ctrl_stall_ph      <= ctrl_stall_phase();
        end
        ctrl_stall_cycles <= ctrl_stall_cycles + 1;
      end else if (ctrl_stall_cycles != 0) begin
        if (ctrl_stall_counted) begin
          `I3C_COV_SAMPLE(ctrl_stall, (ctrl_stall_ph, ctrl_stall_cycles, ctrl_stall_next()))
          if (ctrl_stall_ph == StallReadTbit && ctrl_stall_cycles > ctrl_tbit_now()) begin
            ctrl_tbit_max <= ctrl_stall_cycles;
          end
        end
        ctrl_stall_cycles <= 0;
      end
      if (`I3C_COV_CFSM.dat_re_o) `I3C_COV_SAMPLE(dat_dct, (0, `I3C_COV_CFSM.dat_idx_o, DatHwRead))
      if (u_core.u_controller.sw_dat_req_i && u_core.u_controller.sw_dat_gnt_o &&
          u_core.u_controller.sw_dat_we_i) begin
        `I3C_COV_SAMPLE(
            dat_dct,
            (1'b0, u_core.u_controller.sw_dat_addr_i >> 1,
             // A command awaiting a retry is still in progress while the Controller is idle.
             (`I3C_COV_CFSM.cmd_state.started &&
              u_core.u_controller.sw_dat_addr_i >> 1 == `I3C_COV_CFSM.cmd_state.dev_index) ?
                 DatSwWriteInUse :
             (`I3C_COV_CFSM.state_q inside {Idle, Inactive}) ? DatSwWriteIdle : DatSwWriteBusy))
      end
      if (`I3C_COV_CFSM.dct_we_o) `I3C_COV_SAMPLE(dat_dct, (1, `I3C_COV_CFSM.dct_idx_o, DctHwWrite))
      if (u_core.u_controller.sw_dct_req_i && u_core.u_controller.sw_dct_gnt_o &&
          !u_core.u_controller.sw_dct_we_i) begin
        `I3C_COV_SAMPLE(dat_dct, (1'b1, u_core.u_controller.sw_dct_addr_i >> 2, DctSwRead))
      end
      for (int q = PioCmd; q <= PioRx; q++) begin
        if (u_core.ctrl_enabled && (pio_occ(pio_q_e'(q)) != pio_occ_q[q] ||
                                    pio_thld(pio_q_e'(q)) != pio_thld_q[q])) begin
          `I3C_COV_SAMPLE(pio_queue, (.q(pio_q_e'(q)), .occ(pio_occ(pio_q_e'(q))),
                                      .thld(pio_thld(pio_q_e'(q))),
                                      .lvl(pio_thld_lvl(pio_q_e'(q)))))
        end
        if (u_core.ctrl_enabled) begin
          pio_occ_q[q]  <= pio_occ(pio_q_e'(q));
          pio_thld_q[q] <= pio_thld(pio_q_e'(q));
        end
      end
      if (`I3C_COV_WR1(hc_control.abort)) cg_abort_timeout_sample(AbortHc);
      if (u_core.reg2hw_i.pio_control.abort.q && !pio_abort_q) cg_abort_timeout_sample(AbortPio);
      if (u_core.hc_interrupts.hc_warn_cmd_seq_stall) cg_abort_timeout_sample(SeqStall);
      if (u_core.hc_interrupts.hc_err_cmd_seq_timeout) cg_abort_timeout_sample(SeqTimeout);
      pio_abort_q <= u_core.reg2hw_i.pio_control.abort.q;
      unique case (`I3C_COV_CFSM.state_q)
        Idle:     ctrl_ibi_no_cmd <= 1'b1;
        CmdBegin: ctrl_ibi_no_cmd <= 1'b0;
        WaitArb: begin
          if (`I3C_COV_CFSM.trx_aready_o && `I3C_COV_CFSM.trx_arb_i.arb_lost) begin
            cg_ctrl_ibi_req_sample(ctrl_ibi_no_cmd);
          end
        end
        default: begin
        end
      endcase
      ctrl_ibi_bytes <= ctrl_ibi_bytes_now();
      ctrl_ibi_split <= ctrl_ibi_split_now();
      if (`I3C_COV_CFSM.ibi_response) begin
        `I3C_COV_SAMPLE(ctrl_ibi, (.done(1'b1), .bytes(ctrl_ibi_bytes_now()),
                                   .split(ctrl_ibi_split_now())))
      end
      if (`I3C_COV_CFSM.state_q == HotJoin && !ctrl_hj_q) begin
        `I3C_COV_SAMPLE(hot_join,
                        (.tgt(0), .idle(ctrl_ibi_no_cmd), .acked(!`I3C_COV_CFSM.nacked),
            .notify(`I3C_COV_CFSM.reg2hw_i.ibi_notify_ctrl.notify_hj_rejected.q)))
      end
      ctrl_hj_q <= (`I3C_COV_CFSM.state_q == HotJoin);
      // Each parity or CRC-5 error in HDR-DDR, and each transfer command for an unsupported mode.
      if (`I3C_COV_CTRX.parity_error && !ctrl_hdr_par_q) begin
        `I3C_COV_SAMPLE(hdr_fault, (HdrParity, ctrl_hdr_word(), 0))
      end
      if (`I3C_COV_CTRX.crc5_error && !ctrl_hdr_crc_q) begin
        `I3C_COV_SAMPLE(hdr_fault, (HdrCrc, ctrl_hdr_word(), 0))
      end
      ctrl_hdr_par_q <= `I3C_COV_CTRX.parity_error;
      ctrl_hdr_crc_q <= `I3C_COV_CTRX.crc5_error;
      if (`I3C_COV_CFSM.state_q == CmdDecErr && !`I3C_COV_CFSM.cmd_attrs.i2c &&
          `I3C_COV_CFSM.cmd_attrs.attr inside {CmdAttr_RegTransfer,
                                               CmdAttr_ImmTransfer, CmdAttr_ComboTransfer} &&
          !mode_supported(
              `I3C_COV_CFSM.cmd_attrs.mode, 1'b0
          )) begin
        `I3C_COV_SAMPLE(hdr_fault, (HdrUnsupported, HdrWordEntry, 0))
      end
    end
  end

  // The Target. The transfers, CCCs, errors and bus gaps count only while it is enabled.
  logic [NumTargets+1:0] tgt_evt_req_q;
  bit tgt_ibi_at_head;  // Is an IBI descriptor at the head of the queue?
  bit tgt_ibi_issued;  // Has the FSM passed the IBI to the transceiver, not yet taken?
  realtime tgt_ibi_head_t;
  targ_phase_e tgt_ibi_ph_q;
  bit tgt_ibi_won;  // Has an IBI request won arbitration, awaiting ACK/NACK?
  bit tgt_ibi_hj, tgt_ibi_susp_q, tgt_hdr_rtoggle_q, tgt_gap_active;
  bit tgt_sreq_seen;  // Has the Target driven its own START since the last arbitration?
  bit tgt_ibi_own;  // Did the current IBI or Hot-Join request follow the Target's own START?
  int unsigned       tgt_ibi_nacks;  // NACKs of the current IBI so far.
  logic        [4:0] tgt_hdr_st_q;
  bit tgt_stop_q, tgt_sr_q, tgt_start_q, tgt_hdrx_q, tgt_last_bit_q;
  int unsigned tgt_scl_low_cycles, tgt_gap_cycles;
  int unsigned tgt_scl_per, tgt_scl_min;  // SCL periods, in cycles of clk_i.
  bit tgt_txd_q[NumTargets];
  // The HDR-DDR transfer, from its Command Word.
  bit tgt_ddr_active, tgt_ddr_entry, tgt_ddr_rnw, tgt_ddr_nack, tgt_ddr_early;
  int unsigned tgt_ddr_words, tgt_ddr_vt;
  // The transfer, from the first data bit after the ACK to its Sr or P.
  bit tgt_xfer_active, tgt_xfer_get, tgt_xfer_rnw, tgt_xfer_tbit;
  bit tgt_xfer_has_defb;
  int unsigned tgt_xfer_bytes, tgt_xfer_vt;
  occ_e tgt_xfer_service;
  logic [7:0] tgt_xfer_ccc, tgt_xfer_defb;
  // The errors, sampled at the next STOP, Sr or HDR Exit Pattern.
  bit [NumTe-1:0] tgt_err_q, tgt_err_pend;
  int unsigned tgt_err_vt   [NumTe];
  targ_phase_e tgt_err_phase[NumTe];
  // The software service of the Target's data queues, by rnw: Rx (0) and Tx (1).
  logic [1:0] tgt_thp_thld, tgt_thp_srv, tgt_thp_start, tgt_thp_done;
  bit [1:0] tgt_thp_thld_q, tgt_thp_wait;
  realtime tgt_thp_t[2];
  int unsigned tgt_thp_max_us[2];
  assign tgt_thp_thld  = {|u_core.targ_interrupts.tx_buf_thld,
                          u_core.targ_interrupts.rx_desc_ready};
  assign tgt_thp_start = tgt_thp_thld & ~tgt_thp_thld_q & ~tgt_thp_wait;
  assign tgt_thp_done  = tgt_thp_srv & (tgt_thp_wait | tgt_thp_start);
  always_comb begin
    tgt_thp_srv[0] = u_core.fifo_in[FIFO_RxTarg].rready && u_core.fifo_out[FIFO_RxTarg].rvalid;
    tgt_thp_srv[1] = 1'b0;
    for (int unsigned t = 0; t < NumTargets; t++) begin
      tgt_thp_srv[1] |= u_core.fifo_in[FIFO_TxTarg0+t].wvalid &&
                        u_core.fifo_out[FIFO_TxTarg0+t].wready;
    end
  end
  // The slowest service of the Target's Rx (0) or Tx (1) queue, counting one now.
  function automatic int unsigned tgt_thp_max_now(bit rnw);
    return thp_max(tgt_thp_done[rnw], tgt_thp_start[rnw] ? $realtime : tgt_thp_t[rnw],
                   tgt_thp_max_us[rnw]);
  endfunction
  // The sources that Asynchronous Event e names.
  function automatic logic [31:0] async_srcs(int unsigned e);
    unique case (e)
      AsyncEv_CCC:       return `I3C_COV_TAEV.ccc_targets;
      AsyncEv_NotifyTx:  return 32'd1 << `I3C_COV_TAEV.txd_targ_id_q;
      AsyncEv_NotifyIBI: return 32'd1 << `I3C_COV_TAEV.ibi_targ_id_q;
      AsyncEv_TxSuspend: return `I3C_COV_TAEV.suspend_tx_q;
      AsyncEv_BusEvents: return `I3C_COV_TAEV.bus_events_q;
      default:           return 32'd1;  // IBI suspension names no source.
    endcase
  endfunction
  // The time at which the IBI descriptor reached the head of the queue, counting one now.
  function automatic realtime tgt_ibi_head_now();
    return (`I3C_COV_TFSM.ibi_desc_rvalid_i && !tgt_ibi_at_head) ? $realtime : tgt_ibi_head_t;
  endfunction
  // Whether the transceiver takes the IBI that the FSM passed to it now.
  function automatic bit tgt_ibi_taken();
    return tgt_ibi_issued && `I3C_COV_TFSM.ibi_src_valid && `I3C_COV_TFSM.enable_i &&
           `I3C_COV_TFSM.arb_accepted;
  endfunction
  // Whether the Target's arbitration ends now, and whether its request is a Hot-Join.
  function automatic bit tgt_arb_end();
    return tgt_ibi_ph_q == TargArbCont && targ_phase() != TargArbCont;
  endfunction
  function automatic bit tgt_ibi_hj_now();
    if (!tgt_arb_end()) return tgt_ibi_hj;
    return !`I3C_COV_TFSM.arb_data_o.ibi && `I3C_COV_TFSM.arb_data_o.addr == 7'h02;
  endfunction
  function automatic bit tgt_ibi_own_now();
    return tgt_arb_end() ? tgt_sreq_seen : tgt_ibi_own;
  endfunction
  // Whether the Target's IBI or Hot-Join request wins arbitration now, or has its result now.
  function automatic bit tgt_ibi_arb_req();
    return tgt_arb_end() && (`I3C_COV_TFSM.arb_data_o.ibi || tgt_ibi_hj_now());
  endfunction
  function automatic bit tgt_ibi_acknack();
    return tgt_ibi_won && `I3C_COV_TTRX.state_q != `I3C_COV_TTRX.State_WaitAck;
  endfunction
  function automatic bit tgt_ibi_got();
    return tgt_ibi_acknack() ||
           (tgt_ibi_arb_req() && `I3C_COV_TTRX.state_q != `I3C_COV_TTRX.State_WaitAck);
  endfunction
  // The bus result of an IBI or Hot-Join request: lost, or ACK or NACK of the request.
  function automatic tgt_ibi_result_e tgt_ibi_res();
    if (!tgt_ibi_acknack()) return IbiLost;
    return (`I3C_COV_TTRX.ccc_state_q == CCC_IBI) ? IbiAcked : IbiNacked;
  endfunction
  // The Virtual Target that sent the IBI or Target Request.
  function automatic int unsigned tgt_ibi_vt();
    int unsigned src = `I3C_COV_TFSM.ibi_src;
    return (src == 0) ? `I3C_COV_TFSM.ibi_targ_id : src - 2;
  endfunction
  // The HDR-DDR word that the Target transceiver passes on now.
  function automatic hdr_word_e tgt_hdr_word();
    case (`I3C_COV_TTRX.trx_rxd_o.dtype)
      TDType_CommandWord: return HdrWordCmd;
      TDType_DataWord:    return HdrWordData;
      TDType_CRCWord:     return HdrWordCrc;
      default:            return HdrWordOther;
    endcase
  endfunction
  // Whether the Target reads an HDR-DDR Command Word now, or sees the HDR Exit Pattern.
  function automatic bit tgt_ddr_cmd();
    return tgt_hdr_st_q == `I3C_COV_TTRX.State_RxCmdDDR &&
           `I3C_COV_TTRX.state_q inside {`I3C_COV_TTRX.State_RxPreDDR,
                                         `I3C_COV_TTRX.State_TxPreDDR,
                                         `I3C_COV_TTRX.State_TxNACKDDR};
  endfunction
  function automatic bit tgt_ddr_exit();
    return u_core.hdr_exit_det && !tgt_hdrx_q;
  endfunction
  // The data words, NACK and early end of the HDR-DDR transfer, counting this cycle.
  function automatic int unsigned tgt_ddr_words_now();
    return tgt_ddr_words + 32'(`I3C_COV_TTRX.state_q != tgt_hdr_st_q &&
                               `I3C_COV_TTRX.state_q inside {`I3C_COV_TTRX.State_RxDataDDR,
                                                             `I3C_COV_TTRX.State_TxDataDDR});
  endfunction
  function automatic bit tgt_ddr_nack_now();
    return tgt_ddr_nack || `I3C_COV_TTRX.state_q == `I3C_COV_TTRX.State_TxNACKDDR;
  endfunction
  function automatic bit tgt_ddr_early_now();
    return tgt_ddr_early || (tgt_hdr_st_q == `I3C_COV_TTRX.State_TxPreDDR &&
                             `I3C_COV_TTRX.state_q == `I3C_COV_TTRX.State_RxCmdDDR);
  endfunction
  // Each rise of STOP, Sr, START or the HDR Exit Pattern, as the Target detects it.
  function automatic bit tgt_stop_rise();
    return `I3C_COV_TTRX.stop_det && !tgt_stop_q;
  endfunction
  function automatic bit tgt_sr_rise();
    return `I3C_COV_TTRX.rep_start_det && !tgt_sr_q;
  endfunction
  function automatic bit tgt_start_rise();
    return `I3C_COV_TTRX.start_det && !tgt_start_q;
  endfunction
  function automatic bit tgt_hdrx_rise();
    return u_core.hdr_exit_det && !tgt_hdrx_q;
  endfunction
  // Whether SCL rises now and ends a period of the Target's SCL.
  function automatic bit tgt_scl_period_end();
    return `I3C_COV_TTRX.scl_i !== 1'b0 && tgt_scl_low_cycles != 0;
  endfunction
  // The shortest SCL period of the transfer, counting one that ends now.
  function automatic int unsigned tgt_scl_min_now();
    int unsigned shortest = (u_core.targ_enabled && tgt_ddr_cmd()) ? '1 : tgt_scl_min;
    return (tgt_scl_period_end() && tgt_scl_per < shortest) ? tgt_scl_per : shortest;
  endfunction
  // Whether the Target ends a byte of its transfer now: its ninth bit.
  function automatic bit tgt_byte_end();
    return `I3C_COV_TTRX.last_bit && !tgt_last_bit_q &&
           `I3C_COV_TTRX.state_q inside {`I3C_COV_TTRX.State_RxSDR, `I3C_COV_TTRX.State_TxSDR};
  endfunction
  // The bytes of the transfer, and its last T-bit, counting a byte that ends now.
  function automatic int unsigned tgt_xfer_bytes_now();
    return tgt_xfer_bytes + 32'(tgt_byte_end());
  endfunction
  function automatic bit tgt_xfer_tbit_now();
    return tgt_byte_end() ? `I3C_COV_TTRX.sda_nq[0][8] : tgt_xfer_tbit;
  endfunction
  // Samples the Target's transfer as it ends at a STOP or Sr.
  function automatic void cg_tgt_xfer_sample(bit sr);
    int unsigned bytes = tgt_xfer_bytes_now();
    bit          tbit = tgt_xfer_tbit_now();
    if (tgt_xfer_get) begin
      cg_ccc_limits_get_sample(tgt_xfer_ccc, tgt_xfer_has_defb, tgt_xfer_defb, bytes, tgt_xfer_vt);
      return;
    end
    `I3C_COV_SAMPLE(tgt_sdr_xfer,
                    (tgt_xfer_rnw, bytes, tgt_xfer_service,
                     !tgt_xfer_rnw ? (sr ? TEndWriteSr : TEndWriteStop) :
                     !tbit ? TEndReadByTarget : sr ? TEndReadSr : TEndReadStop))
    cg_ccc_limits_xfer_sample(tgt_xfer_rnw, bytes, tgt_xfer_vt, !tbit);
    `I3C_COV_SAMPLE(tti_stream,
                    (.bad(1'b0), .rnw(tgt_xfer_rnw), .service(tgt_xfer_service),
        .vt(tgt_xfer_vt), .len(len_vs_lim(bytes, 4 * u_core.fifo_cfg[tgt_xfer_rnw ?
            FIFO_TxTarg0 + tgt_xfer_vt : FIFO_RxTarg].size))))
    cg_throughput_sample(1'b1, sr ? ThpB2b : tgt_xfer_rnw ? ThpRead : ThpWrite,
                         10 * tgt_scl_min_now() <= CyclesPerUs, tgt_thp_max_now(tgt_xfer_rnw));
  endfunction
  always @(posedge clk_i) begin
    if (rst_ni !== 1'b1) begin
      tgt_act_state     <= '0;
      tgt_evt_req_q     <= '0;
      tgt_ibi_at_head   <= 1'b0;
      tgt_ibi_issued    <= 1'b0;
      tgt_ibi_ph_q      <= TargIdle;
      tgt_ibi_won       <= 1'b0;
      tgt_ibi_nacks     <= 0;
      tgt_ibi_susp_q    <= 1'b0;
      tgt_sreq_seen     <= 1'b0;
      tgt_ibi_own       <= 1'b0;
      tgt_hdr_rtoggle_q <= 1'b0;
      tgt_hdr_st_q      <= '0;
      tgt_ddr_active    <= 1'b0;
      tgt_txd_q         <= '{default: 1'b0};
      tgt_thp_thld_q    <= '0;
      tgt_thp_wait      <= '0;
    end else begin
      for (int i = 0; i < 2; i++) begin
        if (tgt_thp_start[i]) tgt_thp_t[i] <= $realtime;
        tgt_thp_max_us[i] <= tgt_thp_max_now(i);
      end
      tgt_thp_wait   <= (tgt_thp_wait | tgt_thp_start) & ~tgt_thp_done;
      tgt_thp_thld_q <= tgt_thp_thld;
      // Each event as its arbitration request rises, and each HJ_REQUEST, for each Virtual Target.
      if (`I3C_COV_TFSM.ibi_arb_req[0] && !tgt_evt_req_q[0]) begin
        cg_event_state_sample(EvIbi, `I3C_COV_TFSM.ibi_targ_id);
      end
      for (int unsigned t = 0; t < NumTargets; t++) begin
        if (`I3C_COV_TFSM.ibi_arb_req[t+2] && !tgt_evt_req_q[t+2]) cg_event_state_sample(EvPrn, t);
        if (`I3C_COV_WR1(targ_control.hj_request)) cg_event_state_sample(EvHotJoin, t);
        if (u_core.hw2reg_o.targ_info[t].as.de) begin
          tgt_act_state[t] <= u_core.hw2reg_o.targ_info[t].as.d;
        end
      end
      tgt_evt_req_q <= `I3C_COV_TFSM.ibi_arb_req;
      for (int unsigned e = 0; e < AsyncEv_Count; e++) begin
        for (int unsigned i = 0; i < 32; i++) begin
          if (`I3C_COV_TAEV.async_gnt[e] && |(async_srcs(e) & (32'd1 << i))) begin
            cg_async_event_sample(e, i, 1'b0, $countones(async_srcs(e)) > 1);
          end
        end
        if (`I3C_COV_TAEV.evt_lost[e]) cg_async_event_sample(e, 0, 1'b1);
      end
      // Each IBI as the transceiver takes the request that the queue won.
      if (`I3C_COV_TFSM.ibi_desc_rvalid_i && !tgt_ibi_at_head) begin
        tgt_ibi_at_head <= 1'b1;
        tgt_ibi_head_t  <= $realtime;
      end
      if (!`I3C_COV_TFSM.ibi_src_valid) tgt_ibi_issued <= 1'b0;
      if (tgt_ibi_taken()) begin
        tgt_ibi_issued <= 1'b0;
        tgt_ibi_nacks  <= 0;
        `I3C_COV_SAMPLE(tgt_ibi,
                        (.smp(IbiSend), .vt(`I3C_COV_TFSM.ibi_targ_id),
            .mdb(`I3C_COV_TFSM.ibi_stat_desc.mdb),
            .delay_us(int'($floor(($realtime - tgt_ibi_head_now()) / 1us))),
            .len(len_vs_lim(`I3C_COV_TFSM.ibi_stat_desc.data_length,
                            u_core.reg2hw_i.targ_ibi_len[`I3C_COV_TFSM.ibi_targ_id].q))))
        tgt_ibi_at_head <= 1'b0;
      end
      if (tgt_arb_issue() && `I3C_COV_TFSM.ibi_arb_winner == 0) tgt_ibi_issued <= 1'b1;
      if (!`I3C_COV_TFSM.ibi_desc_rvalid_i) tgt_ibi_at_head <= 1'b0;
      // The bus result of an IBI or Hot-Join request: lost, or ACK or NACK of the request.
      if (tgt_arb_end()) tgt_ibi_hj <= tgt_ibi_hj_now();
      if (tgt_arb_end()) tgt_ibi_own <= tgt_ibi_own_now();
      if (u_core.targ_sreq_sda_od_en) tgt_sreq_seen <= 1'b1;
      else if (tgt_arb_end()) tgt_sreq_seen <= 1'b0;
      if (tgt_ibi_arb_req() && `I3C_COV_TTRX.state_q == `I3C_COV_TTRX.State_WaitAck) begin
        tgt_ibi_won <= 1'b1;
      end
      if (tgt_ibi_acknack()) tgt_ibi_won <= 1'b0;
      if (tgt_ibi_got() && tgt_ibi_hj_now()) begin
        `I3C_COV_SAMPLE(hot_join, (.tgt(1'b1), .res(tgt_ibi_res()), .own_start(tgt_ibi_own_now())))
      end
      if (tgt_ibi_got() && !tgt_ibi_hj_now()) begin
        `I3C_COV_SAMPLE(tgt_ibi, (.smp(IbiOutcome), .res(tgt_ibi_res()),
                                  .attempt((tgt_ibi_taken() ? 0 : tgt_ibi_nacks) + 1),
                                  .vt(tgt_ibi_vt())))
        if (tgt_ibi_res() == IbiAcked) tgt_ibi_nacks <= 0;
        if (tgt_ibi_res() == IbiNacked) tgt_ibi_nacks <= (tgt_ibi_taken() ? 0 : tgt_ibi_nacks) + 1;
      end
      tgt_ibi_ph_q <= targ_phase();
      if (`I3C_COV_TFSM.ibi_suspend_tx_o && !tgt_ibi_susp_q) begin
        `I3C_COV_SAMPLE(tgt_ibi,
                        (.smp(IbiSuspend), .queued(queue_occ(FIFO_IBIDTarg)),
            .cause((`I3C_COV_TFSM.ibi_stat_desc.targ_id >= NumTargets) ? SuspBadVt : SuspZeroLen)))
      end
      if (`I3C_COV_WR1(targ_pio_control.ibi_abort)) begin
        `I3C_COV_SAMPLE(tgt_ibi,
                        (.smp(IbiSuspend), .cause(SuspAbort),
                                  .queued(queue_occ(FIFO_IBIDTarg))))
      end
      tgt_ibi_susp_q <= `I3C_COV_TFSM.ibi_suspend_tx_o;
      for (int unsigned t = 0; t < NumTargets; t++) begin
        if (`I3C_COV_TFSM.tx_desc_rvalid_i[t] && !tgt_txd_q[t]) cg_tti_bad_desc_sample(t);
        tgt_txd_q[t] <= `I3C_COV_TFSM.tx_desc_rvalid_i[t];
      end
      if (`I3C_COV_TFSM.rstact_de_o) begin
        `I3C_COV_SAMPLE(reset_action,
                        (.smp(RstSmpStore), .defb(`I3C_COV_TFSM.rstact_d_o),
            .ending((`I3C_COV_TCCC.ccc_req_i.rsn == i3c_targ_ccc_pkg::TargCRsn_P) ? EndStop :
                                                                                    EndRepStart)))
      end
      if (u_core.targ_enabled) begin
        if (`I3C_COV_TTRX.trx_rtoggle_o != tgt_hdr_rtoggle_q &&
            tgt_hdr_word() != HdrWordOther) begin
          unique case (`I3C_COV_TTRX.trx_rxd_o.status)
            i3c_tti_pkg::TTIRxStatus_ErrParity: begin
              `I3C_COV_SAMPLE(hdr_fault, (HdrParity, tgt_hdr_word(), 1))
            end
            i3c_tti_pkg::TTIRxStatus_ErrCRC: `I3C_COV_SAMPLE(hdr_fault, (HdrCrc, tgt_hdr_word(), 1))
            default: begin
            end
          endcase
        end
        if (`I3C_COV_TTRX.state_q == `I3C_COV_TTRX.State_Ignore &&
            tgt_hdr_st_q != `I3C_COV_TTRX.State_Ignore) begin
          `I3C_COV_SAMPLE(hdr_fault, (HdrUnsupported, HdrWordEntry, 1))
        end
        // Each HDR-DDR transfer, from its Command Word to the next one or the HDR Exit Pattern.
        tgt_ddr_words <= tgt_ddr_words_now();
        tgt_ddr_nack  <= tgt_ddr_nack_now();
        tgt_ddr_early <= tgt_ddr_early_now();
        if ((tgt_ddr_cmd() || tgt_ddr_exit()) && tgt_ddr_active && tgt_ddr_vt < NumTargets) begin
          `I3C_COV_SAMPLE(
              hdr_ddr,
              (1'b1, tgt_ddr_rnw, 2 * tgt_ddr_words_now(), tgt_ddr_entry,
               tgt_ddr_nack_now() ? EndNack : tgt_ddr_exit() ? EndStop : EndRepStart,
               {u_core.reg2hw_i.targ_info[tgt_ddr_vt].endxfer_wr_nack.q,
                u_core.reg2hw_i.targ_info[tgt_ddr_vt].endxfer_wr_early_term.q,
                u_core.reg2hw_i.targ_info[tgt_ddr_vt].endxfer_crc_early.q}, tgt_ddr_early_now()))
          cg_throughput_sample(1'b1, ThpDdr, 10 * tgt_scl_min <= CyclesPerUs,
                               tgt_thp_max_now(tgt_ddr_rnw));
          tgt_thp_max_us[tgt_ddr_rnw] <= 0;
        end
        if (tgt_ddr_cmd()) begin
          tgt_ddr_entry  <= !tgt_ddr_active;
          tgt_ddr_active <= 1'b1;
          tgt_ddr_rnw    <= `I3C_COV_TTRX.trans.rnw;
          tgt_ddr_vt     <= `I3C_COV_TTRX.trans.targ_id;
          tgt_ddr_words  <= 0;
          tgt_ddr_nack   <= 1'b0;
          tgt_ddr_early  <= 1'b0;
        end
        if (tgt_ddr_exit()) tgt_ddr_active <= 1'b0;
      end
      tgt_hdr_rtoggle_q <= `I3C_COV_TTRX.trx_rtoggle_o;
      tgt_hdr_st_q      <= `I3C_COV_TTRX.state_q;
    end
    if (rst_ni !== 1'b1 || !u_core.targ_enabled) begin
      tgt_scl_low_cycles <= 0;
      tgt_xfer_active    <= 1'b0;
      tgt_last_bit_q     <= 1'b0;
      tgt_stop_q         <= 1'b0;
      tgt_sr_q           <= 1'b0;
      tgt_start_q        <= 1'b0;
      tgt_hdrx_q         <= 1'b0;
      tgt_err_q          <= '0;
      tgt_err_pend       <= '0;
      tgt_gap_active     <= 1'b0;
    end else begin
      // Each time SCL holds the Target low for 2 us or more, as SCL rises.
      if (`I3C_COV_TTRX.scl_i === 1'b0) begin
        tgt_scl_low_cycles <= tgt_scl_low_cycles + 1;
      end else begin
        if (tgt_scl_low_cycles >= StallMinCyc && tgt_stall_phase() != StallOther) begin
          `I3C_COV_SAMPLE(tgt_stall, (tgt_stall_phase(), tgt_scl_low_cycles))
        end
        tgt_scl_low_cycles <= 0;
      end
      tgt_scl_min <= tgt_scl_min_now();
      tgt_scl_per <= (tgt_scl_period_end() ? 0 : tgt_scl_per) + 1;
      if (tgt_xfer_active) begin
        tgt_xfer_bytes <= tgt_xfer_bytes_now();
        tgt_xfer_tbit  <= tgt_xfer_tbit_now();
        if (tgt_stop_rise() || tgt_sr_rise()) begin
          cg_tgt_xfer_sample(tgt_sr_rise());
          if (!tgt_xfer_get) tgt_thp_max_us[tgt_xfer_rnw] <= 0;
          tgt_xfer_active <= 1'b0;
        end
      end else if ((`I3C_COV_TTRX.ccc_state_q == CCC_Private &&
                    `I3C_COV_TTRX.state_q inside {`I3C_COV_TTRX.State_RxSDR,
                                                  `I3C_COV_TTRX.State_TxSDR}) ||
                   (`I3C_COV_TTRX.ccc_state_q == CCC_SegData &&
                    `I3C_COV_TTRX.state_q == `I3C_COV_TTRX.State_TxSDR)) begin
        tgt_xfer_active   <= 1'b1;
        tgt_xfer_get      <= (`I3C_COV_TTRX.ccc_state_q == CCC_SegData);
        tgt_xfer_rnw      <= (`I3C_COV_TTRX.state_q == `I3C_COV_TTRX.State_TxSDR);
        tgt_xfer_bytes    <= 0;
        tgt_scl_min       <= '1;
        tgt_xfer_tbit     <= 1'b1;
        tgt_xfer_vt       <= `I3C_COV_TTRX.trans.targ_id;
        tgt_xfer_ccc      <= `I3C_COV_TTRX.trans.cmd;
        tgt_xfer_has_defb <= `I3C_COV_TTRX.trans.has_defb;
        tgt_xfer_defb     <= `I3C_COV_TTRX.trans.defb;
        tgt_xfer_service  <= queue_occ((`I3C_COV_TTRX.state_q == `I3C_COV_TTRX.State_TxSDR) ?
                                       FIFO_TxTarg0 + `I3C_COV_TTRX.trans.targ_id : FIFO_RxTarg);
      end
      if (|`I3C_COV_TCCC.mwl_de_o) cg_ccc_limits_set_sample(LimMwl, `I3C_COV_TCCC.mwl_d_o);
      if (|`I3C_COV_TCCC.mrl_de_o) cg_ccc_limits_set_sample(LimMrl, `I3C_COV_TCCC.mrl_d_o);
      if (|`I3C_COV_TCCC.ibi_de_o) cg_ccc_limits_set_sample(LimIbi, `I3C_COV_TCCC.ibi_d_o);
      if (`I3C_COV_TCCC.wr_commit && |`I3C_COV_TCCC.targets && i3c_pkg::broadcast_ccc(
              `I3C_COV_TCCC.ccc
          )) begin
        `I3C_COV_SAMPLE(
            tgt_ccc,
            (i3c_ccc_e'(`I3C_COV_TCCC.ccc), `I3C_COV_TCCC.has_defb, `I3C_COV_TCCC.defb, 1'b1))
      end
      // A Direct CCC to a Virtual Target's address; one the Target ignores matches no Target.
      if (tgt_addr_answer() && `I3C_COV_TTRX.ccc_state_q == CCC_SegAddr &&
          (`I3C_COV_TTRX.trans.targ_id < NumTargets ||
           |tgt_addr_vts(`I3C_COV_TTRX.trans.addr))) begin
        `I3C_COV_SAMPLE(
            tgt_ccc,
            (i3c_ccc_e'(`I3C_COV_TTRX.trans.cmd), `I3C_COV_TTRX.trans.has_defb,
             `I3C_COV_TTRX.trans.defb, `I3C_COV_TTRX.state_q == `I3C_COV_TTRX.State_AckAddr))
        // A group address matches no single Target: group_cg counts it instead.
        if (`I3C_COV_TTRX.trans.targ_id < NumTargets &&
            `I3C_COV_TTRX.state_q == `I3C_COV_TTRX.State_AckAddr) begin
          cg_virtual_target_sample(NumTargets'(1) << `I3C_COV_TTRX.trans.targ_id, VtDirectCcc);
        end
      end
      if (tgt_stop_rise() || tgt_sr_rise() || tgt_hdrx_rise()) begin
        for (int i = 0; i < NumTe; i++) begin
          if (tgt_err_pend[i]) begin
            `I3C_COV_SAMPLE(
                tgt_error,
                (i, tgt_err_vt[i], tgt_err_phase[i],
                 tgt_hdrx_rise() ? TeExitHdr : tgt_sr_rise() ? TeExitSr : TeExitStop))
          end
        end
        tgt_err_pend <= '0;
      end
      for (int i = 0; i < NumTe; i++) begin
        if (`I3C_COV_TTRX.te_o[i] && !tgt_err_q[i]) begin
          tgt_err_pend[i]  <= 1'b1;
          tgt_err_vt[i]    <= (i inside {0, 1, 4} || `I3C_COV_TTRX.trans.targ_id >= NumTargets) ?
                              NumTargets : `I3C_COV_TTRX.trans.targ_id;
          tgt_err_phase[i] <= targ_phase();
        end
      end
      tgt_err_q <= `I3C_COV_TTRX.te_o;
      if (tgt_start_rise() && tgt_gap_active) begin
        `I3C_COV_SAMPLE(bus_timing, (.gap(1'b1), .gap_ns(64'(tgt_gap_cycles) * 1000 / CyclesPerUs)))
        tgt_gap_active <= 1'b0;
      end else if (tgt_gap_active) begin
        tgt_gap_cycles <= tgt_gap_cycles + 1;
      end
      if (tgt_stop_rise()) begin
        tgt_gap_active <= 1'b1;
        tgt_gap_cycles <= 0;
      end
      tgt_last_bit_q <= `I3C_COV_TTRX.last_bit;
      tgt_stop_q     <= `I3C_COV_TTRX.stop_det;
      tgt_sr_q       <= `I3C_COV_TTRX.rep_start_det;
      tgt_start_q    <= `I3C_COV_TTRX.start_det;
      tgt_hdrx_q     <= u_core.hdr_exit_det;
    end
  end

  // The message buffer, the interrupts and the timing fields.
  bit buf_full_q[FIFO_Count], buf_empty_q[FIFO_Count];
  logic [i3c_pkg::BufAddrW-1:0] buf_ptr_q[FIFO_Count][2];  // The write and read pointers.
  logic [31:0] intr_ev_q[IntrTarg+1];
  int timing_q[TmCount];
  bit timing_sampled;
  // The write (p = 0) or read (p = 1) pointer of queue q.
  function automatic logic [i3c_pkg::BufAddrW-1:0] buf_ptr(int unsigned q, int unsigned p);
    return p ? u_core.fifo_state[q].rptr : u_core.fifo_state[q].wptr;
  endfunction
  // Samples interrupt group GRP_ of i3c_intr instance INST_; CLR_: the sources cleared.
  `define I3C_COV_INTR(GRP_, INST_, CLR_)                                                          \
    cg_intr_sample(GRP_, $bits(u_core.INST_.event_i), u_core.INST_.event_i, intr_ev_q[GRP_],       \
                   u_core.INST_.status_en_i, u_core.INST_.force_i,                                 \
                   u_core.INST_.status_de_o & u_core.INST_.status_d_o,                             \
                   u_core.INST_.signal_en_i, CLR_);                                                \
    intr_ev_q[GRP_] <= u_core.INST_.event_i;
  always @(posedge clk_i) begin
    if (rst_ni !== 1'b1) begin
      buf_full_q     <= '{default: 1'b0};
      buf_empty_q    <= '{default: 1'b1};
      intr_ev_q      <= '{default: '0};
      timing_sampled <= 1'b0;
    end else begin
      for (int unsigned q = 0; q < FIFO_Count; q++) begin
        if (u_core.fifo_state[q].full && !buf_full_q[q]) cg_msg_buffer_sample(q, BufFull);
        if (u_core.fifo_state[q].empty && !buf_empty_q[q]) cg_msg_buffer_sample(q, BufEmpty);
        buf_full_q[q]  <= u_core.fifo_state[q].full;
        buf_empty_q[q] <= u_core.fifo_state[q].empty;
        for (int unsigned p = 0; p < 2; p++) begin
          if (buf_ptr_q[q][p] == u_core.fifo_cfg[q].max_addr && buf_ptr(q, p) != buf_ptr_q[q][p] &&
              buf_ptr(q, p) == u_core.fifo_cfg[q].min_addr && !u_core.fifo_rst[q]) begin
            cg_msg_buffer_sample(q, p ? BufWrapR : BufWrapW);
          end
          buf_ptr_q[q][p] <= buf_ptr(q, p);
        end
      end
      if (u_core.sw_buf_req_i && u_core.sw_buf_gnt_o) begin
        cg_msg_buffer_sw_sample(u_core.sw_buf_we_i, u_core.sw_buf_addr);
      end
      `I3C_COV_INTR(IntrHc, u_hc_intr, {5{u_reg.intr_status_we}} & u_reg.reg_wdata[14:10])
      `I3C_COV_INTR(IntrPio, u_pio_intr, {
                    u_reg.pio_intr_status_we & u_reg.reg_wdata[9],
                    u_reg.pio_intr_status_we & u_reg.reg_wdata[5],
                    5'b0
                    })
      `I3C_COV_INTR(IntrStbyCr, u_stby_cr_intr,
                    {13{u_reg.stby_cr_intr_status_we}} &
                    {u_reg.reg_wdata[19:16], u_reg.reg_wdata[14:10], u_reg.reg_wdata[3:0]})
      `I3C_COV_INTR(IntrTarg, u_targ_intr, '0)
      for (int f = 0; f < TmCount; f++) begin
        if (!timing_sampled || timing_field(timing_field_e'(f)) != timing_q[f]) begin
          cg_bus_timing_sample(timing_field_e'(f), timing_field(timing_field_e'(f)));
        end
        timing_q[f] <= timing_field(timing_field_e'(f));
      end
      timing_sampled <= 1'b1;
    end
  end
  `undef I3C_COV_INTR

  // The reset detector and Target sleep, on the AON clock. clk_ticks counts the edges of clk_i;
  // clk_i ticked in the last AON period if the count moved.
  int unsigned clk_ticks, aon_clk_ticks_q, slp_tgt_clk_cnt, slp_tgt_rst_cnt;
  int unsigned aon_clk_off_now, aon_rst_now;  // The counts, with this AON edge.
  bit rst_act_pat_q, rst_act_peri_q, slp_req_q, slp_tgt_armed;
  logic aon_clk_tick, slp_tgt_start;
  targ_phase_e slp_tgt_ph;
  assign aon_clk_tick    = clk_ticks != aon_clk_ticks_q;
  assign aon_clk_off_now = aon_clk_off_cnt + 32'(!aon_clk_tick);
  assign aon_rst_now     = aon_rst_cnt + 32'(rst_ni !== 1'b1);
  assign slp_tgt_start   = u_core.rstdet_o.wake_up && !slp_req_q;
  always @(posedge clk_i) clk_ticks <= clk_ticks + 1;
  always @(posedge u_reg.clk_aon_i) begin
    aon_clk_ticks_q <= clk_ticks;
    aon_clk_off_cnt <= aon_clk_off_now;
    aon_rst_cnt     <= aon_rst_now;
    slp_req_q       <= u_core.rstdet_o.wake_up;
    if (slp_tgt_start) begin
      slp_tgt_ph      <= targ_phase();
      slp_tgt_clk_cnt <= aon_clk_off_cnt;
      slp_tgt_rst_cnt <= aon_rst_cnt;
      slp_tgt_armed   <= 1'b1;
    end
    // A sleep that begins now counts from now.
    if (u_core.rstdet_i.wake_up_det && (slp_tgt_armed || slp_tgt_start)) begin
      `I3C_COV_SAMPLE(sleep_wake,
                      (.tgt(1'b1), .ph(slp_tgt_start ? targ_phase() : slp_tgt_ph),
                       .clk_off(aon_clk_off_now != (slp_tgt_start ? aon_clk_off_cnt :
                                                                    slp_tgt_clk_cnt)),
                       .rst(aon_rst_now != (slp_tgt_start ? aon_rst_cnt : slp_tgt_rst_cnt))))
      slp_tgt_armed <= 1'b0;
    end
    if (u_core.rstdet_i.pattern_det && !rst_act_pat_q) begin
      cg_reset_action_pattern_sample(rst_act_peri_q, aon_clk_tick);
    end
    rst_act_pat_q  <= u_core.rstdet_i.pattern_det;
    rst_act_peri_q <= u_core.rstdet_i.peri_rst_det;
  end

  `undef I3C_COV_WR1
  `undef I3C_COV_SAMPLE
  `undef I3C_COV_DIR_BINS
  `undef I3C_COV_LEN_BINS
  `undef I3C_COV_CTRL_PHASE_BINS
  `undef I3C_COV_CCCS
  `undef I3C_COV_DEFB_CPS
  `undef I3C_COV_ATTR_BINS
  `undef I3C_COV_CLK_BINS
  `undef I3C_COV_US_BINS
  `undef I3C_COV_TCCC
  `undef I3C_COV_TFSM
  `undef I3C_COV_CFSM
  `undef I3C_COV_CTRX
  `undef I3C_COV_TTRX
  `undef I3C_COV_TAEV

endinterface
